import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 22541666230281) (leaf 110512261111943)) (.fork (leaf 110512261111941) (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 85221614641283) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 120295719893927177464438922)) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 118209782210711))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 3959660571) (leaf 3959676955))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 51131384569883) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (leaf 122606218076311))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (leaf 1335331))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 92919941079177) (leaf 101716168319113)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))) (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (leaf 1450033)))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 35737416572945) (leaf 132504104607919))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325524299827) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (leaf 192))) (.fork (.fork (leaf 4362592317) (leaf 8657575999)) (.fork (leaf 8657575997) (.fork (leaf 4362477601) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 1630279))))) (.fork (.fork (.fork (leaf 56630151012359) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 137221566992417901034094726)))))) (.fork (.fork (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))))) (.fork (.fork (.fork (leaf 130306960629957) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100949364644899552838074382) (leaf 122609439695047)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 131406606491851)) (.fork (leaf 131406606491847) (leaf 101553901350691461298487368))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 132506252353743) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (leaf 102158438020455122562727954))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 134705007239381)) (.fork (leaf 134704738771141) (leaf 134705007206597))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 135804653068487) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426882073) (leaf 123709622509781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 1794139) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 1826911) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 145080544100153216969933008))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328209031205)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 128108608430249)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216616)) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240))) (.fork (.fork (leaf 147498100659037338227769512) (leaf 1925227)) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 1941613) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 131407143362735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (.fork (leaf 132507192107185) (leaf 141303419363561)) (.fork (leaf 132507192074417) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8389615675)) (.fork (leaf 8523833403) (leaf 8255332411))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 16846315755)) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 68727731888189)))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4292895))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4292909))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4276531) (leaf 4325683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (leaf 4210999))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4292943) (leaf 4227409)) (.fork (leaf 4260177) (leaf 4292945))) (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4292973) (leaf 4292975))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4292989) (leaf 4260223)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4407687) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4456841) (leaf 4473225)) (.fork (leaf 4505993) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4424085) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (leaf 4456871))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4555181))) (.fork (.fork (leaf 4456879) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (leaf 4440509))) (.fork (.fork (leaf 4489661) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407763)) (.fork (leaf 4473299) (leaf 4424149))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (leaf 4440549))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4407791) (leaf 4456943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4473333) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 1204235)) (.fork (leaf 1138707) (leaf 286731))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825564750)))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (leaf 1794187))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 942091))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (leaf 1335443))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12214255635)) (.fork (leaf 483347) (leaf 1531923))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (leaf 1925139))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (.fork (leaf 16644202616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (leaf 1335387))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95668786282536)) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 117659287601196) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (leaf 131952938975276))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 16308879406)) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (.fork (leaf 136351522422836) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (leaf 14362828886))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (leaf 1794243))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 942147))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 117661166649416))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (.fork (leaf 113263388508236) (leaf 117661435084876)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 13825368142))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309141582) (leaf 123159664394326)) (.fork (leaf 131955757547606) (leaf 16309207126))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (leaf 1990747))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))))) (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16107069552)) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b1438c23ac60e30f0b1038c3a2c7f63098b17d8c2e2c6f630b5b13d8c2fac77630e3b15d8c356c6763173d11d8c38347b630d9d16d8c23946b63094d12d8c2eb414c939b19e58829a2536317b118d8c39d41c1921b184b08fac616c23ab09758c3c2c107536b1855589ac619160c3a9d58c7ed455630e251958c383445632c6105724f2c6120a35a09658c7ffc193d34b18645830aa49631fb518584e2c61cb628b199188283261630d0d1058c230c7e630e0d1798c316c6e630a5b1398c3c2c76630c8b1598c2d6c66630abb1198c346c7a630d231698cf64413c935318fda838324a630c311c98c3a1452630ecb1898c25ac4263176b1f18c28ec5c6317b11b18c5cf44c6309f11d18c2174546308050be24c8c611862231851d8f0c6137629d09618c230c68630b0b1218c2a2c706321011418c3c2c60630e8b1018c316c7fa309bb17e8c28346fa326d1070649f4611863bd184958af461a5633d1878588f461d163dd1855d8b7461cb635d1851d89746141a39d187068a7464da2173c98e8c2f9c43a30e571f68cad445da32f511b68cb984181526d184d18ab4275a30e8b05f54ab461ac60d229968c7ed445a30e251e68c255459a30e0d1a68c266c49a30c8b052d4e3461a1a28d1864e8230a61a31fb51068c38ec7ea333c107064bd46121a3751853689d461cda0e8c9da8ca1442e792b5191b087d0a66a30f0b055d48d46157621e09ea8c2dcc5aa30c9304494d54617d6255187858e5461d16295186658c54615762151872d88c027ca30d2b1728c2cac6ca30e8b1328c2e2c74a30e5b1528c28ec64a31feb1a284894613d63c51862d8b1461076345185b2891461c1a3851847285cf250a30d9d1828c5eb41299205186868fe4612562f9186958de464922279187858ee461d162b9185ad8ce46147623918b9e8f6461b3a2d91856e825326b23173d12c8c5e7473230ddd06914a6461dba094c98c8c348c4323094d1f48c26ec5d230e8b0fad4da461802269186868ea4611862a9184448ca46112e2291866b8f2462fae2c9197708d2461ac6249184618e2461256289186958c2461e16209187458fc4615762f11851d8dc461a4627118bce85cf27623173d1588cef8419c93311868688c4611863d1185458b4461b1635119080894461d16391185c58a4461b3a31118bce8a78242230a011f08c7d8412612e1196f0830026c230c011308c3434742308891508c3b1c642320e117704884610023c1184188b04618c23411853083c4248230c311c08c3a14502308c31808c29e440230e790be24ff862f3a2fe1853a8df862e7a27e184f28ef8651420c3a95f0c2f34129933e18508824c247c308411ef0c3c2c16152de184348d7863f5225e186a488b8273c30d4904204a786137631e1866d88786129a3ee1856e8348a5dc30c011b70c3a144dc30d0d1d70c322455c30be71970c3664175122e184948210279c30efd0bd14b386180234e18686893863ffe38e184128a386144a30e18572835ba41c30c311fb0c24ac5ec30d2b1bb0c3c2c4ec30e8b1db0c332c56c30e5b1d104cd862f120ea891b0c238c5b813d6184008b586121a356184898958616a6396186b98a5861402316187548858618920e8c9f30c398c1a452e618689835ca6cc321c104a94998668c20d229d30c38941cc92a61853a8c98618ba226186068f18619ca2c6194508296a68c30a75060649186141a386187858316a50c30a0d1830cae841685206186c98fe864b422fa186098de863ea627a184e98ee8618d20c1895d0c396c67430e8b045d48e8610623da184c98b68614a636a09ad0c3384126125a184188e6861b2629a18bc98c686182621a186898fa8618a62ea184c98da86126226a1867083c4275430c2104204aa862e92094c9950c280c1d1922a18fd48f2862e820ba89650c9f0469430ae11250c296c71430de51450c322c1a3530a187428828611863f2186658bc861b963721878589c8617163b21862d8ac862f76332185dd88c86181a3d2186918b4863e8a36209a90c30c44a430b5b1c90c7d6c52430f0b1890c3a2c42430c5b1f10c3b2c74412e2186898294a6c433c2106864988615a217d09d10c9f042f612a2186658c8861e162221862d8af0278430acd1610c3b342f453421873885d5248430c011c10c2e846381282186658c0861d96202187858ff061d162fc184958df06151635c093e0c8f041d093bc186ce8253257831fb50ffa4cf061316095a91e0c28247b830e7506064b70619c60bc29ae0c30044b830ba91ce0c7ea45383174118e0c3684108121c18609838ca7d830afd0bd14bb0613c20de49b60c30044d830d0d1d60c2c44558308891960c322445830b011e60c2a0459831fa10bd44d3063f6a0c0c9260c30c471831fff1460c2c1c618309a70bd84830618623f4198a08bd06610237418fad89d061d163b4187658ad06137633419aa088d06145e3d4187838b5061b4e17b09aa0c230c4a830ddd1ca0c5f74528317f706914c506182e21418bee87e5a7c83176f1720c5f74101d36419920899061a6e3a4185f38a90660820b369920c34344483081d1e20c27b4588309971a20c39bc129924419f808e1064b022841984085cf260830d0d1020c3bb47f03176d04a64be061d0a378185ff89e063ffe3b8184cc8ae061b323381843b88e06146e3d8184748b60616d235818bc483a724b030b5b1cc0c7d6c53030f0b18c0c3a2c43030c5b1f40c3b2c5d0309bb11804da061002268184188ea062ffe2a8186ab8ca06165e228184f78f206127e2c8184988d2061402248185298e2061a2609129440c300c1d1930818686882063eda3c009f80c20ec5e030e3b1b80c3c2c4e03098b1d80c332c56030abb1980c256c46030c311e80c230c5a030a0d1a80c38344a030a751c80c39d452030d231880c3bd42f61210186868f80616162e0186c58d8061e16260185c58e80610762a01866d8c8062e7a220185568f00613da094c9600c2004680308311200c204c70030c531400c280460030acf1000c23bc1261) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd73105ccbd447e73336107464bce6121a3739852989ce66a723b3986898ace62f12333986b983a32467308311e9cc5fc45a731ff104984d4e618a6253985298e4e61826293986898c4e612a6213986b98f8e65ea20ea8971cc389416c936398418898e617fe3a398bff8a8e63ffe323991d0888e612623c3984888b0e619c23aa89a1cc5f4c48730d331c1cc2e6413b1283984618c0e6519220398b9e8ff661d162fd98bce8df665dd227d987758ef6617d62bd986918cf6656b223d99c3082aea7bb308c316ecca3246bb3173d12ecc3a2c73b3179d14ecc2d7463b30a6b10ecc3bac7db30beb176ccad646db30c5b136cc3c2c75b30abb156cc348c65b30e63116cc377479b30bdd166cc2d8c69b317d9126cc7e5c71b30c17146cc245c61b30911106cc30147eb30dc917acc34646eb30aa913acc274c76b30c1304a94ad6611863359850688d661c1a3d599d4c8b5661ac635598472895661a46395985328a56649123159847a87e9242b30e851f2cc230c5cb32f511b2ccc7444cb30e731d2cc25cc54b30d73192cc2dcc44b30c131e2cc384c58b30d131a2cc324c48b30a931c2cc2ccc50b30cb3182cc374c40b30a531fccc302c5f3308931bcccd0644f3336991dccc305c57330e9919ccc5cf44733179d1eccc2f745b330d231accc3aec4b3324891cccc322c53331f7118ccc2214433309ab1f4cc8e845d3317e1058c4da6661320830934cc20ec64913a9993d48230a55333fe112584ca661bba229986918f26615762c9992448d2661e162499857a8e26618b60a0c944cc38841be13099938c88266120a3f1984988bc66474237198670888624e3308311d8cc7d0c56330bff198cc5ffc46331fff1e8cc31145a330af91a8cc33e44a330bc31c8cc24c452330a11188cc3c44423308911f0cc35a45c330e151b0cc7d741231261987428e86619f62a19877c8ee2264330f11110cc244443513c199ad0823a2583309e105f44d06610022419875089c2270330b630be24a0661d0a301986868806611863fe995e48bfa64b0237e9971489fa61d323be99d748afa6131a33e9977488fa61a463de9855d8b7a61d7635e99244897a61e1639e986458a7a618b631e98fed887a6141a3ee9857a830f25dd308c31b74c358c4dd30e6314304eba61a1a2ae984618cba6129a22e992548f3a61e162ce986658d3a6157624e991808e3a61a4628e9872d8c3a6120620e987458fda611760b4297b4c30046ed30d0d13b4c29d476d3179d15b4c5cf466d3083b11b4c30ec7ad30f0b16b4c322c6ad30b5b12b4c252c72d30d1b14b4c7eec62d33a6910b4c25347cd30d291734c21046cd30cc11334c27041bc93a6987428a9a61a1a32698588889a62e923c6986168b1a6145a346984a4891a62f46386986f28a1a63ff20de09834c3a2c40d3098b1fd4c38ec5f53173d1bd4c3674419127a985068eea61c1a2ba9857a8cea619ea23a9853a8f6a649120d2296d4c22ec6b530e8b12d4c396c6a6139a9853485da253530e1518d4c2844112121a985ff8faa62ffe2ea98fff8daa6152626a986598eaa61c2a0c909554c3a2c65530ecb1154c396c5d013ca986918b2a6157634a98785892a618b635309c54c384c1aa528a986be8832261530d0d1054c230c7e530beb1794c22ec6e5317431394c2d0c76530aa31594c258c66530d231194c3aec7a530c8b1694c7f6c6a5320c91294c36b472530c3d1494c20b462530a150532484a61a1a3e2985e6835725c530d0d1b14ca3244c530e8b1d14c22ec545317431914cb0a44453173d1e14c2f3441912c2986188d0a611862429861d8e0a61c7628299da48c0a61916202984c58ff261d462fc987358df2612b627c984028ef2616e20e0c95e4c30c467930e8511e4c230c7b93099916e4ca3246b930e8b12e4c22ec7393174314e4c93246393083b10e4c38ec7d933b491764c3c2c6d93098b1364c2fe475930ea31564c332c65930abb1164c256c799317b11664c348c69930ef50506493262e7a38c985ce8832251930e5b1864ce2c41c1920c986868fd263eb62f49845d8dd26129a274986d682d0a76930e8515a4c230c6693083b11a4c28ec7a930e3b16a4c3c2c6a930e8b12a4c262c72930abb14a4c22ec62931f6b10a4c256c7c9317431724c5f146c930a0d1324c3834749317631524c2a8c1a4532499f4483a1244930a3b1e24cfc0458930e8b1a24c22ec6511244987428e12617fe284984d78c12618ee204984cc8fe2610ba2f8992088de262e7a27899d4487daa77130c0115c4c30c467130e8511c4c2ffc7b13096116c4c35846b130a4712c4c33ec7313099914c4c21746313173d10c4cdac417d13e8984cc8ba2610ba173c9b44c256c4d13173d1d44c262c1c752a8985be8348a65130d0d1144c230c79130ebd1644c5d0c1bfd348986d68253249130c311c44c2aec51130bbb1844c3c2c41130b8b1f84c316c5e130dcb14d84dc261cea17b09384c328414013b0986008ac261a1a3309841288c26184a3d0985038b4261b9e3509840f89426163e390987378a42614ca31099aa8827aa421309f11f04c5d8c5c1324c11b04c25d41a45260986188e82611862a0985d18c82616e2220986918f0261dea24c09604c2a74681308311204c343470131f431404c230c60131fff1004c2d747fe33af117f8c7de46fe308f913f8c261477e3177915f8c24c467e30bc311f8c31a47be30d7716f8c7e8c6be31f9d12f8c2e7473e30d2314f8c26ec63e30e8b10f8c7d6c7de3094d1778c27746de30a0f1378c284412313af186868abc63e8632f1846188bc63ffe3cf186228b3c65ce234f186bb893c63f3a38f185ce8a3c666e230f185e1883c618fa3f7184518bdc6136a3771870689dc618b63b7187858adc616b6235099b8c343446e308c31eb8c7ffc5ae31fa31ab8c34144ae30d231cb8c283c52e309bb18b8c277442e30e8b1f38c7d6c12992e7184188d9c61b1226718bb48e9c673620ce89538c343464e308971138c2abc78e31faf1638c904468e30b6b1238c5dac70e3) (ReplayFast.packedGroup 6 0x223587428f0d611862c358fff8d0d62fba243586ee8e0d6141e283586918c0d61576203587858ff5618b62fd585068df5650ca27d591ea8ef561bbe2bd5875c8cf561d06094291eacb1e47bab3e7916eace3946bab0d1307294975656a20c449ceac7ffc53ab0f2118eac2d94193d21d584618fb566d4a2ed59dd28db5665aa26d5841d8eb561c762ad599128a61265ab1fff116ac859479ab1737166ac2a6469ab3c95126ac268471ab2995146ac377c61ab3255106ac327c7eab0e8517aac230c6eab365513aac3c2c76ab0c5b15aac2f6c66ab173b11aac28347aab0e0d16aac2d0c6aab174312aac258c72ab212914aac348c62ab173d10aac26ec7cab0e99172ac3a2c6151365584618995615763a5597748348a54ab0a210fd24c9561d0a225584618f156772a2c5585068d1561c1a245584d18e156154628558b9e8c1562e862055874c8fe562e762f9587858de56199627958bed8dbe2772b0d0d15cac316c672b0e5b11cac3c2c7b2b0e8b16cac2d6c6b2b08bb12cac2534732b0d7d0ba14a65665ca2e9498cac254c432b0a011f4ac304c10252e9586868da56519226958b9e8ea561d162a958fad8ca56129a229584ce88252792b0e85164ac3434692b0999124aca324712b173d144ac3a2c612b0b9d1f384825618023f1587428bc561a1a3715846189c563ffe3b1584048ac56193e3315997288c5651923d158b9e8b4561d1635158545894563f56391587758a45617d631158fad88456129a3e1585ce8b8563f9a361585e6898562f9a3a1586bb8a85616ca321585328885658f23c159f3c8b056677234158510890561a26381585078a056108230158469880561da63fe585e98bf962e6637e5860589f9612163be585ee8af962fba33e585a088f9656a23de586918b7963f4a35e5960489796157639e585dd8a796171e31e587858879617163ee5876c8bb9618b636e586e589b9613f23ae585068ab9611ea24c09972c3a1445cb1fff1e72c3a6459cb09991a72c283c49cb33b906bb4e396106228e58fff8c396157620e585dd8fd961e162f6585c58dd9618b6276586e58ed96141a2b6585ba8cd962eea2365857a8f5961abe2d6592608d5963f62256584988e596120a296585088c5963ea20af090b2c3a147ccb0d0d1732c7ffc6ccb0d991332cb0c474cb28c91532c9f4464cb173d1132c3a2c78cb1f5b1632c253468cb1fcd1232c21a470cb2421064f4a1961186306586b1881962eea3fa586918be96187a37a5875d89e9619161fda9dd2c3a14574b1fff19d2cd214474b17371ed2c36645b4b28c91ad2c3a2c4b4b08b91cd2c24e4534b0b3918d2c22ec434b0ddf1f52c7d3c5d4b35f905c74da961d0a26a586868ea963ffe2aa584c68ca96684a22a599128f2965c4a2ca586bb8d296193224a584ee8e296141e28a595928c296690a20a58b9b8fc961b322f2594648dc961d162725845c8ec9641920dde9592c3a14664b0d0d1192c7ffc7a4b2bc51692c7ffc6a4b3e251292c377c724b2c851492c22ec624b0e8b1092c396c58493e2584d08cee25c4b228507424d8961826262587898e8961ce62a258ba98dde2644b0e3b1112c262c784b095b1612c21d41c1934258fff890961012382590128a0961172302598e28377a404b0e851fe2c34345f8b1fff1be2cc7144f8b0ddf1de2c9714578b173719e2c3664478b2c311ee2c9f445b8b17ad1ae2cd704193d25c58b948e716153229c584d08f312638b08c310e2cb2147d8b173b1762c22ec6d8b0f0b1362c3a2c758b0abb1562c396c658b0d231162cd01414193cc584618b3167dc234c58fff89316157638c5875d8a316177630c587858831619163f4585c58bd163f16374584f589d1618b63b4586358ad161736334586e588d16141a3d4587068b516193e35458600895161862394586868a5163ffe31458588885161dba3e4586d68b91613ba364585d6899162f5a3a4584af8a916141e32458532889161aca3c4584888b1163e8234458bd08911610423845863a8a11610aa304592608811613aa3f858fb88be1613e2378586af89e1618723b858bea8ae163e9e3385860288e161b923d8585688b61640c217d09ac2c230c4b0b083b1cc2c38ec530b0f0b18c2c262c430b0ccb1f42c2aec5d0b095b1b42c348c4d0b0a0d1d42c3834550b0ef51942c31d44981228584cc8f2163f3a173c9642c9d241a1934858618892161d0a388586868a216118630858fff882163e723f05869c8bc161c72370586ef89c16171e3b058fa78ac16480a3305844188c1616863d0594308b4162e763505845d894161e16390587458a4161996310584358841615763e05872d8b816519236058706898161c8a3a059a028a8161a46320584ba8881649823c0587788b0162f5a0c389a02c358c1185240587428e016118628059afc8c0162e762005845d8ffe61e162ff987458dfe6199627f98bed8efe615762bf9872d8cfe6519223f985068f7e61c1a2df9874c8bbe26bf30d0d12fcc230c73f30b4314fcc5d0c63f30b0310fcc5df47df308fd18c84bbe655a236f9846189be62f863af984ba8abe67dd224c0997cc21b4129922f987428f3e64c322cf9867d8d3e6133224f999248e3e610ba28f99cbc8c3e6187620f985648fde619162f798555837a26ef3090d13bcc3aa476f30aa915bcc5e2466f317c9074648de61d0a3d7986868b5e61d3235799cbc895e613ba094c9cbcc367452f3092518bcc5cf442f33be107724f9e610022e7984898d9e616a6267986b98e9e671722a7997a88c9e61d52227985548f1e617122bb8963cc200468f30c53123cc294c70f32f39143ccd4e460f30c13103cc344c7f730a6d17dcc2e246f73095313dcc244c77730aa915dcc7f24140133b99adc88ee61a263db985298b6e6467221b89adcc2d4c4b730d731cdcce2e453732f5118dcc5f24155121b984c98fae614a62eb987598dae66c7226b985088eae613262ab985e98cae62e6622b987598f2e618162cb991d08d2e656a224b9848289c627173090d145cc2d4c6173))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cdd85b28b37615ea34dd85f589376187a38dd87458a376145230dd9cf0894c241bb08411faec28a43f512f5d84d48dd7614be275d86188ed7648422b5d86d08cd765042235d85858f57611162d5d87858d5761916255d84f58e57618b6295d841d8c57615d6215d85068f9761c1a2e5d8b9e8d97616e2265d84728e9762f622a5d85328c97615ea3158912ec5ffc78bb1fff162ecae7468bb0b47122ec2b9c70bb0e7f142ec277c60bb0c95102ec297c7f3b279d17cec90846f3b34a9058549e767ca208689dcec7f6416512b9d8bff8ce763ffe239d968e8f6761b0e2d9d85338d6763ebe259d85cf8e676112a299d998888c72633b0d0d10cec26ec7d3b0e8b174ec7d6c60a1369d849c898824d3b0e6305a14ea7618022a9d90808ca7640a2229d8b9e8f27617522c9d84348d2761076249d861d8e2761842289d87858c2761916209d84208fc7610362f1d868d8dc761a82271d8fa08ec763eca0ee4958ec2254663b2101118ec81447a3b242104344b4761802351d8618894763ffe391d970e8a47612c2311d85b088476160e3e1d864a8aa625c3b0d0d1b0ecffb44c3b0c951d0ec9f44543b28c9190ec2ea4443b0e8b1e0ec7d6c583b30d11da84d07614ea241d8bce8e0766d120e0c940ec7df41c59301d844a82e7a403b242105cf4ffb63ffe2fed85af8dfb611be27ed876f8efb61a0e2bed87538cfb6134e23ed86cb8f7b63f9e2ded84b78d7b67eda21d492f6c25244af139ed84dd8a7b61d160a8a98f6c7df42e8521ed85a18fbb6110635f89776c5ff4178536ed8bd687ea24ddb09111bda4ebb612060d229576c33e4126132ed9fb689cb245db0c7d05214f3b610022ced84868d3b62f9224ed85e48e3b61d1a28ed86248280261db1fff1076cbdb47edb0a95064f4bdb648da272c9bb6c7d0c4edb0d931db6c214c56db0c1319b6c324c46db080b1eb6c7fcc5adb2b5117564d5b61b26256d9b1287e4a72db0bdd06914a5b656a20c4298b6c243442db1f431f36c254c5cdb17531b36c304c4cdb0f131d36c39cc54db080b1936c5fcc44db0e8d1e36cad4458db0bc31a36c7ef41485246d8fff8e1b61c6a0c9e9436c343460db0aed1036c2db412993fad87428beb6610237ad86cc89eb616b63bad8fad8aeb61e1633ad874588eb616d63dad862d8b6b61d9635ad84dd896b6645a39ad85068a6b61c1a31ad9304886b6745a17c49f56c3a7419d12ead85e18dab63ffa0c429356c3834755b17a31556c296c655b0c8b0fdd48ab619563cad84558a2b2595b0f0b1a56c322c495b172b1c56c2aac515b0e6904f44c2b61a1a20ad850e8fcb6129a2f2d84ed8dcb61e160b5a9396c230c765b1fff1596c327c665b2c2d1196cc1047a5b0b5b1696c7d6c6a5b0f0b1296c3a2c725b0c5b1496c3b2c625b09bb1096cc8b47c5b0a0d1716c38346c5b08751316caa141a453a2d86188a8b6421208c29916c3a14445b0c091e16c282449812c2d87428d0b63ffe242d93668e0b61472282d90ea8c0b61812202d85048ff36138a2fcd92608df36199627cd87658ef362e722bcd845c8cf36127223cd859c8f7361e162dcd87458d7362e6e25cd86ef8e7363e9e29cd85c78c736125621cd84f58fb362e762ecd85458db3672ea35f89366cab34759b080910c64ab361d0a32cd868688b363ffe3ccd86048b336141234cd856289336138a38cd92608a336199630cd8765883361b963f4d87858bd361d16374d85c589d3612563b4d84f58ad361076334d8b9d88d3615163d4d8fad8b5361776354d8b9e895367c9a394d864c8a53654ea314d86bb88536173a094c9f26c34345c9b08c31b26c7ffc4c9b378d1d26c2534549b17cd1926c2e74449b099d1e26c2f34589b0b651a26c35dc489b0d231c26c5d0c509b24211826c2f74409b0ddf1fc6c5cdc5f1b33b905074de361a1a278d84618ee363ffe2b8d84c68ce3613ba238d9cba8f63615ba2d8d90648d636141e258d8b9b8e6361a46298d86ef8c6365c4a24e490c6c3a147d1b0d0d1746c230c6d1b1fff1346c8754751b0cc51546c2d14651b28c91146c9f44791b0e8b1646c2a2c691b0a2b1246c36ac711b1fab1446c3bac611b0beb1046c5e6c7e1b1f5b1786c2cec6e1b08bb1386cced4761b098d1586c3b74661b095f1186ca9d47a1b39751686c5cdc6a1b2c0d1286c377c721b23751486c5cf4621b0add1086c36b47c1b0bad1706c250c6c1b0a651306c328c741b0d231506c2aec641b0e551106c3c2c781b0c5b07064b0361802340d8742890361a1a380d84618a0363ffe300d85888803646ea3ff584ee8bfd615ba37f586d689fd6175a3bf585078afd614ca33f586b288fd667723df584888b7d63e8235f586bb897d6108239f597128a7d6104231f58691887d615763ef586dd8bbd6177636f5878589bd613163af585c58abd61c9632f5865588bd618b63cf584558b3d61b9634f58706893d61cd238f5863a8a3d610aa30f59260883d617c23f7584ea8bdd63ee23775877489dd61abe3b7585648add62faa3375865c8ae1246eb0e3b1ebac262c5aeb095b1abac38344aeb08751ac24e5d61802297586868c5d64842217585b28f9d61aca2e7584368d9d6174a26758bd48e9d613820840953ac300464eb1fff113ac226478eb0a99163ac283c68eb1737123ac38a470eb2421143ac2d9460eb17a9103ac35947f6b09c117dac2e94108137b5860989ed613a60d189ddac3c2c576b0abb1f704ced61a1a23b584a68f6d64b6a2db584ce8d6d6644a173c92dac3004736b0d0d14dac230c636b1fff10dacd6147d6b3c95175ac5cf46d6b0d77135ac2a74756b1fcd155ac2f34656b17cd115ac3264796b39d5165ac327c696b0b65125ac2994716b2421145ac2884616b1737105ac21047e6b0b41179ac20246e6b2235139ac7e94766b3a35159ac2e3c666b1779119ac36247a6b2135169ac377c6a6b0943129ac340c726b0ad5149ac348c626b23d90506484d67cf23e3599dc8b8d61a2636358469898d61da639a89d1ac3a14546b0cb9191ac216415b1) (ReplayFast.packedGroup 6 0xe851529c343464a708c31129c3a7c78a70add1629c36b468a717ad1229c348c70a70ba91429c7ea460a70abb1029c3aec7f270bbb17c9c5d046f270f0b13c9c322c77270b8b15c9c21046727082b11c9c20ec7b270c6b16c9c372c6b27082112c9cc92473270c3914c9c25dc63270ec910c9c5d3c7d2709f91749cda746d2717b11349c7dc44b413a939fbe8343255270a3b1949ceb4412c9229386008f24e2f3a2c939d4e8d24e5ed2249397be8e24e1d0a28938bce8c24e2ff2209386fc8fc4e2e7a2f1387648dc4e69620c3a9389c38d42f3d3b1384008ac4e10623313848888c4e1c323d1387888b44e1232351385e48944e120a21109c89c30c452270e851889c230c42270ba31f09c7fe45c270c0d1b09c2bd42f61261386868e84e11862a138fff8c84e6c8622139cf18f04e43c62c138fc38d04e12ce2413846f8e04e192a2813856e8c04e175a20139a0e8ff8e51922fe39f808df8e1a4627e387458ef8e2e7a2be3855d8cf8e17d623e387858f78e18b62de387068d78e11ca25e3853285e7a73c708c314f1c7ffc63c72cc305af4878e18023ee386188bb8e3ffe36e39f3189b8e10c23ae384b08ab8e1ac232e385b088b8e14f63ce386bd8b38e17f634e386038938e160e38e386a38a38e120230e3864a8838e66fa3f6394648bd8e3e8e3763874589d8e14563b638fad8ad8e62c633638b9488d8e15323d638f9c8b58e1342356384838958e45f2396391bc8a58e67720efa98b1c7dec42c7267d112e4f98e48462e6395318d98e158e266384938e98e19ce30229531c930c64c708011131c243478c71fff1631cb08c68c70a991231ce68c70c709091431c342460c70b091031c365c7f470c9517d1ccdf46f470edd13d1c2d74774709dd15d1c7f5c6747179711d1c205c7b471f3916d1c24446b470e1912d1c9d64115139a386868a68e118631a38fff8868e6e463ea398118ba8e1dbe36a3864a89a8e683a3aa394648aa8e7e0232a3856e88a8e175a3ca387458b28e2e7a34a386918928e17d638a3855d8a28e1e1630a3862d8828e1c1a3f2384728bc8e14ca0c5e9b91c20c44e471f431d91c7ffc564708791991c31e446471fcf1e91c36bc5a470c951a91ccdf44a470edd1c91cfc0452470b5d1891c27744247086f1f11c30bc5c4732491b11c2fdc4c471f391d11c21dc544709111911cd6e4444709191e11c344c17a52c2384618d08e598622c29211c230c70471fff1411cb30c12dd302386008808e18623fc38fff8bf0e498637c3936189f0e17223bc38bc88af0e134e33c3864a88f0e51923dc387458b70e1b3635c39c5e82a9a4b87083b1ce1c38ec53870f0b18e1c262c43870abb1f61c256c5d870d231b61c33d4141926c38fff8eb0e79862ac386838cb0e1d4e30ec9161c7ffc7c853cc384618b30e192a34c39a0e8c8f249870d0d1c61c3c84518729431861c5eb4418709a113a14fd0e3ffe2f4386838dd0e1d4e35ec93a1c7ffc76873e4315a1c3254668732a911a1c81447a870e8b16a1c7ea46a870a8b12a1c2fac728736fd059b4a50e1342314386e38850e50fa225c9f21c5cdc5c872b3d112e4d90e2ffe26438fff8e90e3f7e2a43853f8c90e130e224386c38f10e18ce2c4385338d10e1aae244385978e10e13de2843849f8c10e3ebe20439b018fe0e44ba2f838bff8de0e196e2783854c8ee0e41062b83841d8ce0e1476238387858f60e1d162d8385858d60e1576258385f58e60e1176298392418c60e12fe21838f9c8fa0e6d062e8387908bbf26d070e851341c230c750717ff1541c2b74650709dd1141c348c79070b0f1641c5fe4690733b9067b4920e118638838ba18a20e1686308387518ebb2410709a119814fc0e1d0a2f038bff8dc0e2f12270384248ec0e19ee2b03877c8213a660717ff1181c2e7c7a0708951681ccdf46a0732491281c27747207097f1481c33dc62070b0f1081c7ce467713e03856e8b80e13760d229b01c5ffc4c0709891d01cd3f454070cb71901c2a64440709a11e01c5ffc58073bfd1a01cc07470052403864587cea700717ff1401ccdf46007173d1001cc9247ffb097f17fec2a746ffb0cf713fec7ce442693bfd86008aff62ffe33fd841d88ff618763dfd851d8b7f61e1635fd8645897f61d1639fd85858a7f6185631fd85f5887f64dfa3efd8ba08bbf6173e36fd844a8cbf24dfb0e851d7ec2b2455fb0ef906644cbf6180222fd85b28f3f61aca2cfd86928bed269fb0d0d127ec5ffc71fb0b9f147ec225461fb3311107ec81447efb24211b764bdf62e821fa89bbec5ffc4efb08991dbec2774161d2b7d8bd68343266fb0d0d11bec9d247afb08c316bec5cec6afb08bb12bec3c2c72fb0e8b14bec2aec62fb0a3b10bec5cf47cfb0da31f704b9f64842367d9cee8d7024cfb0c011d3ec30c454fb1fff193eca1f444fb2b3d1e3ec258458fb0b611a3ec2c1c48fb0b471f0e4e1f613ba0efa943ec300460fb0c31103ec34347f7b1fff17dec2c446f7b0b9113dec5e44777b09a715dec2b9c677b0d0111dec32047b7b0b3116dec32546b7b205112decd074737b28c914dec3a2c637b0c4b10dec366c7d7b1f5b175ecaaf46d7b094d135ece2f4757b1fa11b764aaf61a1a32bd84a488af63f9a3cbd85a48b2f6100a34bd8b9e892f64d620e6a9c5ec3894517b1fb506aa4c2f61a1a20bd87908fcf63f522f3d85538dcf616ca273d86b28ecf6145a32f8959ec7ffc667b293d119ec2d7c7a7b08df169ec3b7c6a7b09df129ec341c727b0ea711f64a4f61a1a313d8461884f6192a3e3d9a0e8b8f6587a363d9220898f64b023a3d86ce8a8f6129a323d856e8f2a2447b08991e1ec32643f6d2c3d86868d0f61186243d8fc68e0f61046283d97ae8c0f614be203d91288ff761e162fdd85858df76199627dd8bed8ef767ca22bdd8fd48cf7673ba23dd85f58f7761d162ddd872d8d776147625dd976e85cf273bb0c0114eec359463bb0b6510eec34847dbb0d2504204bb76180236dd861889b76141a3add87068ab7616e232dd847288b762f62)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2298cdc7ffc4337369b1f4dc32547ed92e9b8fff8aa6a6d371fff134dc8a6c7537329b154dc337c43a9329b9c688fcaa453708011e4dc20c45937090d1a4dc3434493708c31c4dc7ffc51370ebd184dc26f441370bbd1f8dc308c5e3709df1b8dc297c4e3724ab1d8dc5ca4563739eb198dc7ce4463730d11e8dcadac5a37173d1a8dcc9244a370a6d1c8dc2d7452370a9d188dc37dc42372c791f0dcf9e45c3721031b0dc84d44c3723391d0dc344c54370c8f190dc2e24443708d31e0dc3b4c583717331a0dc7ccc483708b31c0dc302c503717dd180dc29a4403717651ff5cad445fd7083f1bf5c23a44fd70c451df5c338457d7093119f5c384447d70cf11ef5c5f945bd70cad1af5c22944bd7319505544e7ae180229eb86188c7ae1bfe21eb99448fbae44922eeb94308dbae2e7626eb845d8ebae19762aeb9b558cbae2e7a22eb87858f3ae1d162ceb84c58d3ae199624eb86758e3ae1cb628eb8bf58c3ae1c1a20eb85b88fdae11ca2f6b8bd88ddae14ca276b85b28edae11ea2a5495b5c200466d70c0111b5c20c47ad70c3116b5c3a146ad7090d12b5c2c4472d71f3914b5cc34462d7173d10b5cc9247cd70a9d1735c37dc6cd72c791335cf9e474d721031535c84d464d70d131135c262478d70d891635c5e2468d70b891235c234c70d70ed31435c393c60d70e8d1035c29a47f5709f917d5c2dcc6f5708e913d5c324c77570ce115d5c224c6757093111d5c28047b571f7116d5c37046b5717b112d5c332c73570f0b14d5c7e2c635717ab10d5c89447d570cd91755c2d042f4136ab8b9d89aae11763aab87858aaae1d1632ab866588aae1cb638aa9e55c7ffc59570cdf1a55c277c61d924ab972182eda71570c311455c383461570a0d1055c2dc46c253f2b86868bcae7e02372b92c08f0aa4e570c311d95c3434565708c31995c5ffc46571fff1e95c22d45a570cb51a95c255c4a570eef1c95c34fc525708bf1895c36fc4257175f1f15c32545c570c0d1b15c316c4c57095b1d15c3c2c5457098b1915c2d6c44570e3b1e15c253458570d9d0b9e4d0ae1862242b86868e0ae1186282b8bff8c0ae3ffe202b8bc68ff2e3f1a2fcb84268df2e189a27cb84c68ef2e78962bcb8b9a8cf2e116a23cb865a8f72e190e2dcb87438d72e2f4e25cb84338e72e14ae29cb84978c72e19de21cb869f8fb2e3e7e2ecb84df8db2e2ebe26cb864a8eb2e181a2acb862d8cb2e1cb622cb84ad8f32e1e162ccb87458d32e131624cb85858e32e1a5628cb85f58c32e1c7620cb84ee8fd2e64922f4b8bd68dd2e1a1e274b911e8ed2e11ee2b4b98a58cd2e5f52234b8bdf8f52e72962d4b86cf8d52e4206254b973e822da72970f2114a5cdbf41b3d314b9b258852e1e423e4b84d08b92e3f5208b69b25c892c4c9717bf1d25c367c549721031925cd70476a5224b859a8367a789717ff1625c7ffc689726131225c2f547097340b1425c7efc60970a7f1025c261c7f170d8717c5c319c6f170a6713c5c355c77170b2f15c5c27bc6717093f11c5c7d7c7b17377d16c5c5ffc6b17360b12c5cfc2c7317318b14c5c34d4173d318b8bff8862e12fe3e8b8bff8ba2e173e368b844a89a2e40a23a8b96b98aa2e7526328b865b88a2e3e723c8b8bff8b22e13ba348b9b418922e161e388b855d8a22e4206308b87858822e4d320cf69f85c3a145e1717ff1b85c5e744e170df91d85c213c56170b9f1985c2254461720511e85c5cf45a17083b1a85c3c2c4a170b0b1c85c2aec52173a931885c32dc42170d391f05c34d45c17368304bf4d82e2ffe260b980e8e82e40a22a0b8bff8c82e1342220b865b8f02e173e2c0b99888ea4a6817380b1205c38d4120d380b98058a02e1c6a0aa69805cb7cc40170e3504cf4ffce10022ff387398dfce16e627f386098efce19262bf386c98cfce112623f38be88f7ce19a20a0096f9c91b46be70c0112f9c30c473e70e8514f9c230c63e70c9510f9c81447de727131779c8f4c6de72d731379ce5cc75e717291579c277465e72b7d1179c2ea479e71fa91679c3c8469e717411279cfd4c71e708411479c88f461e71fc11079c20847ee70bf917b9cc9246ee7083b13b9c3c2c76e70ccb15b9c5f2c66e70abb11b9c5ec47ae733b306f84b5ce118635738545895ce1d163e029cb9c3b7452e7217319394c5ce1342093690b9c268476a53e73866683aa25ce708451b39c8ce44ce70c431d39c314c54e70c1304f94c9ce68e62273844c8f1ce15322c7384ee830da68e73f531239c38d47965387385e48a1ce11c230738500881ce58023fb384498bece182637b3864989ece12a63bb385b98aece5ea2377899d9c3bd41a4523b384be8f6ce1ca22db38bca8d6ce3fa225b38bd98e6ce1c260b9294d9c238463670bc90500486ce1b263eb384298bace182636b3864989ace1ce63ab384058aace3fe632b397a88a5b245670d89109a4f2ce14de2cb3862f8d2ce1d2e24b385e78e2ce1c0e28b386538fcca61670c0f1059c840c12ed3f3391998bcce13ba3733992489cce181e3b3384bb8acce42063333849a8397a466708c31e99c20ec5a670c3b1a99c38ec4a670f0b1c99c322c5267098b1899c332c4267081b1f19c2aec5c670d1b1b19c256c4c671f651d19c348c546709351919c397c44671f391e19c30c458670e851a19c397c48671fb51c19c303450670ef51819c5ec440670bf91fe9c25c45fa709f91be9c25dc4fa709e51de9c363c57a70d8919e9c2a74426923d386008f74e1d0a2dd384618d74e162225d38bce8e74e2ff229d385d18c74e3ff221d38b9e8fb4e10762ed3861d8db4e1c7626d387858eb4e19162ad384c58cb4e199622d3840d8f34e12962cd3868d8d34e12b624d39c898e34e3eca28d39ff08c34e19ca20d38560837827ea73b5317a9ccc446ea72b5313a9c3b7445253b53871a82cda56a7331119a9c277446a73a931ea9c303c5aa70bcf1aa9c381c4aa70ca71ca9c3b7452a7080918a9c2a7c42a709111f29c7f546ca52e53847a85ec26ca70c011329c30c474a7) (ReplayFast.packedGroup 6 0x2d1795a88d45e3faa2517988b8e45e5c2e2917864c8f85a622f36e7108bc5de47c2f0e3504bb4b85e1062361784868985e3e863a1785ff8a85e2ffe32178fff8885e188a3c1793738b05e1d2a34179b738905e67ce38178fc18a05e1486301784318805e165a3fe785e18bf9e1ada37e7845189f9e119a3be785da8af9e18e2095899f3c243447cf1f431ef3c39f45bcf0c7d1af3c3a344bcf0bc31cf3c5ff453cf0e0518f3c318c43cf0c431f73c233c5dcf172d0faa4db9e1c6a0d8e9373c7d0c75cf2ce71573c21f465cf097d1173c2f0c79cf0e0505474b39e106234e784868939e3e8638e785ff8a39e3f0630e785218839e165a3f6784318bd9e1ada376785e189d9e119a3b6784518ad9e68ce29c699b3c243446cf0d0d1eb3c7d0c5acf08c31ab3c2ffc4acf0b5b1cb3c2aec52cf0d2318b3c7e8c42cf0bc31f33c38d45ccf0d8f1b33c397c4ccf0c7d1d33cad4454cf1f831933c290c44cf0b2d1e33c35b458cf0d4d16c84d19e188a246785028e19e2f322867872c82a3a60cf09a1051b4819e1e163fa786658c71a5f4f09611bd3c2d847fc127a786008ee9e1a1a2ba784448ce9e5dc223a7860b8f69e17ba249096d3cc71c6b4f28c71b634969e528e39a79d498a69e633a31a784a68869e5c8e3ea786918ba9e16b636a78bad89a9e148a3aa787858aa9e191632a784f588a9e18b63ca7841d8b29e3f9634a785758929e2e7a38a786b18a29e1bba30a79a908829e181a3f2784728a81a5e4f0c011b93c34344e4f36271d93ca89c564f08891993c2dec464f31271e93c26845a4f2ee11a93c34ac4a4f36911c93c3a2c524f0e5b1a604c49e1d0a212786048f89e17ea2e2784d08d8426c4f0e3507374989e2f3a3a27853a8ec42544f20511913cd11c444f0d0d1e13c38d4584f09071a13ca31c484f36c71c13cc71c504f2bfb1813ccc44404f1fa91fe3c21a45f8f2f691be3ced444f8f0e851de3c230c578f083b19e3c38ec478f0f0b1ee3c262c5b8f0abb1ae3c7dac4b8f381906914e71e3fca1f6494e3c36d4126131c786188871e1d0a3ec786048bb1e141217b09b63c34344d8f08c31d63c332c558f0dcb1963c3c2c458f0b8b1e63c20ec598f0bbb1a63c5cf4498f0d9d1c63c5e7443c128c787428c31e118620c785ad8fd1e3eb62f4787858dd1e1d16274785b58ed1e10762b4784dd8cd1e2e7a23478bce8f51e1a462d4785b18d51e1ac625478be28e51e1812352094a3c3674628f29fb10a3c24947c8f2a930b9e4b91e1d0a364786868991e11863a4798ce8a91e129a324786918891e16b63c4787858b11e16d638189a23c3004488f0c311c23c3a14508f0d0d1823c230c408f0b791fc3c7d145f0f0a451bc3cd0ac4f0f2b071dc3c2584570f0b6119c3c2404470f08811ec3c22c45b0f09071ac3cff844b0f39791cc3c30d4530f094d18c3c2d6c430f175b1f43c7d6c5d0f09a11b43c3c2c4d0f0c8b1d43c3a2c550f1f7b1943c20ac450f083b1e43c232c590f0e2b1a43c31ac490f09bb1c43c7ea4510f08691843cc924410f09d11f83c348c5e0f0ec91b83c2f744e0f0e631d83c356477392b0791e988c1a660f0d6d042148c1e1a1a3d0784618b41e680e35078b9e8941e1b3a390784a68a41e16b631078fad8841e1e163e0787458b81e18b6360784dd8981e1a463a0786b18d302540f0c011903c30d4440f09651e03c7e94580f0921144c4d01e1a1a2407841d8e01e1876280787858c01e1916200785ad8ffee1a362ffb84a68dfee1b3a27fb871a8efee67f62bfb84d082cda67f70c3111fdc34347bf7086916fdcaaf46bf70a2d12fdc2dc473f7097106f24a7ee180231fb9ae0887ee563a3efb8ba48bbee1a4208409b7dc30044df70d0d1d7dc230c55f71fff197dcaeec45f72cfb1e7dc2e046c752cfb86008d3ee41f624fb84c08e3ee1b0228fb84238c3ee54f63162907dc34347ef708c317bdccdec6ef70a4d13bdc393476f70c2315bdca9ec4955337b860088dee1a1a3d7b943d8b5ee44f6357b90bd895ee6536397b84128a5ee184a317b840f8f66a42f70c011f3dc34345cf708891b3dc335c4cf727d11d3dcbb8454f70a99193dc26845375227b8fff8f1ee16be2c7b876f8d1ee172e247b8fe78e1ee1ade2e9a943dc7ffc60f70c95103dc2d7c7f770cdf17ddc3b7c6f770b9713ddc7f3c77770d6f1fa14aeee3ffe33bb868e88eee3f0e3dbb84b38b6ee11ae35bb8ff7896ee2efe39bb942d8237a53770c0118ddc343443771fff1f5dca4ec5d771f811b5dc22244d770c891d5dc2a2455770e89195dc2dec45770ec71e5dc3c5c59770b971a5dc395c49770cd71c5dc2f5c517717d7185dc2a0441770c951f9dc9f445e773f011b9dcbb844e770ba91d9dcc92456771fe7199dc265c467728391e9dc20dc5a771f391a9dcb1e44a773dd91c9dc8ce442b1293b86008c4ee1a1a213b84618f8ee3ffe2e3b98ed8d8ee2f02263b84d38e8ee1ace2a3b85738c8ee1902223b864a8f0ee683a2c3b94648d0ee1d16243b87758e0ee17d6283b8fad8c0ee129a203b86ce8ff6e2e7a2fdb841d8df6e1c7627db87858ef6e13162bdb855d8cf6e12b623db86918f76e141a2ddb867a8d76e3eea25db8fd28e76e154e29db84928299263b70c0110edc30c47db70d0d176dc7ffc6db73b5b136dc360475b70961156dc2d8465b70b07116dc211c79b70b47166dc325469b728c9126dc3a2c71b71f5b146dc253461b70d9d106dc5cf47eb70c3b17adc322c6eb70d1b13adc2c941dc93b5b8fff8ad6e78b6335b932d88d6e72b63d5b98ad8b56e192a355b85af8956e1dbe3caa9cadc7cf452b70ebf182d4c56e3ffe215b952d8f96e16be2e5b866f8d96e1dbe21d4932dc2bbc74b70d1f182d4a96e7e56325b8b9f8896e3efe319a9e2dc7ffc58b70ecf1a2dc7f3c48b708af1c2dc2ebc50b70c951f954c16e1802205b86868fe6e3ffe2f9b98cd8de6e104a279b86128ee6e1ade2b9b840f8ce6e163e239b864a8f66e51922d9b87458d66e17d6259b8532839ba7337329904614a66e47b2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bef8bd08afbe120233ef86808c71a47df0c011ef7c30c45bdf17291af7cd1bc4bdf0b811cf7c5e0453df0b9118f7c5e4443df0aa71f77cb5bc5ddf336f1e774dbbe118626ef85ad8ebbe3eb62aef87858cbbe1d1622ef9afb8b80a79df0d0d1677caa3c69df0d9d1ab7493be6cde38ef85068a3be3eea1fa49877c230c41df0add1fb7c348c5edf0abb1bb7c26ec4edf0f0b1db7c3a2c56df083b17d44cdbe1186236f9f708f5be451e0aba96b7c5e746adf173d12b7c30ec72df0c8b14b7c266c7179316f8686885be105a3e6f94ed8b9be738e0ce49b37c34344cdf08c31d37ca32454df0e8b1937c7d6c44df094d1e37c367458df25c30b9e4d1be1802246f86188e1be1d0a286f98978c1be158a206f85dc8febe13722faf93e88debe683a27af94648eebe1d162baf86258cebe1dd623af85f58f6be1b362daf849d8d6be535e25af84c08e6be1b023e4e94d7cfc04635f399b10d7c5cf47d5f32491757c36746d5f0dfd1357cd4bc755f2d2f1557c3004655f0c311157c3434795f0b111657c2c04695f0a811257c3134715f36c11457cad64615f0c5b1057c296c7e5f0f0b1797c322c6e5f081b1397c252c765f1f651597c7ed4665f3ab11197c38947a5f342106f04b4be461e08c29a97c30044a5f0d0d1c97c2094525f0c2512cd4c4be1802212f86868f8be705e2e2f97e78d8be104a262f86128e8be140e2a2f92cd8c8be13d6222f85f58f0be1e162c2f87458d0be1996242f98e38a322705f0c011417c3434605f08891017c2dec7f9f350f17704bf3e118637cf91e789f3e683a3bcf91878af3e180233cf9f27830c2479f0c011ee7c30c45b9f0d0d1ae7c230c4b9f3a0f1ce7c2584539f0b6118e7cff84439f09071f67ce5e45d9f24cf1b67c25344d9f0b5b1d67c7d6c559f0f0b1967c3a2c459f0c5b1e67c26ec599f0d231a67c358c578124cf86868e33e118628cf856e8c33e175a20cf86918fd3e15762f4f87858dd3e13d62b4e93a7c3a2c769f0beb15a7c389414c9334f868688d3e11863d4f8fc58b53e1896354f87858953e1d16394f85ad8a53e1576314f851d8853e47220d229f27c25845c9f0b6112584d93e1e42264f90278e93e3f8a2a4f86038c93e3e4e224f854b8f13e741e2c4f98278d13e4fee0a6e9227c3a14709f0d0d1427c969c1185304f871a829ba409f0c011fc7c30c45f1f208f1bc7c2e044f1f17811dc7c2e44571f179119c7c8144471f280b1ec7c3a145b1f0d0d1ac7c8f0c4b1f0ac51cc7c2684531f0dc718c7c2a9c431f08691f47c7ea45d1f2b7d1b47cb23c4d1f173d1d47c3674551f094d1947c2d6c451f0f0b1e47c3a6c71792c8f841d8d23e1476248f87858e23e1d16288f85ad8c23e17d630bc9047ce3dc7e1f2a0f1787c230c6e1f3e0f1387cd43c761f3d0f1587ce83c661f341d1187cc8f47e553d0f977b8b43e13420be69a87c24ac4a1f206713e84e43e1062290f8fa18c43e3ffe210f8f9a85d927c1f0c011707c30c46c1f09611307c2d845bed3a0f97fb83a12541f0c011907c3434441f08251e07c281c581f0e6f1a07c2d94481f09eb1c07c2fac501f0f0b1807c3a2c401f0ccb1ffbcc71c65512ff78fa28dfde158a2da693fbcd07477ef28c915fbcfcac67ef0e8b11fbcb5cc7bef0beb197e4b7de73ee09069afbc230c4bef173b134e4e7de3f6a29f787128c7de16ca21f785728fbde51420dea977bc30046def0d0d137bc222475ef0c890bd44abde71ae2dd6997bc290c45ef090d1e7bc7d0c59ef087d1a7bc29f449ef2eed07464e3de1d0a28f785ea8c3de5e4e20f7851c8fdde158a2f7790b98ddde2e52277784dc8edde17722b77855c8cdde4016237796bb8f5de1c6a0bce96bbc85dc6aef0d1f12bbc2d3c72ef098f14bbc227c62ef24d71f5b485de10023e778fa18b9de736e367786c7899de149e3a77850b8a9de151e327784a7889de186a3c7785508b1de11423477982b891de2f1e387785008a1de164630778701881de15a23fb785098bede122637b7858989ede1c263bb786898aede1e2633b7849988ede18163db78fe98b6de178635b785cc896de1c0a0dd89cdbcc6dc536f0e35062f4c6de172a21b79a6b8fade10022eb784868dade3e8626b784618eade17fe2ab78fff8cade101222b785508f2de11422cb785008d2de102624b785098e2de122628b785898c2de112620b786098fcde1c262f3786898dcde1e26273786498ecde10662b3785998ccde18e623378bb98f4de19e62d3784f98d4de1416253784398e4de1a16293785298c4de181621378fe98f8de1b662e3785b98d8de7a2e263795a88e8de5bae2a37873e8c8de18fa2237874e8f0de1d1a2c3785e18d0de5a2e243785018e0de3f46283787028c0de6492203786218ff5e10762fd7871d8df5e1a5a27d787858ef5e13162bd785318cf5e157623d784ad8f75e16ea266096ebc24346baf1f4312ebc2ffc73af17ff14ebc7ffc63af1f8310ebc290c7daf0b2d176bc200c6daf0d6d136bc2f0c75af0b4d156bc233465af08f9116bc228c79af0959166bc3144176934d7871a85d3a49af097d1c6bc200451af0831186bc243441af1f431fabc2ffc5eaf17ff1babc7ffc4eaf0aa11dabc228456af0e5119abc280446af08131eabc244c5aaf0c131aabc344c4aaf08331cabc2ecc52af0c7318abc5dcc42af09f31f2bc302c5caf2b511b2bc7e0c4caf0a431d2bc2cb454af0d6d192bc7d3444af08cd1e2bc7e5458af09591a2bc3c8c48af0a710bda4e15e124a285784a4838b260af0801102bc24347f2f1f4317cbc2ffc6f2f080913cbc2a84772f08a115cbc2804672f081311cbc284c7b2f091316cbc2c4c6b2f089312cbc304c732f0e1314cbc344c632f0f1310cbc324c7d2f0833174bc2ccc6d2f0c73134bc5dcc752f09f3154bc282c652f0873114bc294c792f0c0b164bc7f4c692f0db3124bc2dcc712f3d17144bcdc5c612f08bd104bc32f47e2f0f0d178bc3234660d371799b389c5e1e163b17841d8ac5e2e7a3317992488c5e153a2d169e8bc38d41cbd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5f20e0c2a7cfd833a0f2f60ddb04dd8308992760c2774181d76c1ab2095b06166e66c1840491b0615ba7ac1868696b0611866ac1869192b06157672c1875d94b06633a62c1878590b0619167cc184159730616d66cc1862d93306107674c18b9d9530618d664c186b59130610b678c199249630613ba68c186d69230612ee70c1860794306122260c1b6a0903061cbe7f41845c97d0643726f41868993d062f2677418be895d0616a26741a9a091d0696827b418ba796d066d3a6b418fea83a7a96830e8539a0c2ae418715341861898d063f6a43418fea9f506181a5d4184f8827d2da830c0126a0c3a14ea830a352aa0c2ee4ca830e9f22a0c7ea4f2830ba92ca0c350cd283174124a0c3b24e2830b5928a0c5d64c283084120a0c5f14fc8308212f20c20e4dc83174f2720c2a14ec8326931b4e5590611866641856e919061a467a41855d969061e166a41841d8bcca948332f706215c9061c0652419b4e9890615a2424186c99f10618265c4184d99b1063f664c41874a82352e8830aa92a20c3aa4c8830bc92220c2e241401784187379610611866841a820921061a46704184cb92602a0830ddd20205810613c217b0a020c265cff0309072fc0ce83cdf030d0d27c0c7ed4ef0353812bc0c3c2ccf03081b23c0c2d6cf7031f652dc0c2534d7030d9d25c0c5cf4e7033be13ac054e0611866381862d90e061ac60c0cbec0dd60412995d818fb29b606129a4d8186ce9d6063f6a6e80aac0c3aa4cb033ced05545160611327981854c89e9ab3030a5334c0c8ce44741498186869c6061576518184dd986061e16418187459fa0610765e818fad8f0aadd030b25067253a061d0a7681868695a062f3a6681853a91a0643fe7a818b9e96a0610766a81861d92a061c767281878594a061916628184c590a0619967c81840d9720616b66c8184cd932063f76748184ad952068e026481a58091206189a788184c696206810268818fa2922062f467081852a942064c4e6081876e87d9281030e853f80c3034be034f013780c2d14fa014f0187429dc06fa02570185bc99c06148a3c4aa380c3004f6030d0d2d80c2094d6030a25131352c06ea027301876394c06638e6301860690c0647a67d018bd19740614aa6d01931393406182a1f64ba80c3434aa03094d3280d04048a0359013c80c8f4c7d81590186009a4061862490185c89c4062f225101857e98406164a0b54a080c3a14fc031f451f605780618026e018618938061d0a76018461958061622660191f79180645fe7a018be1968062f3a6a01853a92806683a72018b9e94806181262018504908063e8a7c01841d9700618766c01851d930061c7674018785950061916640187459100613167801866596006103668018fcd9200616b67001868d940063f76600186259000617d63fff84ad8bffe2f4637ff8ffa89ffe43fe3bff8bd88affe2f0233ff868088ffe19023dff8bd08b7fe4bfe0aa69affc2bf4129925ff977f8e7fe1aca29ff85528c7fe134a09f490ffc30047dff2fa706184bbfe180236ff861889bfe1a1a3aff8bd88abfe62de32ff85c08253245ff0e851e7fc81fc59ff0ac51a7fca32449ff0e8b1c7fc312c51ff0beb187fc366c41ff347f1fbfcc5fc5eff0c011bbfc30c44eff3d7f1dbfc86c456ff327f19bfcfc0446ff367f0b9e4f5fe18022d7f85888d5fe553e257f85808e5fe1502297f8bd08b8e262ff0c0110bfc34347cff0825173fc309414c9367f8686899fe11863a7f85d68a9fe15ba303e993fc300444ff0c311e3fc2e4458ff17911c5e4d1fe120e247f85538e1fe1cde287f84cb8b4ba60ff323d0461481fe18023fbf86868befe677e37bf841289efe184a3bbf85038aefe114e2a2e99dfc3004477f0d0d1edfce4fc5b7f0c891adfc2a244b7f0e891cdfc2dec537f0ec718dfc3c5c437f0a971f5fc395c5d7f0bd71b5fc2c044d7f0a811d5fc3134557f0be7195fcc8bc457f0a991e5fc265c597f08c31a5fc2c44497f253f1c5fcc71c517f0ccb185fc372c417f0f0b1f9fc2e2c5e7f1f8b1b9fc316c4e7f083b1d9fc2eec567f17a1199fc5cf4467f0d231e9fc2d945a7f08e51a9fc358c3fe9253f9f808ecea727f0d0d149fc230c627f334f109fce97c7c7f30ef171fc9d7c6c7f20df131fcdb7c747f28c9151fc3a2c647f0a2b111fc2fac787f1f5b161fcdf7c687f3f01121fc2eb4707f0add141fc5cf4607f0a65101fc348c7fbf08e517efc8834157537df860089f7e18623bdf84b08af7e1ac233df85b088f7e17f63ddf86038b77e150e35df86a38977e120239df8fbd8a77e3e8e31df91bc8877e45f23edf854c8bb7e3e7229629b6fc3a144dbf1f451d6fce83c55bf0bfb196fc301c45bf0a871e6fc351c59bf1f7b1a6fc7d1c49bf3b891c6fc2a6451bf1f39186fccee470f920df86008fd7e18622f5f85c88dd7e2f22336e93afc230c76bf0add15afc348c66bf0abb11afc3c2c7abf0b6b16afc316c6abf090712afc2a9c72bf0c3114afc3a1462bf3e9f10afc92247cbf0a0d172fc27c46cbf17c5132fce78c7cc53a5f86868a97e1186325f954f8897e5d3e3c5f87458b17e3eb6345f84a68917e1b3a385f8b9e8a17e1076305f871d8817e1e163f9f84c58be7e1576379f8fb589e7e12b63b9f86918ae7e433e339f874288e7e11863d9f85068b67e2ec6359f8be28967e16f2399f9b7d8a67e180e319f8f938fc02433f0aa71f4fc241c741d2e9f87658da7e5192269f84838ea7e154e31c6954fc3004653f0d0d114fc230c793f0b11164fca47c693f0e8b124fc3b2c713f0e5b144fc28ec613f09bb104fca3247e3f173d178fc348c6e3f0d63138fc3674763f1ff5158fc2534663f08e5118fc2d6c7a3f0f0b168fc27ac6a3f0a65128fc2d94723f0a211df74a47e1802311f86868847e11863e1f85888b87e1dd6361f85f58987e3eb63a1f9b638a87e129a321f86ce8887e124a3c1f94ed8b07e2e7a341f85b28907e1442381f841d8a07e1c76301f87858807e13163fef855d8bfbe12b637ef869189fbe49de) (ReplayFast.packedGroup 6 0x40d185859fd462f165f5185a59bd463e964f5184359dd463fd65751921099d461a2247518bec9ed461aca5b51ab289ad4616424b51861a83742e6a30d0d29a8c2c44c6a30f2121a8c5f3cfaa356512ea8c34a4daa30ba526a8c7ea4eaa3092b2aa8c2caccaa30f0b22a8c2e2cf2a3178b2ca8c2d2cd2a31f4b24a8c21ace2a31feb28a8c2774c2a30d6520a8c3b74fca30dad2f28c30d4dca30d112728c5f64eca30dd10590559461802665186869194656fa7a518fd49694612566a518595929461e16725185c594946161662518ff59094610827c51869297146175a0964b628d66442f7d4c5184009d146106254518630991461cc24451847d9e14610125851864c9a146442248518fb49c1461d265051870982b4ac0a322a106005014693024790bfc8c9084528d5f9186ba85e8adf2317dd058753e463ea6779184e995e4618d20a18b3c8c35d419c9479186869ee4611865b9185b19ae461a464b918bce9ce461aea53918b9e98e4610764391861d9f6461e165d9186459b64616b64d918fdd9d6467d82094caac8d6644cb2317b922c8c24bcf32308af28c856646f62269918bd792646137e71918fbf9464685c27310b0c8c30c483230e753f48c25c413c95e9186869ba4611324e91864c9da46153256918bfb99a4618ee4691871b9ea4610ba5a9199249aa4610764a91861d9ca461e165291864598a4616b6429185559f2464bda09e8ae48c3a14d9230d0d2648c2174e92332492a48c20ecc9230c3b2248c38ecf1230f0b2c48c322cd123098b2448c5cace1230b5b2848c2aacc1230d1b2048c256cfe230ce52f88c3034de231f452788c5f74ee230e692b88c27a4ce230edd2388c28b412997b11b18896c461b3e6b118fcf92c462f9e7311ac1094c4617aa5e00b188db444862317353e88c34bcba23173f21705b446ec224d11864c9d446153255119c6899446b222451186e79e4461dde42e0ac88d4444d22308972488c31dce2235e11071b544469c226111a17090446116e7e11847b9784664926e11871a9ef829c23095722c05d84611725611ad0899846112e461184ab9e84619ae42e0ad08d4844d4230dcf2508c3bbce423081f217054846e3c26211b5f090846155e7c11871a970461a1a6c11bdf0930462e7a741186ce950461c4a6411aff091046129a78118bd696046175a681185329204613d670118ff5940461e16601185c59004616167fe185958d702bfc30b5b37f0c336c9fc30f0b3bf0c2e2cafc3092b33f0c27ac8fc30d8b173e5ef8610765be1bc50828ead7c30c3125f0c230ce7c338d129f0db784c7c308b521f0c32d4fbc30e352ef0d92843fe96de19d0793786bc0275e1902895786733a65e19988917866b8279e197b4967861352244eb4f0c7de493c31f7104985c786f9c251e1b9709878695c241e1af709fb8671a242e0af70c30c4ddc308c32770c22d4edc30cb52b70c22dccdc3272b2370c3034f5c3095b2d70c262cd5c30e3b3bb052b861c6a2a70b970c273ca5c30cef3170c5fbc85c30e352f005f3861c6a5ce19c689b386c0c24ce1b8309d386186254e1868699386118644e1bdb09e386116a58e1865a9a3861d6a48e18ffa9c386ff4250e1862d9838612b640e187859fd8613165f6185ad9bd861c764f6184a69dd866492576184ee99d8611ee476199dc8343af6c35e012db0c3004d6c31fb525b0c3894e6c35e6129b0c20ecc6c30c3b21b0c28ecfac30e3b2eb0c3c2cdac30c8b26b0c3a2ceac3098b2ab0c2c2ccac3081b22b0c346cf2c30beb2cb0c256cd2c30b6524b0c2994e2c31ff528b0c2884c2c3084120b0c3504fcc339c705725798618026e61868693986649276618b9e9598618ee666186ce9198667727a618bfb9698613ba6a618bee92986129a726185ad949863eb66261866d909861e167c6187459718617166c6184f59318612367461850d951861b16646185b29118614ca78618fb296186144268618572921861a820840b830c273ca0c30cef1d07581861c6e4061845b8e83aff430d9d2fd0c249476216fa1874293e861a1a77a1846195e8617fe67a1852691e861c9a7ba1875e96e86137a6ba186de92e86177a73a1851194e861c4663a185a390e8615ce7da185d7976861d7e6da186c69368615fe75a1852f95686a14265a1b150916863e8a79a1856296686638e69a18665926861e1671a18415946862f5661a1841d906862e767ea1992497a862e7a6ea186a193a861bfe76a1845c95a868d4266a1871a90a828d430c013d50c2edcb5436b213550c393c954308d93950c7d64a5430ec1066458a861c6a32d0a150c332cf9430ecb2e50c3c2cd9430e8b2650c24ace94309eb2a50c2a2c5cf964a1862d912861cb678a18785962861d1668a18585922861a5670a185f58b9f2a1430e853050c271481430cc53f90c3664be430e993790c26649e430bb73b90c323cae430df73390c840c8e430dff3d90c2cd4b6432da906a15ac86153a4b21842e9cc861bee53218bbc88acac64309c51d0750c863eca0ce4be90c3a14ba430df93690c29d479c14d2185a19d4862e86552194549948650324521847e8d222f243092504a6564861d0a6921af109248617aa7121bee0944861d32612184cc90486181e7e2199dc825dabc430e853710cfc049c435e013b10cc924ac430e9918595988611c21f68a310c3a14f44308c32d10c5ffcd4430a3b2510c26ece44332492910c348cc4430cf72110c5e74f84321032e10c5cf4d8430e99058753086bc0274219820950863eb6642192c0910861d16782187658c71ab0437dc12f005a086121a48218ba68f9cae0430c312810c3a14c0430cb92010c3be4ff8317c52fe0c2fa4df830f05302053f061b2677c18fc995f06182667c1878991f0610267bc1873996f062ea66bc197a8956029783090d39e0c310ca783174d0fc158f0656a243c186098202afb830d0d2ee0d3a04db830aa726e0de104eb83084d2ae0c3134cb83098d22e0cb5ccf38320512ce0c29bcd3830edd24e0c241ce3830bcf28e0c267cc383))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe732aa4c35ccca930b7322a4c304cf2930d132ca4c324cd2930a9324a4c254ce293177328a4c294cc293089320a4c25b4fc9323392f24c2aa4dc930ea92724cc864ec930bc92b24c3904140166498522901428c9309693d24c2004b4930e853524c2434949317ff3924c2d74a4935e893124c2624849343893e24c2c3cb89379713624dce2498930ef93a24cfc0ca893084f3224c3a3488931f893c24c39ccb09309733424c35cc90930b733824c304ca0930e133024c344c80930c933fc4c2a4cbf13095337c4c374c9f130a533bc4c234caf13089333c4c8ce48f130c693dc4c2804b713737135c4c2f2497130c6d05545ce2694e25389ab3898e266082173ca1c4c230cfb1317dd2ec4c2f74db13498926c4d23c4eb1330412ac4c2d6ccb131f5b22c4c3c2cf3130e8b2cc4c246cd3130a1b269852626180271898742946261a1a61898462906261a7a7e89a77895fc2bd130e853744c24349d130d0d3b44d1024ad13094d3344cc1048d130d4d3d44c2494b5130e8d3544c39cc951309733944c35cca5130b733144c304c85130e133e44c344cb9130c933644c2a4c991309533a44c32cca9130dd33244c294c891308d33c44c224cb11308a93444c8ce491130c693844c2724a11347f13044c2324811349093f84c3514be1308c53784d5fc49e130abb3b84c3aecae130dbb3384c3c2c8e130c8b3d84c262cb6130cab3584c246c961309ab3984c22aca6130e1b3184d5424861317dd3e84c7d94ba130ee53684c5d849a130ae93a84cba641e2155098bff99426161e450987349e4267626590985f49a4262ec221a8a484c2004e2130c012884c20c4c2130bff2084c5ffcfc131fff2f04d2604dc1332492704c20ecec130c3b2b04c3c2ccc130c8b2304c2c2cf413081b2d04c346cd41308412504c3704e4130a012904dd024c4130b0f2104cec4cf8130e152e04c86a4d81308912604c7d8467c174098461950262fba640985ee950c2881317ff3c04c2d6cb0131f5b3404c3c2c90130e8b3804c20eca01317bb3004c26ec801357f13ff8cc924bfe30c6d37f8c5fb49fe30ea93bf8db1c412fd57f1874299fc6db6208c2a3f8c3004f7e30e852df8c3434d7e308c325f8c39cce7e3097329f8c35ccc7e30b7321f8c304cfbe30e132ef8c344cdbe30c9326f8c2a4cebe309532af8c374ccbe30a5322f8c234cf3e308932cf8c3aa4d3e30c6924f8c31b4e3e3737128f8c5f74c3e30bdd20f8d23c4fde308c52f78c278cdde30d232778c2aecede309bb2b78c36eccde30f0b2378c3a2cf5e3098b2d78c32acd5e309eb2578c246ce5e30adb2978c2a2cc5e31f5b2178c386cf9e317e92e78c2534d9e31f652678c3b84e9e309252a78c3394c9e308412278c38b4f1e30c552c78c2994d1e30a2105b2523c61a1a70f18461943c6930260f19924903c61a467f71841d97dc618766f71878593dc619167771840d95dc616b66771876d91dc63eca7b7184a696dc6ff426b71849292dc615460e2cb9b8c3a14a6e308c331b8c5ffc86e30b0f3eb8de5c4bae33b1336b8d26049ae332493ab8c2f7caae34a7132b8c37748ae317f906915e5c61d0a597184619a5c6118a497184f19c5c615c67e70a8b8c3a14c2e30bf920b8c27842fd17e718691979c615766e7186dd939c61e16767184c588ab2ace30b5b3338c7d6c8ce30f0b3d38c3a2cb4e30cab3538c7cac51594a71841d9c9c6595a0c3aa938c2144126162718686909c6125a7c7184c6971c6155a55b0b638c3a1498e308c33a38c5d4ca8e3316d3238c3c4c88e31fa33c38c238cb0e317f33438c348c90e30a433838c5fe4a0e317bd2fc8581c61002407184869fec618a65fb185299bec618264fb186899dec6152657b184a999ec619a647b184899eec61ae65bb187549aec611524bb187469cec6169a53b185e498ec6140243b184709f6c6cc425db1840c83c42db6309e326d8c2b8c1a4575b196a882802ab630d0d32d8c5ffc8b630add3cd8c3b74b36309dd34d8c2eb493630bdf38d8c2c3ca363091130d8c2e7c83630c013f58c3a14bd6308c33758c5ffc9d637b313b58c34d4ad63097f3358ccee48d630cf73d58c2664b563085d3558d98c4956308c53958c278ca5630d233158c2aec856309bb3e58c36ecb9630f0b3658c3a2c9963098b3a58c32aca9630a8b3258c22ac89630e693c58c27a4b1630be93458c2624916317613858c3b84a16335393058c2104816323393f98c3704be630f113798c2a4c9e6309933b98c304cae630d133398c39cc8e632f511eb05ecc61d0a5b3184619acc682624b3185f19ccc6ea625331866298cc6127a433190649f4c61d165d31850d9b4c616364d3184dd950c2ea6365312a98d7f44569d65318bce914c62e7a7931841d964c6187669318785924c619167131840d944c61a3661318fb2910c2826317ff3f18c25fcbc6356313718c3a149c6308c33b18c278c419d563193a791882cc6308c32318c5ffcf4630d352d18c25fcd46333b92518c33dce463085d2918cc924c463083b2118c30ecf8630f0b2e18c322cd863081b2618c2aece8630d1b2a18c7d94c8630d232218c3894cf2178318471960c610060c42b418c7f44906317d13818c3144a0630a513018c5d44806308d11b405ff4610ba2c18afe8c230cdfa33bb504f553f46186277d1846195f462f7267d186bc91f461c4e7bd184e796f461a5e6bd1865792f462f5e73d1af4894f4618ee63d1871b90f46bba217cebee8d664418dd5dd186869b7461c6a4dd184ee9d746175a55d186d6997462fee45d190819e74618de59d185a19a746197649d184c59c7462fd62b4ea8e8c2d0cc3a31fad15a75074619fa1742bf68c3434bda30edd3768c27749da30bad3b68c36b4ada317cf3368c2c448da368d13d68cd704b5a31fa93568d814495a30b0b3968c2a2ca5a30f0b3168c3a2c85a30e4b3e68c2dacb9a309eb3668c246c99a30a1b3a68c3784a9a324113268c7d9489a32b4f3c68c5fd4b1a30c6505725a346162248d184959c346165650d18785983461716) (ReplayFast.packedGroup 6 0x6e59867b9396613327659842e95966fb3266598b9e9196610767a59861d9696614766a59878592966191672598745949661616625985ad909661db67c5985f597166129a6c5984929316690b2745984bf95166d0b264598420911661a6a7859860096166d1e229dab42cc23245039485984869c16614da5059bbcc981661552405987549fe66115a5f998fe49be665ce64f9990d999e62ef3309532bccd8f048d316799840091e6613127b99871696e662f7a6b99842192e6613e67399860994e6610266399850090e6612821fd0beccc3a14bb330d0d36ccc5ffc9b331f633accc2f8cab3357f132ccc25fc8b330abb3cccc26ecb3330a6d34ccc3c2c93330e8b38ccc2b6ca3331f5b30ccc2534833309253f4cd1a64bd330aa9374cc3aa49d3317c93b4cc2624ad330b0f334cc5f74931146998fa19ea662ffe5a9984a99aa662ea64a9986099ca661e265299840598a662fe6429986219f26614865c998bfe9b2662f7a4c9985e19d2661c5a5499863e992663e92084ea24cc3004f1330c312c4cc3a14d1330d0d244cc5ffce1330b11284cc25a4c1330809204cd9864fe330b0f2f8cc3a64de337e19278cd5fc4ee330abb2b8cc3aecce3309bb238cc36ecf6330f0b2d8cc322cd6330e8b258cc262ce6330e4b298cc27acc633091b218cc2bacfa331f5b2e8cc386cda33094d268cc3674ea3309252a8cc5f74ca331f65228cc3b94f2330ce52c8cc35c4d2330de1248cc3804e2330d41288cc2594c2330b65208cc20d43f497e19a4c097866ec326e1985ee938662fba6ac8bb0cc230cac33179d1cb6598661d0a461986869e8662ffe5a1990819a8662f924a1984bf9c86617c65219ac0c988661152421986c49f066d7d25c1984279b0661b3a4c1986dc9d066129a541985ad990661e1644198b9d9e0661a6a41d0ac0cc2ffcd03317ff240cc7ffce0330953280cc2d4cc0330c13200cc344cffd30c532ff4c274cdfd3099327f4c3accefd336392bf4c2844cfd3090523f4c2244f7d30d192df4c5d741c296be9874292fa62ffe73e984c494fa61b1263e9842790fa61b727de9869a977a61a1a6de98461937a6c3d275e984a6957a616b665e98fad917a61e1679e98745967a62e7669e984dd927a62e8671e985a1947a62efa3e60b0f4c249483d308fd3f74c38b4bdd317433774c900c1db54ee987429dba62ffe56e985cf99ba6d55246e986e29eba6198a5ae9874c9aba613324ae985879cba619ee52e9908198ba612fe42e98bf69f3a610125ce984869b3a61a1a4ce98bff9d3a6b6d254e98549993a6132644e986099e3a61a2658e984099a3a61ce648e985a99c3a61d1a50e99bbc983a61a9a40e98bc49fda6169a5f6984a69bda611524f69af549dda616b6576986e499da62ef2476987859eda6d8d20cceadb4c2004d6d3090d25b4c3434e6d30bff29b4c5ffcc6d34ba921b4c2f24fad30dc92eb4c333cdad3546926b4c304cead309532ab4c20cccad30b3322b4c32ccf2d317732cb4cc864d2d308e124b4d70a4e2d30a0128b4c25b4c2d3174d20b4c7ca4fcd30a132f34c244cdcd30b132734c3534ecd360712b34c384cccd30d132334c3c4cf4d3094d2d34c374cd4d30c0b2534c7f4ce4d30b5b2934cda64c4d317992134c3c2cf8d30b852e34c3964d8d3173b2634c34d4e8d335f90427551a6100264698418911a617fe78698bff961a63ffe68698409921a618a670698739941a6140260699e76901a611c27fa9878897ea619226fa9848893ea6103277a9850895ea61c2a67a9849891ea615667ba9867c96ea61c266ba9856982da29753090d39d4d26a4a7530c1331d4c314c875309d33ed4c39ccbb530e8d36d4c5e249b5308a93ad4c2d4cab530d1332d4c3acc8b5336393cd4c2844b353090534d4c2d741a3149a985ff9c6a612a651a98bb9986a6115241a985549faa62f12096caf54c2004dd530e932754c264ced530e132b54c344ccd530ad32354c2d4cf5530ce92d54ca6cc11516aa9868692aa6118672a98bff94aa6c85262a9854e90aa610ba7ca986ce972a62f3a6ca9867b932a6129a74a985ad952a63eb664a98785912a61d1678a98b9d962a6137668a9abf8922a61a4670a98fd1942a6147a60a985ae902a617ba7f2986ee97ca61cc66f29858793ca617be7729908195ca61222672984bf91ca610127b29848696ca63e866b29a29492ca61e227329854994ca61d266329860990ca61c267d298739974a610166d298569934a61d1a752985e1954a62f126529857c833a28a5308013c94c20c4b25308e13494c3384925376293894c304ca25308133094c314c825309d33f14c2804bc5309313714c2f249c530905068c5d8a61d0a562985ff998a62ffe462984a99e8a62ee65a29ae149a8a612da4a298bc49c8a61152522986e4988a6199e4229875c9f0a61a6a0b42ae14c2004d85337792614c2aa4e8530b732a14c2f24eb6164298461910a62ffe7829a324960a619ee6829a7a4920a6161e70298bee940a617ba602985ef900a6bf927fc9bac49ab22bf93080137e4c30c49f930e853be4c2434af930d0d33e4c5ffc8f930b113de4c2f8cb79357f135e4c25fc97930abb39e4c26eca7930dbb31e4cbce487933e793ee4c3c2cbb930e8b36e4c262c9b9323393ae4c344cab930e4b32e4c246c8b931f5b3ce4c386cb393099334e4c253493931f6538e4c3534a393092530e4c3b9483930ce53f64c3a34bd9317613764c35c49d930b733b64c3c44ad930de13364c324c8d930c113d64c3104b593089305005ab2618024ac986189cb261a1a52c9846198b26162242c9a4c09f3262e7a5cc986919b32610764cc9861d9d3261e1654c9864599326103644c985ad9e326129658c9876d9a3263eca48c984a69c32672f250c9bfd098326124a40c986b89fd2615465f4986f09bd2619820e2ca7a4c2004ee930e852ba4c2434ce930d0d23a4c2ffcf69317ff2da4c840cd693097f25a4c2f8ce69317ed29a4c5cf4c693083b21a4c3c2cfa930b5b2ea4c2534da930d4d26a4c3a34ea93)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x584585a99a1161826484586899c116102650458fa99811613a6404584c99fe161d665f8586349be1619224f859d8983852ef0b0e852bc2c5ffccf0b438523c2c3c64f70b0d992dc2c3a64d70b099925c2c32dce70b0b0f29c2c33dcc70b09a1108150e161a1a7d858bff97616d4f26d85a6fc93616161e7585b14295616131a658586ce91616b50a7985865b966163e726985bf7c9261610767185861d946161476618587859061619167e85874597a1616166e85840d93a161a36768585f595a16f50a668585cf91a16124a54f8bd42c5ffc60395a858bff9aa16a6f24a8585cf9ca16112a528590289fe42c50b50852142d1214f90b08c32e42c5ffcd90b0b9f2642c2254e90b173d2a42c2b74c90b0edd3118512161a1a78858bff96216129a688585ad922161e167085841d9bbe2a10b0c013042c3434810b08c33f82c5ffcbe0b0a9d3782c21749e0b179d3b82c33dcae0b0e3d3382c81448e0b0b9f3d82c22e4b60b7c053582ccee4960b0cb73982ccc44a60b399d3182cd704860b3a933e82c9084ba0b319d3682c25349a0b73793a82c348caa0b0b5b3282c5d6c8a0b08db3c82d7f84b20b0f0b3482c322c920b098b3882c2f54a20b09eb3082c38ac820b0c6b3f02c2eacbc0b0e633702c20249c0b21b93b02c344cac0b17933302c5f448c0b0b513d02d2814b40b0d213502c389412c94a0586009c816108252058594988161a9242058fcc87f62f80b2a0b2e02c3434d80b17ff2602c2534e80b49812a02c2d6cc80b0cdb2202c3c2cf00b0b8b2c02c20ecd00b0d8b2402d6564e00b0b5d2802c2f7cc00b09112002dbee4fff308012ffcce674dff335c127fcc2624eff309c92bfcc2a84cff308a123fcc2804f7f308132dfcc284cd7f30c1325fcc384ce7f30cd329fcc374cc7f30d1921fcc2614fbf309052efcc33a4dbf30ce11b40537e61a1a75f98bff957e6b6f265f9865b917e63e7279f9a77c967e6161669f986c5927e61e1671f985c5947e6107661f9866d907e64af27ef98bff97be61b3a6ef9980e85cf29df30d0d3b7cc5ffcadf30b9f337cc22548df34f793d7cc2634b5f30d9d357cc249495f3173d397cc20eca5f30c3b317cc28ec85f30f0b3e7cc322cb9f30e8b367cc206c99f30d1b3a7cc2faca9f344f9327cc2684beb144f986009e3e62ffe58f985ea9a3e616ca48f9bc2c9c3e653b650f98420983e61a8240f987729fde63eca5f798bea9bde6194a0c3ea7bcc3434eef347792bbcc5cf4cef37579041d51de613ba7b79a4c09d862b6f317ff35bcd8de496f35379100e5cde6cc920e84a9bcc5ffcfaf163798bff90de6baf27d79980e8cc42baf317ff36bcdf9e49af3657905cf5d5e61e16557985ad895e2caf30d0d22bcc2254f2f320512cbcc7ea4d2f33a9324bccc674e2f3094d28bcdd864c2f30b5b20bccbac42e797e798686979e6131a6e7986ce939e62ffe767985ee959e62fba6679ad3c919e6173e7a79844a9ab22b4f317ff2e3c5a9e62ffe4a79844c9c9e619325279854c989e6161e4279867b9f1e6196e5c7985cf9b1e618024c79844a9d1e6733a54799988991e640a2447987249e1e6484220dcac3cc3a14d0f30be3243cd1ee4e0f317ff283cc2e7cc0f317ff203cc2254ff7317ed2fdcd3ee4df7309a1065b53ee61d0a77b9868695ee61b3267b985dc975628f7317ff3ddcd36e4b77317ed05cf5aee610024bb984189cee62ffe53b9844898ee6192243b98bee9f6e6161e5db985089b6e610222110a6dcc3a14eb7317ff2adcd5ae4cb730a3922dcd3ae4f3730d992cdcc2e7cd37317ff24dcc2254e373331128dcc8144c373242120dcc24e4fd730b392f5cc333cdd732e11042753ae62ffe76b98b9c832daad730c01335cc3a148d730d0d3d5cc230cb57317ff355cc202495730b9f395cc2254a5734a39315cc331485730eb93e5cc36e4b9730bb9365cc333c9973084f3a5cc32dca9730a99325cd54e48973173d3c5cc20ecb1730c3b345cc28ec91730f0b385cc322ca1730e8b305cc2c2c8173081b3f9cc2d6cbe730abb379cc346c9e730edb3b9cc2facae734d39339cc26348e7309253d9cd7d64b6730bd5359cde16496730b65399cc2104a6731741319cc350486730e2d3e9cc3b94ba730d7d369cce6443ec94d3986869d4e6c4e2094caa9cc5ffcca73085d229cc3674f2730cf72c9cc3624d2736271249cc3434e27317ff289cd2604c273094d209cdd864fc730b5b2f1cc2c3cdc730f0b271cc3014ec730dc92b1cc20eccc7308a9231cd6564f47309532d1cc2d74d47326ed05ef528e61d0a72398686948e6118662398bff908e6c6b27c39865b970e615326c39a66c930e61d32743984cc950e6161e6439867b910e6c4e27839afac960e617aa6839b2ec920e61b3a70398bce940e6129a603985ad900e63eb67fd9878597f661d166fd98b9d93f66137677d985a195f662e8667d9869191f6617fa7bd9868196f6616066bd9861f92f66199e73d9856894f66180a63d986e490f6617b27dd9867e977661c666dd9842793766182675d986c49576612a608a8b2ecc34348bb35ad93cecc2534b3b3092534ecc7df493b30c0138ecc2c44a3b3174330ecc7cec83b30cbb3f6cc322cbdb3098b376cc3b6c9db30a4b3b6cc5facadb30e2d336cc2d948db378593d6cc5d042f415ad984619ab6616b64ad98fad9cb661e1652d9874598b662e7642d984dd9f36616865cd98ba19b3661cc62a88a66cd89c4e9b30d0d2a6cd2604c9b36f59226cc5cf4f1b3083b2c6cc28ecd1b30f0b246cc3a2ce1b30b5b286cc22ecc1b3094d206cd7d64feb30bd518f657d66a2b24ee8b7acc34349eb317ff3bacc2174aeb30d9d33acc5e748eb376193dacc33dcb6b3094d35accdbbc96b30b0f39acc2f54a6b36619277458d661d0a435986869f5661b325d5999889b56640a24d59bfc89d5667526555984a6995661a6a5fe0a2acc5fe413d1795986be8348ab2b3359104615a566b852495985c483aa2e2b308f1049854566180261598742905661a1a7e598bff979668932) (ReplayFast.packedGroup 6 0xc0125cac5ffce72b521529cac20ecc72b0c3b21cac3c2cfb2b0c8b2ecac2c2cdb2b081b26cac346ceb2b7ea52acac5f54cb2b0c3f22cac3894f32b0a652ccac2884d32b0ca524cac2694e32b084128cac7d94c32b7b7920cac35041dc97e95874297a563e866e958bff93a5613727695855c95a56109e6695866791a56bb4a7a95b41896a561b0a6a95870292a561b267295842994a5618266295864990a5610167c958ff99725645da0bc2b64ac3a14992b090d3a4ac3434a92b17ff324ac2e7c892b50153c4adad94b12b1729344accc44912b2421384ac26e4a12b0ab9304ac213c812b0ccf3f8ada0c4be2b0d93378ac2e4c9e2b17933b8ac7e4cae2b0853338ac304c8e2b0e133d8ac344cb62b0f13358ac324c962b0e33398ac26cca62b1fb3318ac39cc862b080b3e8ac30ccba2b0a73368ac382c9a2b08f33a8ac7fccaa2b2b51328ad88548a2b66153c8ac3a34b22b092d348ac2cb4922b1f2d388ac2534a22b1f83308ac2494822b097d3f0ac2d94bc2b0e95370ac20d49c2b33e73b0ac30fcac2b0ad105ec59856121a46158ba69e85697825a158fa69a8565bae4a1587019c856132a23b2a90ad1de42e7962158461908562ffe7c1585ad970563eb66c158785930561d167415841d95056137664159924910562e7a7815867b960562f3a681590dc920561a46701585ee82c3aa02b17ff300ac2f54802b6fe53ff2c32dcbfcb33113ed25bf965ea24fe587399df96182657e5854999f9687ca47e585ad9ef963eb65be587859af961d164be586559cf963e5653e5a31098f9617ba4ee4a1f2c3434fbcb17ff2ef2d9b94dbcb083b26f2c30ecebcb0f0b2af2c322ccbcb0b0b22f2c5cacf3cb081b2cf2c2aacd3cb0d1b24f2d3b94e3cb17d528f2c30fcc3cb0e2520f2c2994fdcb09a52f72dede4ddcb44f904a653b962ffe76e5858795b961cd27644b372c34348dcb17ff3d72cc924b5cb7ef93572c33dc95cb094d3972c840c76f952e5bbc298b96afe242e5855d9f39613765ce586dd9b3961e164ce587459d396131654e584959939613d644e5848d9e396151658e58fad9a3961c3648e58bff9c396c6ca50e5980e98396180240e586869fd962ffe5f6585cf9bd96d6ca4f6592109dd96c94a57659ae099d961452476584349ed961c525b65955082102d6cb17ff25b2c32dce6cb627129b2d4564d5516365868690d962ffe7d6585ea97596f50a6d6585cf935962faa7565861f955961c4a6565853291596134a796584a6965961b3a44f8b4b2c3a1492cb0dc538b2c3314ef095165874298596b4ca4165bbc29f996118a5e65abf89b99615764e6586dd9d9961e16566584c5999961956466584559e9961cd26544ad32c3a14d4cb17ff2532c3b14e4cb0b452932c2e7cc4cb08952132d7a94f8cb0c012e32c5ffcd8cb0b9f2632ccee4e8cb7ea52a32c33dcc8cb0e252232c2174f0cb32492c32c2994d0cb73892432c20ece0cb0a212832c5d0447c160658742901962ffe7fa586cc97e96f94a6fa5a95293e96e54a77a5876295e96137267a5855c91e96109e7ba5866796e96180a6ba5840492e96bb4a73a585cf94e96112a63a5998890e96bd4a7da592109fa92bb4b1f4336d2da0c49b4b0d933ad2c5e4cab4b085332d2c304c8b4b0d133cd2c324cb34b080b34d2c5ccc934b1ff338d2cad44a34b783130d2c3114834b08f905e15fa9617aa2e38af52c3434dd4b09eb2752c2faced4b0f0b2b52c3a2ccd4b0b5b2352c28ecf54b173d2d52c3674d54b179d2552d7f44129972a58bff98a92a54b17ff365258a96f50a42a5b25282e7af94b17ff2e52d4094d94b0b9f2652c2254e94b64a52a52c2024b14964a5bbc291296c24a78a59cf695fc2b14b08013452c20c4914b0c313852c3a14a14b17ff3052c3b14814b0b453f92c26e4be4b0ab93792dc8949e4b084f3b92c333cae4b0cf73392c30148e4b0aa13d92c2284b64b32493592c2804964b083b3992c30eca64b08133192c244c864b0f0b3e92c322cba4b0c133692c344c9a4b0ccb3a92c5cacaa4b0aab3292c2ccc8a4b0a533c92c302cb24b0e693492dff44924b2b513892c5ec4a24b69e10622584961d0a4125bbc29f89615c65e25abf89b89615764e25875d9d896137656258785998961916462587459e89612565a2584f59a8963fb64a258fad9ad12e44b08012912c3a14c44b17ff2112c26e4f84b0ab92e12c213cd84b0ccf2612c5de4e84b0c052a12c2a84c84b08a12212c2804f04b08132c12c244cd04b0c132412c344ce04b0b332ee2540962ffe6025980e900961d0a7fc58bff97f16b18a6fc5a1c293f16662277c585a295f16137267c5855c91f16109e7bc5866796f16180a6bc5840492f16cd8a73c5867b94f162ef263c5b6e290f161a267dc58b9997716181625d4b6e2c20049b8b09133ae2c5e4cab8b0a3332e2c34cc8b8b61c53ce2c7f44b38b0bd134e2c5e0c938b08d138e2c2564a38b0a49050058716100241c586289fb1614a25ec585009bb16c0624ec584149db162fa256c585c182f62cd8b0c012362c3434f58b17ff2d62c2174d58b32492562d29c4e58b083b2962c28ecc58b0da92162c2524f98b0e492e62c3c2cd98b0e8b2662c2104e98b0b5b2a62c2facc98b094d2262c2e7cf18b0ba53502563161d0a68c58bff923161d8a70c5857194316afe260c5855d903161d767f4584dd97d161e166f45864593d161d167745849595d1613d667458fed91d1615167b458fad96d16173e6b45921092d166b827345843494d1618026345868690d162f5a7d4584a697516187a6d458492935162e92754584b2955161d4a0840b2a2c5ffc8a8b5a453ca2cbd44b28b0e7334a2c35cc928b0b7338a2c304ca28b0d1330a2c324c828b0a933f22c294cbc8b08933722c8ce49c8b34193b22ccee4ac8b32193322c33dc8c8b17613d22c217417d15a4584d09a91617fe4a458bff9c9163ffe524599dc9891619ee4245842e9f116f2e25c4585f49b11613124c458bb09d11616ba54459a9c991161d524445919c9e11612a6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x498d865b9c636f50a518db138986369dd2418d8bff9fa36173e5e8d98209ba3616b64e8d8bad9da363eb6568d878599a361916468d87459ea3612365a8d8fed9aa3614364a8d85ff9ca362ffe528d8fff98a3616ba428d851e9f236e8125c8d85879b23667724c8d8be49d2361552548d84a99923616a6448d86099e2361a26588d84099a23618a6488d8fa99c23613a6508d84c9982361d66408d919c9fc3618d25f0db4ba9bc3676264f0d861e9dc361c2a6bb8ab86cc204ce1b0cdb2386c2024f61b0b8b2d86dfa54d61b0d8b2e9a52c362ffe730d864c94c361532630d8bc290c363f0a7d0d867b97436196e6d0d842e93436173e750d8742954362ffe650d844a91436103a790d908096436ef0a690daf52924364842710dbb5a944361572610d84dc90436199e7e0d8427978361c4a6e0db4189383612ca760d85b2958361b26660d8f9291836106a7a0d860996836187e6a0d84d9928363f66720d8568948361c06620d874a83352841b0e853e06c5ffcb81b0bd53606d7bd4981b0ac53a06c2d14a81b600d3206c2264881b0a993c06c2c3cb01b0cb73406c2e7c901b08953806c2074a01b5ea535ca580362ffe400db6ea9ffd618da5ff5a7fa9bfd6bbaa0cb6a7fac5ffcefeb17292bfac2e7ccfeb089523facc104f7eb0eed2dfac2d6cd7eb1f5b25fac3c2ce7eb0e8b29fac20acc7eb0cab21fac2dacfbeb091b2efac3b2cdbeb1f2b26fac286cebeb7ef52afac2c3ccbeb0e6922faccee4f3eb6a752cfac33dcd3eb0ccf24fac2174e3eb702128fac2fa4c3eb09e920fac3b8415917ef5851e9d022bdeb17ff377adde149deb0c6d3b7adf754adeb0cb7337ac2a648deb0c013d7ac230cb5eb17ff357ac202495eb17d5397ac2e7ca5eb0c3f317ac389485eb08953e7acc104b9eb0eed367ac2d6c99eb175b3a7ac7d6ca9eb08db327ac3c2c89eb0c8b3c7ac3a2cb1eb098b347ac20ac91eb0cab387ac27aca1eb091b307ac5eec81eb0c6b3fbac3b2cbeeb0a1b37bac2eac9eeb7e753bbac2624aeeb0ea933bacd4e48eeb09533dbac2d4cb6eb0c1335bac344c96eb081339bac7d4ca6eb09d331bac264c86eb79753ebac348cbaeb179d36bad10c49aeb7f353abac7d94aaeb081532bac2b248aeb174107325e5d62ffe5975b80a9a5d62ffe497599dc9c5d618d2517585ae985d61bba41759d8982f7afceb08c32f3ac5ffcdceb5c75273ac333ceceb6a752b3ac2c3ccceb7a75233adfcd472d97a758bff969d6af6a084eb53accee494eb0dc9393ac3014a4eb0aa9313ac254c84eb0c133e3ac2d749f215c7586189b1d61d0a4c7584619d1d62ffe5475acda991d6109e44758fcc9e1d6af6a587585879a1d667724875867b9c1d610ba5075a99a981d6e71240758bd89fed6148a5fb58bfc9bed61da24fb586919ded619061fd8abdac230ccf6b17ff23dac7fa4f76b17dd2ddac7d94d76b63b525dac33dce76b085d29dad10c472d963b59f3c90ed61b127db58bbc976d61a266db5909a936d611a675b58769956d6153a65b58534916d61dca79b58bb082da2b36b08c334dadfcd4936b0d2338dac2f74a36b0e8530dac5ffc836b0b0f3f5accee4bd6b0cf7375ac21749d6b0ef939c45dad61d0a56b5848699ad62ffe46b584dc9ead615725ab584279aad6199e4ab584be9cad6d06252b586c998ad6172642b58fc99f2d610a65cb5ab9a9b2d618264cb587099d2d61e2654b58649992d6136644b587399e2d6101658b586199a2d614e648b587059c2d611e650b58ff9982d63f0640b5b30a8ca82fe6b0e852f9ac5e74c6696f35841893cd67fe677358fa8949c2ae6b0d93339ac214c8e6b0c133d9ac324cb66b0e73359ac202c966b1ff3399acad4494815335842e945c2c66b0d75219ac27f4fa6b0df90bd1574d62ffe6d35900e934d62ffe753585cf954d6112a6535840e9a9528a6b0f213c9ac22e4b26b0801349ac3a14926b090d389ac3434a26b17ff309ad8f54826b69653f1adb754bc6b0c99371ac2a649c6b1f853b1ac33dcac6b0cb7331ac21748c6b0b9f3d1ac2254b46b6a55351ac3b14946b09b9391ac2ae4a46b5ea5311ac5cf4846b084f3e1ac333cb86b083b361ac30ec986b0aa13a1ac2284a86b7ea5321ac3c2c886b0c8b3c1ac2804b06b0b5b341ac3b6c906b0813381ac244ca06b0893301ac304c806b0d133feac324cbfab083337eac31cc9fab17733beac27ccafab0a0b33eac302c8fab0b733deacabdcb7ab17bd35eac39f497ab385739eac3a34a7ab092d04a658f562ffe43d5b7dc9f7562ffe5dd5840e82e7adbab696526ead1154ebab0f212aead2354cbab7a8522eac5ffcf3ab0b9f2cead2754d3ab6a5537dc527561d0a71d58bff947561d8a61d5af5290756df727ed5840097b561d0a6ed58fa193b562ffe76d58b9495b56137266d5855c91b56109e7ad5866796b56fd4a6ad5855092b56114272d5850094b56102662d5848990b5618267cd586899735610666cd58639933562ee674d584f995356141664d5860591356f06278d595a896356178668d5863e8abda91ab0801386ac3a14a1ab090d306ac7d0c81ab0bff3faac5ffcbeab0b9f37aac22549eab4c553baac32dcaeab6a5533aac3b148eab09b93daac2ae4b6ab5ea535aac213c96ab0ccf39aac2024a6ab7ea531aac2a8486ab08a13eaac2804baab081336aac284c9aab09133aaac304caaab0e1332aac344c8aab08333caac2cccb2ab0c7334aac5dcc92ab09f338aac282ca2ab093330aac302c82ab2b513f2acabdcbcab0e7d372ac31f49cab0d833b2ac35b4acab0bc3332ac7cb48cab0e053d2ac2764b4ab0a5906225a956ef0a4a55abf89c9561576525584dd989561e16425587459f15612565c5585459b1563eb65454a62acbd44e8ab3d511a0c5515618026455bbb28343288ab08093c2ac3a14b0ab17ff342ad4b9490ab0ec5382ac2d14a0ab301d302ac5ffc80ab5ea53fcadb254bf2b0b9f37cadde549f2b7e9535b25de562ffe579585ea99e56d72a479585879ee56c0ca5b95a8b2832dad72b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4981224ec3c2cf13b0e8b2c4ec2e2cd13b0c5b244ec5eece13b1f5b284ec372cc13b094d204ecc71cfe3b39131b1057c76b2b26f1d861d93c76843a771d864595c76182a4a1cb38ec26ec8e3b49813d8ec3a2cb63b1f5b14365ac76e23a0bbaa58ec30c4e63b0b1131d654c761186631d85ad90c763eb67d1daa10974761e166d1d8745934761c86751d862d954762f76651d8765914761376791d98e3964761a46691d853a92476722617a2b88ec2e2ca23b0dcb18e358476121a411d84669f876169a4c50af0ec7d0cdc3b0c43270ec290cec3b1ffd2fb65587610122210b30ecd93cb041461d84619e87619ca5a1d853a8e642d43b0a3d0672528761296721d868d948763f76641cb10ed15641d09421d841d9f0761c765c1d87859b07613164c1d86659d07612b6541d98e383032c83b0c01220ec3a14f03b0b112c0ec2794d03b0ce5240ec2b04e03b0a55280ec5e8cc03b17f9200ed86441bc17fed861897fb611866fed844c93fb6193277edbf7695fb6196a67ed857a91fb61bea7bed9f2096fb69dda6bed98a092fb6186273ed846194fb6bbda63ed853c90fb61af27ded8b989cbb2bbdb0c3136f6df7049bdb30813af6c2d6cabdb1f5b32f6c3c2c8bdb0e8b3cf6c246cb3db0ecb34f6c28f493db17dd38f6c3054a3db09e530f6c209c83db60410fdb5fbb67c825eedb0769bbb6edda4eed8bee83beaeddb0c312b76c230ccddb62ed2376c29e4f5db0d792d76c225cd5db17312576c32c4e5db1fc32976c8304bd2162edbee090bb662827cedb676973b62fba0826b676c3a1499db30813a76c2d6ca9db1f5b3276cd48489db0f0b3c76c3a2cb1db0c093476c316c91db09bb3876c3034a1db0a751aa0583b62fba0d0ea076c348cfedb17f90bd157db63f7a0bc2b7b6c3a149edb0d993bb6cc204aedb1f5b33b6c3a2c8edb09bb3db6c22e49b595b6d87429adb676a64b6d86cc9cdb61c6a5820a9b6d5084c6db796d21b6c2aecfadb0bbb2eb6c3c2cdadb0b8b26b6c316ceadb0dcb2ab6cc71c6a61656d849e915b6147a5e00bcb6c3a14b2db444d34b6d6eb492db5e0138b6c2714a2db174530b6c366482db32a93f36c2f9cbcdb0e8b3736c2a2c9cdb0beb3b36db1b4acdb179d3336c29d48cdb26ad3d36c3834b4db0c5b3536c3c2c94db081b3936df1b4a4db1f653136c339484db0e25059b5f1b61a1a5c6d876e8d7fad8db0d0d2636c230ce8db0d232a36cf644f0d9646d8fe8911b63f2238bcbc36c3004b0db0d0d3436c230c90db399b3836c2b74a0db0d633036c253480db0a0d3fd6c316cbf5b0b3737d6c3c2c9f5b09253bd6c206caf5b0b6533d6de1648f5b1f653dd6d065410815bad86869aeb6e75a4bad86268d902e75b304133c654eb62eea0ed4b1d6c39c41bc143ad86f09f6b611821754aed6c20ecdb5b20671f80536b6172a75ad8fda956b68a9a65adbb96916b6935a79adaf00966b6a84269ada61099e32935b0e8538d6c2f54a35b0e3530d6c7f54835b73113f56c2cdcbd5b0e9f3756cc2049d5b1f6d3b56c2024ad5b0b5b3356c5d6c8d5b1f5b3d56c236cb55b0f0b3556c322c955b0e8b3956c262ca55b0c5b3156c5eec855b0c6b3e56c7f6cb95b0d3b3656c3b2c995b0bab3a56cc71ca95b0c0d3256c2dd4895b72413c56cd35cb15b0ab93456c3a14915b08c33856c358ca15b0d233056c30f4815b0a833f96dfcd4be5b0b053796c30a49e5b1f990bec5dcb61a1a572d8b9499cb61532472dade69ecb617aa5b2d871a9acb63faa4b2db9889ccb61d3e532d840498cb6147a432d85569f4b6615a5d2d87669b4b6139a4d2da4969d4b6638e552d8665994b61396452d87859e4b61316592d848d9a4b61c366ecca496c3004e25b0c312896c230cc25b442d2096dd604fc5b0de52f16c7d94dc5b081b2716c306cec5b0a1b2b16c3c2ccc5b0c8b2316c3a2cf45b174b2d16c3a6cd45b0c5b2516c5eece45b085b2916c2a6cc45b0c0d2116c3654f85b0d632e16c27d4d85b0b552616c348ce85b0d312a16c2304c85b7f3506a8510b61186782d848d960b61a36682d858d920b61e16702d8645940b61d16602d864d900b614b67fcd86cd97f361b2a6fcd860693f3616aa77cd86b195f363f2267cd869191f363fa27bcd85918ddb2b79b5e0135e6d5084979b4c2139e6d1134a79b0a9f31e6d3734879b085d3ee6d3b34bb9b097736e6cb1e446714dcd86869d736939a55cd98e399736139645cd84c59e7361c3659cd8fb29a736155a7d80a4e6c3434e39b0e0d28e6c316cc39b0aad20e6c3c2cfd9b094d2f66c206cdd9b1f653ac053b36100276cd841895b36121a66cd868691b363e867acd846196b3617fe6acd854e92b3610ba72cd86ce94b362f3a62cd84bb90b36129a7ccd86919733642066ccd9f3c9333658f274cd8496953363f4664cd86899133611a678cd8769963362e6668cd8f9992336116670cd877994336181660cd853490336721e7f4d866e97d3656a26f4d85e193d3615f2774d862295d36426a674d847491d3617127b4d8bc496d3619c26b4d874692d361262734d873994d3616e6634d870890d3619e27d4d86099753619266d4d8bf29353612a6754d8449955361552654d8be0828028a9b0c013ca6c3434b29b1f4334a6c230c929b082538a6c2894a29b084d30a6c39bc829b0e353f26d7804bc9b54213726cd9049c9b0a993b26d1134ac9b0ce53326c2b948c9b0a9d3d26c2174b49b179d3526c5d84949b0e773926c348ca49b21033126cf9e4849b1fa33e26c344cb89b08d33626c3b4c989b0c0b3a26c29a4a89b0bc33226c2be411d1444d848d9e1361a36584d87859a1361916484d86659c13614b6504d98e388c02c09b08012026cf3b4ff1b0bc92fc6c39ccdf1b0a0127c6c304cef1b0e412bc6c2a4c6431678d984082cda8f1b1fc106f85ee362ffe5b8d8fdf9ae3614fe4b8d84c39ce3618ce538d86ab98e36165e438d84f79f6361bde5d8d849f9b636b0f24d8d84bf9d6368a6a558d845c99636841a458da5869e636dbaa598d86369a636ae1a) (ReplayFast.packedGroup 6 0x4d0384309d40e3ef6550386cc985f2ca070c012281c3434f20754212c81ccaa4d2070e8b2481c2a2ce2070d2b2881c2facc2076e032081c2224fc070c4d2f01cd9045dc16e0386869380e6082687cbb01c3004ac070c313301c3a148c070bff3d01c7ffcb4070b913501c5e4494070ab13901c3ac4a40709a73101c359c840717673e01c2b9cb8070dc73601c36649807081d11e15d00e1862540387429900e17fe44038fff9e00e178a580384a29a00e158a480384e29c00e18125003a3fe9800e1562400387589fff618f65ffd84d39bff61ace4ffd8bb39dff615ce57fd86e399ff6103a204ea3fec3434f7fb0bff2dfec7ffcd7fb41fd25fec5d7ce7fb0cdf29fec2b7cc7fb09df21fec2c1cfbfb0b972efec20bcdbfb0d6f26fec5cdcebfb322d2afecfeb4cbfb0ecb22feca084f3fb322f2cfecd43cd3fb0e8b24fecadf4e3fb0b6528fec21a4c3fb1f5b2388507f617fe7efdbd7e97bf61b9e6efd877793bf6103e76fd850f95bf6163e66fd869b91bf6103a2a0ebd7ec2ffcb5fb70fd357ed4bf495fb0c47397ec2afc96f952fd861898bf6b9fa42fd84309f3f61b62617cae7ec30c4d9fb08c3267eda3f4e9fb08b52a7ec32d4c9fb0957227ec22dcf1fb1ff52c7ec2074c94168fdbcbe923f612f66e7cb87ec30c4a1fb0d0d307ec230c81fb0bff3fbec25e4befb17fb37bec225c9efb0aaf3bbec26bcaefb1faf33bec38dc8efb081d3dbedef84b6fb5fe135bedcd4478554b7d86869cdf617fe537dbcbe98df615fe437d85239f5f61dae5d7d85bf9b5f6136e4d7d98e39d5f6a842557da150995f617da457d867682532f2fb617d2cbedb9f4d2fb0cd724bec5f5ce2fb0be728bec2074705d617d8423905f6168e7e7d8fbd979f6103a208eb73ecc71c9cfb0ecb3b3ec3a2cacfb1f5b333ece3448cfb6a7d3d3ec2edcb4fb081d21505a9f660823a0ea53ec3af4e779727d8618949f61d96627d872d909f61c1a7c7d8506971f61cea2e52b63ec348c98fb0ccb3a3ec7dd448c1547d86ca8cb42c8fb0e85223ec2ffcf0fb17e32c3ec7f8c1dfd687d85b2921f665fa7920b83ec23b4a0fb0ded04a6581f617d6407d84e28aaa2ff7b0c012fdec30c4df7b0e8527dec2ffcef7b09612bdec2d84cf7b0a4723dec7f8c75617bbd85ff96ef63ffe6bbd854a92ef61e2a0adeb9dec3a14a77b0d0d31dec230c877b0bff3edec7ffcbb7b0dbd36dec2bfc9b7b09df3adec7f8c65a155bd8486996f6bc3a2880a2dec3a14f37b673d2cdec3c64d37b0d9924dec3a64e37b099928dec38d4c37b2bfb20dec5e7c9d797ebda31e97af69e7a6ebd86899bcf29d7b0e973b5ec2f3cad7b0c5f335ec329c8d7b099f3d5ec381cb57b0977355ec303c957b0a6f395ecaccc166d52bd8be898af6de6a1fd0a15ec2004f97b08312e5ec204cd97b0c53265ed49c4140174bd8486952f61b2664bd8429912f66eda78bd8609962f6192668bd8671922f61ce670bd8405942f63fe660bdaf0e83a32817b1f392c905fcf6134209c6af9ec204418316f3dab1e820c29e7b463d3b9ec2414ae7b0a11111159cf61186473d86ee9ecf61dba5b3d8bee9acf6ba7a4b3db38e9ccf61a46533d8bce98cf614ea433daf8e9f4f6a63a286cae9ec3434da7b08c3269ed48f4ea7b0d232a9ec2aecca7b09bb229ec2eecf27b49812c9ec3c2cd27b0e8b249ec2e2ce27b0a3d289ec246cc27b0c5b209ec7d6cfc7b0dcb2f1ec2534dc7b31c7271ec2734ec7b1fb53cae558f614a6663d95769a8f28c7b08013d1ec244cb47b0b533a205a8f610624a3d85299c8f61da63c18a91ec3434c47b0b23211ec5e74f87b0a752e1edb274d87b5f1d261ec31b4e87b7d9d2a1ecc71cc87b6d5d221ed2674f07b0c0d2c1ec316cd07b0a5b241ec3c2ce07b0c8b281ec5cacc07b0b5b201ec2aacffbb0d1b2feec7eecdfbb0e6927eec2534efbb30812beec2734cfbb0dcd23eecd884f7bb7d212deec3794d7bb621d25eec2de4e7bb176129eec88f4c7bb2bfb21eec2004fbbb090d2eeed2774dbbb7add26eec2424ebbb0d092aeec2c24cbbb0de722eec5f9cf3bb0b692ceec32a4d3bb38a9056952776121a71dd8fa194776163a61dd844e9077615ee7edd855b97b7611fe6edd862793b7611d276dd86c495b763e7266dd856991b7671520ea8bd6ec3434b5bb0c6d356edf67495bb31c7396edb574a5bb499d316ec303485bb0c5b3e6ec296cb9bb0f0b366ec322c99bb172b3a6ec2d6ca9bb0aab326ec7eec89bb0e693c6ec2534b1bb3081346ec373491bb3621386edf484a1bb621d306ec2de481bb4f5d3faec29bcbebb0ca737aec381cd2b94f5d84869dd763e86575d845e99d76197a475d855e9ed7613fe5b5d86db9ad76149e4b5d84fb9cd763e72535d86c498d761cb2435d84219f57618665d5d8709837cadabb304126aec2194eabb0b5b2aaec3c2ccabb091b22aec316cf2bb0ce52caec30541819695d868692576933a715da14e94576181a615d862d9057614b67e5d87859797619166e5d8b959397616b6765d8555959761a36665d8fdd919761cd27a5d84a69697661026a5d86a692976139a725d86e6949766c42625dbe90909761bca7c5db10e9717616f26c5d8bb093176ef3a745d9b2095176b0ba645d84bb91176181e785d90818397ab0bb0bff342ec7ffc90bb1f77382ec2efca0bb1f8f302ec362480bb1f393fcecf9e4bf3b0d1337cec3b4c9f3b0af31f565de761062579d8fa199e7618f2479d851b9ee7610ee5b9d8b9c9ae7610de4b9d87479ce761b12539d9f3c98e7616d2439d868983b4afb3b0d0d2ecec332cdb3b0ecb26cec3c2ceb3b0e8b2acec246ccb3b1f5b22cec2534f33b09cd2ccecc284d33b0c150672526761862719d8742946761a1a619d857a90676182a7e9d8bd897a763ff26e9dad4e93a76129a769d85ad95a761e16669d872591a7612367a9d8bdd99072b53b0d0d354ec2734953b3621394ec3394a53b087b314ec262c1e35429d844c9f27615325c9dbff6830dad93b0d0d264ec2aece93b09bb2a4ec2eecc93b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff2a09c3c84c8277fc32209c21fcf0270c7f2c09c39fcd0270d872409c299ce0270b572809c5cbcc0270def2009c34fcffc745350faf57f8e1c3a6fe384c6824729fc709db3bf1c819cd34557e38642837c2cfc70c0123f1c3434f7c70b252df1c2b34d7c70ecd25f1c3794e7c7175529f1c2304963963e3874290f8e11867de385a29778e107a6de386919378e18ba75e3857e89ab2abc7083d06915978e180245e386869e78ebdc659e384a69a78e164a49e3852e9c78e129251e386f29878e175241e384349fb8e1a823aa0af71c3434ddc717a52771c5eb4edc70c012b71c3434cdc71fa92371d8144f5c70dad2d71c2104d5c7082106ea52b8e1d0a72e3846194b8e178a62e3877190b8e1bc67ce386919738e15766ce387859338e18b674e38fda82032a9c709993271c3a64520544e38bee8323af1c70f0b074d5638e1d0a68e384cc9238e1d3270e38be39438e42060826b071c2ab4129940e3848d9fd8e66a2444cafb1c3434dec730ad27b1c3b34b6c57763866595d8e2e56676398e391d8e1cd27b63af9191a8ab6c70e8535b1c230c96c71fb539b1c7f54a6c71ff531b1c316c86c70a5b3eb1c3c2cbac70c8b36b1c2aec9ac71fbb20765d58e1d0a556384e29958e2e8a456384cc9e58e1d325963b0319a58ea2c64963bf319c58eca461f7aa8b1c2f9cc2c71fe720b1c840c182d7e63a2de9798e4b026e639d4c9398e14b6766386459598e3f7666638fda9698a8cc7090f3d31c840c2eed5a6386869a98e127a4a63876e9c98eeb22399aa931c2434c4c708132131c244cf8c708932e31c304cd8c70d132631c324ce8c709532a31c27ccc8c70c0b2231c2dccf0c70aa92c31cad44d0c70c432431c290ce0c708ad2831da0841d1960638f9b9018e16ee7fa390818383abf47095337d1d8f0487454fa384099de8e122657a3844999e8e182647a386899ee8e19265ba384f99ae8e18164ba385b99ce8e56a27742a9d1c2f04c7470941050050e8e2ea67da398b69768e1e266da386019368e2fe60c42bad1d748c1c6d55a38be89968e3fa245a38fa89e68e19a242bcacd1c2f948b7969a386189268e13b671a3bf518376aa3470c3130d1c5cec834708bb3f51c3c2cbd470e8b3751c332c9d470e5b3b51c2834ad470e0d3351c2bd46e1146a387429ea8e13325aa3842e9aa8ec43a399aa551c35041bc172a38bee90a8aa54728a93151c33f4503142a38fda9f28e1c1a5ca3852d9b28e19164ca3868d9d28e147a4dccaa51c29d46c4164a39a5482d6a894717b13c51c9224d8f958a387069a28e18b648a3852d9c28e1e1650a386459828e103640a3868d90c82fe470ca529d657c8e19566f23855593c8e1e167723864595c8e19966723855d91c8e14b62300bd91c3004b6470d0d3591d5084964732a93991c2534a6470e8b3191c209486470c253e91c2fac1cc95d2387429b48e13324d23874c9d48e18ee5523908185fdaca472edf067d5148e1802792386869648e104a692385129248e140e7123b71185dbaa2470dc73091c2edc82470d373f11c38dcbc471f7b29b65b88e75324e23852d9d88e19165623868d9988e8386399aa311c3a14f4470bff2d11c7ffcd4470f212511dff0ce4470d1d2911c7e1cc44709672111c235cf8470caf2e11c7fbcd8471f3f2611c35fce847177f2a11c237cc8471fe32211c3254f0470e852c11c5e7cd04709a12411c2adce0470d992811c2074c0473a0f2011c38d44fed7fc3874297f0e13426fc3aba193f0e154e77c3b6e195f0e1b3e67c3870391f0e14be7bc3965896f0e57f66bc3b1e192f0e3fc673c38fcf94f0e2f9e43c2b1e1c2ffc10bd43c387429f70e1b325dc3864a8813adb870c6d26e1cafeceb870bff2ae1c217ccb870e8522e1c7ffcf3871fe32ce1c7db4d38709ed24e1c7fb4e38761c328e1c3254193d61c3873797b0a8387179d3f61c29d419c95ec39c689bb0e14be4ec384839db0e3ffe56c3864f99b0e132e46c386869eb0e129a5ac386cf9ab0e2f9e4ac3aa109cb0e17aa52c3870398b0e100242c3862f9f30e133e5cc38be79b30e1cbe4cc3aa109d30e154254c384509930e117244c385009e30e102658c384899a30e112648c386099c30e1a2650c386499830e13e640c386059fd0e16e65f438fea9bd0e56a24f43874f9dd0eab7a0c42aba1deef4ce870e3523a1c3a14f6870d0d2da1c230cd6870bff25a1c7ffce687740329a1d190cc6870ec521a1c3714fa871fe32ea1c378cda870ee326a1c2bfcea870a472aa1c5d9cca870ed722a1c26bcf2870a1f2ca1c2afcd2870b7f24a1c2b7ce28709b728a1c348cc2870abb20a1c26ecfc870f0b2f21c3a2cdc87092b2721c27acec870a8b2b21c7d6ccc87657d173e5190e1a1a7a4385ff9690e3ffe6a43bb019290ee0867243857f9490e148e6243876b9090e135e7c43850f9710e157e6c4385bf9310e15be744384db9510ea842644399549110e1d16784385459610e17d66843b2be9210ed0fa0d0cb821c3a14a0871fff3021d2a0c808749833fc1c2d7cbf070cdf37c1c3b7c9f0709df3bc1c341caf070b0733c1c2e5c8f07082f3dc1c35bcb707173735c1c36649707081d39c1cc8bca707350f31c1c89ec87072c313ec1ca324bb07397536c1c28e49b070b453ac1c3a2cab070dab32c1c7eac8b070eeb3cc1c7d6cb3070b3b34c1c22ec6769498387429c60eb10651838bfd9860e112e418386e79fa0e155e5e838fd79ba0e1c6e4e8386cc9da0e103a5683912899a0e1e16468385859ea0e16b65a83b7019aa0e6b520beaa541c30c4e5070e852941c3434c50708c32141c22d4f90708b72e41c3834d9070d992641c2074e9070e5b2a41c9cacc9070e8b2241c2eb4f1070beb06b25620e1a1a6883b6819220ebe067083840f9420e163e608384269020e541e7f03aa108d902be070d0d3781c230c9e0738d13b81d29f4ae070e853381c34348e0765033d81d5084b60732a93581c331496070e8b3981c2a2ca6070beb3181db80c8607097b3e81c3134ba07364110275b40e1d0a) (ReplayFast.packedGroup 6 0x7df39a98977ce18b66df3872d937ce1e1675f38745957ce16b66852b2f9c38d42f9d45f386869e7ce118659f3b0799a7ce137a49f386de9c7ce89e651f3a0f9987ce113244e2a0f9c297cfde76fa12f79c2074dde70bb72779c2024ede752632b79c38d4cde708012379c5f74f5e70c8f2d79d3f04d5e717d12579c7f44e5e774f32979c38fcc5e755a32179c3344f9e70c132e79c2804d9e70a932679c2904643174f3bc29953cefe4664f3874585e6a89e70c6d3c79c297cb1e70e353479d474c91e732493879c37dca1e70c9937d0583ceeae640f39c68916f2fee70bff2fb9c5ffcdee7087f27b9c31fceee70e7f2bb9c5cbccee70d3f23b9d4dccf6e76b732db9c3c64fca56b73869e92dcef71a73739f4896ecaa6e717ff31b9db75486e7089937c85f5ce17fe5d738bff9b5ce122a4d73868a831faeae70e852ab9c230ccae70bff22b9d0b4cf2e738d12cb9de1ccd2e7747324b9c7f8ce2e70ee328b9c378cc2e70a3f20b9c348cfce70abb2f39c26ecdce70f0b2739c3a2cece709eb2b39c3a6ccce70a8b2339c2a6cf4e71f5b2d39c3654d4e752b32539c2ffce4e70c6d2939d8f0cc4e769b32139c26dcf8e708092e39d91b4d8e774bd2639c300c4365747385ff951ce2ffe6473863f911ce1a7a4bb2bc39c3a14b0e70bff3439c5ffc90e763b33839c31fca0e74bb33039d6ecc80e71f5b3fd9c3a2cbf6709bb37d9dee349f670f193bd9c3664af67099933d9c3a648f675e533dd9cc2cc196d5bb38bff9aece60820b9ea5d9db754e767089929d9c2a64caa563b385ff90ecea8427db3b019976ce147e6db3a4d9936ce153275b384db956cea0a665b3842f916ced0a679b38745966ce1d963ff6b4d9d95f41a1949b3ba599c6cecd6651b398e3986ce199641b387659face1e165eb387459bace13d64eb3874d9dace151656b3854d9cacacd6732a92359c3a2cf5670a8b2d59c2facd5670a9b2559c366ce5670d952959d8f0cc5670c012159d210cf96738bd2e59c3894d9670b412659d551414c974b38686952ce17fe64b38636912ce9f4678b3b1e1962ce946668b39d4c922ce18b670b3852d942ce1e1660b38645902ce15767f338fdd97cce9e666f33b2be826da9e6708c33b99c2ffcae6759333399c3bdc8e674d333d99c223cb66755333599c348c96671fa33999d7e8ca6670ea93199c2aa48667604d3e99cf3b4ba6723393699cb8841ae54d33aa999d4ceabc608c2aa99c3a14ca670d0d2299c5fe4f26754a33071564ce100269338418924ce17fe71338bff944ce3ffe61339f3c904ce58f27e338689978ce46726e3384c9938ce1d667633870a958ce112266338648918ce11c27a338670968ce14026a338ff0824c294670bf13919cc71ca4670ccb3119c3b2c84670dcb3e19c3c2cb8670e8b3619c2e2c98670e9b3a19c316ca8670a9b3219c2eec88670d953c19c230cb0671fb53419ce2f490671ff53819c7e44a0670cf533e6580cea6da4033854c9ff4ea7a65fd3af009bf4e98424fd3abe99df4e1bba7dd2abe9c3434cfa717dd23e9cea64f7a70c5b2de9c3c2cd7a730b325e9ddd8ce7a70dcd14c854f4e1d0a63d384e290f4e2e8a6e62bee9c3a14bba70d0d36e9c230c9ba71f453ae9cc71caba70ccb32e9c372c8ba70f0b3ce9c2e2cb3a717bb34e9c2eec93a70d2338e9d528c532151d386189874e107641d3871d9fb4ef5a65ed387859bb4e13164ed3857a9db4e199656d384ad99b4e2f6246d398e38c6c2f5a7083b2d69c38ecd5a70f0b2569c262ce5a70ccb2969c256cc5a731c7050650b4eb2a67cd3878c9734e11326cd3864c9334e153274d39c689534e1d0a64d384619134e17fe78d38bff9634ecaa668d3863f9234e136e70d384479434e1dee60d38bba9034ea5c67f53868697d4ef0a66f53a07193d4ea8427753874595d4e3fba6753854591d4e1a567b538bcd96d4e129a6b53852e92d4ec6a67353876694d4e107a5b62b1a9c7ed486a71ff53ea9c316cbaa70f0b36a9c332c9aa70abb3aa9cc71caaa763e332f15954e2ffe4553a9299be42f2a757f13dc65654e17fe69538bff9254ecca671538bba9454e10fe6153863f9054edbaa7e5385cf9794e1d0a6e538bff9394e103a765398209594e8a260cb6b329ce3448ca717ff3d29d014cb4a717293529d094c94a752533929d7754dba9525387429894e3fc6536ca129c2ffcf8a717ff2e29c31fcd8a74ae32629d5084e8a750532a29de14cc8a70e8b2229da14cc785785387659614e638e727cb429c2a2c90a70beb3829c90849085505386869814ecafa63c2a029c3a14ff2708c32fc9c2ffcdf2717ff27c9d0c4cef270c7f2bc9dba4ccf2763c323c9c3294f7274b932dc9c3b8cd7270de3106752e4ea726739393a78caa2a72731c731c9cbd3c1995439384189f64e17fe5d938bff9b64e3ffe4d9387399d64e1ae6559386099964e1a26459385499e64e1b26599386599a64e14a64993870a9c64e4672519384489864e192241938fe89fa4e2fa25e9384389c562dd270d0d2749d6c4ced27098d2b49c2b34cd270ecd2349c2734f5274ae32d49d038cd5274fe32549c3874e5270ca52949d8c4cc5270c012149c30c4f9270e852e49cea64d92732a92649c316ce9270a5b2a49c3a2cc9270f0b2249c322cf1270a8b2c49c2facd1270d9b2449c332ce12717cb2849c252cc1270e652049c7ed4fe2767e32f89c3794de275b632789c3b84ee2709e12b89c2104ce2717b12389c2084f6271fc12bf156c4e1d0a6b13846192c4ea5c67313868694c4ea84260e2b189ca884638d431387429f44e1a1a5d138bff9b44efc264d13b8899d44e196e5513b1389944e129a45138fad9e44e1d16591384dd9a44eafe24913aa719ee32e2270e852889c3434c2271fe32089d508453217e1386869784e131a6e1386ce9384e1d0a7613a1099584e3fc66613a9b69184e2fba7a13b5099684eeac65e00b509c3bb494270c0f3909c840ca42709773109c3774bec542138bff9f04edbaa5c13877682e7ad8270bff2609c5ffce827)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66ebaf0091bae6492462abd75c3004b5d70e853575cc10495d74c213975c2714a5d732a93175c3a2c85d71fb53e75c3894b9d70a8b3675c2fac99d70e0d3a75c2d94a9d70a653275c316c89d70a213c75c3c2cb1d708413475c206c91d70d413875c7d94756150eb8600983ae81c640ebaa109fdae60825f6b85809bdae15024f6b8fda9ddae1c4a576ba3b599dae638e6d6aa3b5c2c44f6d70ccb2db5c2b2cd6d74d6b25b5c3c2ce6d70c8b29b5c7e2cc6d709eb21b5c2bacfad717a12eb5c7e9474c16d6bb2b69628a9ad708c33ab5c332caad709cb32b5c372c8ad70f0b3cb5c262cb2d70b8b34b5c316c92d70e1b38b5c2eeca2d71ff530b5c7d9482d71f753f35d070c1a455e6b84009b9ae1b264e6b84a99d9ae2fa2566b8fe8999ae1d52466ba9d182aa2f4d70d0d2d35c230cd4d70ebd2535c36f4e4d70a232935c388cc4d70b472135c2b9cf8d70a5f2e35c7ed4d8d70e352635ccb44e8d70e252a35cc71cc8d709552235de38c1995786b8686961ae18da686bb9d5921ae149a706b8726941ae168e606b8573901aedf567fab85db97eae15326fa0b7d5c3a149f570d993bd5c297caf576fa133d5c38d48f570c993dd5c37dcb757324935d5def8497570ac518685ceae1d0a53abb95598eae2e5243ab86cc9f6ae71a25dab87429b6aed5564daba8d59d6aee35655ab8bfd996ae1a4e45ab844b9e6ae1b9e59abbee89a6ae158a49ab871a9f7cae3575b6d11f7546ae186261ab8742906ae11867eab845a97aae196a6eab874393aae10ce76ab84ab95aae1dde66abb62891aae158a7aab860696aae1c6a5df2b555c5f3c95570d9f2c105caae1d0a52aba25598aae1b3e42ab8fcf9f2aeb4565cab854c9b2ae120e4cab85539d2ae2f9e54abac10992ae138a40bca255ce344f1570c312c55c230cd157732b2455c22d4e1570cb52855c2ad4c15708b72055cbd44fe570e732f95c35ccde570c132795c344cee570d932b95c294cce5723392395c7f44f6571f912d95c38d4d65738bd2595cd3443fe9732b874294cae9a56632b845390cae1b9e7d2b871a974ae76126d2b84e2978029a57492b3a95c5fecaa570d273295c225c8a570e373c95c2a64b2575d233495c38d4b6c1492b87429c4aebc56512bbd15984ae1c6a412baf009f8ae138a7fbcaf15c3a14dc570be72715c2a64ec570e352b15d7804cc5709992315c3a64a2c57a2bb515968ae76a65122b515c3a1494570d0d3915c2a64a4572f513115c39cc84570d733e15c304cb8570d133615c364c98570a533a15c8ce4a8571fd13215d4af488571f913c15c38d4b0575e013415c2714905709993815c3a64a05758e33015ccaa4805725813fe5d198cbf970e8b37e5c7ed49f970e253be5c2facaf970d9b33e5c29948f9758a33de5c5d54b79709a515f05af2e18024bcb86189cf2e1d0a53cb85ff98f2e2ffe43cb8fff9f72e17ca5dcba8659b72e13024dcb86c09d72e12c255cb86b09972e16c245cb84d89e72e1b6259cb85839a72e1b0e49cb84239c72e148e51cb85a39872efae641cb8ff19fb2ee9965ecb8fbd9bb2e15324ecbb8059db2e1d0a56cba93199b2e3f6a46cb84839eb2e1c6a5acbbfde9ab2e1c4a4acbac999cb2e3e8a52cb84e298b2e15ca42cb867d9f32e11365ccb842e9b32e17d24ccb85c583aaae9970e852a65c3664c9970ddd2265d632cf197081d04835632e118668cb90ff9232e1a4670cb876e92602a1970e853065c2ffc819717ff3fa5c7ffcbe97534b37a5c5d7c9e971f5f3ba5c337cae970adf33a5c277c8e9709a73da5c2e5cb697082f35a5c35bc96970b1539a5c7f8c5ed9534b860098d2e1862434b87429f52e17fe5d4b8bff9b52efae64d4bb5259d52e1702554b8bc09952e1722454b8bc89e52e1562594b87589a52e14ce494b86b39c52e2ece514b85739852e3fc6414b85539f92e1d0a5e4ba3c59b92e1b8e4e4b854c9d92eb1c6564b871a9992e717a464baf009e92e1d365a4b9b968c102d4970c012525c3a14e4970d0d2925c2ffcc49717ff2125dae2cf89708252e25c2894d8970dcf2625c3bbce8970def2a25c207cc8970a1f2225c2c7cf0971fe32c25c39bcd097678b2425c34dce0970a992825dc02cc09752632025d64ccff170e772fc5c2174df170e3527c5d038cef1745232bc5dac748c39678b874291e2e1b327b8b840e96e2e1c6a23eeb5c5c300497170e8539c5c2ffca71717ff31c5dd22c871708973ec5c255cbb170b5736c5c335c9b170ed73ac5c5f5cab170b0132c5c2a048b171fe33cc5d5a2cb317085734c5c265c93170b1138c5c30d4a3170ca530c5d494c831778533f45c5ca4bd170e8b3745c312c9d170beb3b45c5e8474c1568bad4599a2e2e52468ba9299ea2e1c6a0996ad45c2004d5170be72545c2a64e517700b2945d3e8cc51717dd2145c305cf9174fc12e45c2024d91717d12645d8bcc3fa1748b85ff9522efee6648ba3859122e15fe788b84d79622e157e688bb3859d5ca91170e35042f5c22e1802508b86069822e18b6408b852d9fc2e1e165f0b86459bc2e16164f0b868d9dc2e1082570b877083792ce170e3531e151c2e18627b0b874296c2e11866b0b8ff192c2ed416730b845a94c2e196a630b875a90c2e12467d0b845f9742e1b7e6d0b86cf9342ecc16750ba4859542e11ee650bb4859142e116e790b86cc9642e103a460ab485c840cc1d9490b87429c42e1332510b842e9842eb922410b98209f82e16b65e0b87859b82e12364e0b862d9d82e19ca560b843287fd2cc17089930765182ed8a27a0b876e9682e158a272ab505c30c4941708c33905d17cca4170a793105c35e484170aaf3e05c7ebcb81765f33605c5f3c9817780b3a05c3c64a8170a993205d7a448817081d071b5e02e97e6580ba8919a02eeb46480ba8059c02e87262f50a805d498cc01759332005c31dcffe7085d2ff9d6d84dfe71fb527f9c3894efe730412bf9c2d6ccfe70f0b23f9c246cf7e70c5b2df9c3394d7e70c150ffa52fce1d0a73f386cc94fce103a63f3bb0890fce158a) (ReplayFast.packedGroup 6 0x64fb864a913eea84278fbaed6963ee8ef668fb8bbd923ee101270fb854c943ee442260fb84c9903ee1a267f7b870397dee60826f7b992493dee11f6777b9adc95dee15f6677b874c948528ef7425b07035edee1d0a5b7b85ff9adee2ffe4b7b8fff9cdeee8f6537b843098dee18f6437b84bd9f5ee1bf65d7b84039b5ee1a0e4d7b86439d5ee130e557b8bc3995ee188e457b84a39e5ee8c46597b8ff19a5ee192a497b87039c5ee1c6a517baed6985ee84b6417baa109f9ee2ef65e7b98209b9ee15324e7b99249d9ee11f6567bab0e999ee121a467b85499e9ee13265a7b86099a9ee1a264a7b87399c9ee1016527b85a9989ee17e6427b9c5c9f1ee5ea25c7b95a89b1ee15524c7b84568310ae8f70e852a3dc2ffcc8f717ff223dc7ffcf0f76c132c3ddaf2cd0f746bb243dc21fce0f70c7f283dc39fcc0f70d87203dc299cff770b572fddc5cbcdf770def27ddc34fcef771f5f2bddd9aeccf77089523ddd66ecf77769652dddd1154d777795325ddc3264e7770a9929ddc2aecc77709bb21ddc33dcfb770cb72eddc3c2cdb770e8b26ddc2174eb77083b2addc2a2ccb77173d22ddc9084f3770ec5352a566ee2ffe69bb840e926eebca671bb854c832daa37717ff30ddda594837744553f5dde54cbd770a99375dc26ec9d770cb73b5dc3a2cad771f5b2e9d59aee2ffe0b9ea35dc3a14f57708c32d5dc2ffcd5771fff255ddc8ece5770bc5295dc7f8cc5770ee3215dc378cf9770aff2e5dc291cd9771767265dc3b5ce97709af2a5dc287cc9770abf225dc2dfcf1770adf2c5dc348cd1770abb245dc26ece1770dbb285dc2eecc1770f0b205dc3a2cfe77098b2f9dc2e2cde770e4b279dc27acee77091b2b9dc3a6cce770c5b239dc2f6cf6770a8b2d9dc2a6cd6771f5b259dc386ce6770dcb299dc7d94c67763c3219ddeef4fa77670b369d574eed3666852b69dc30049a770c313a9dc3434aa770bff329dc7ed48a770e253c9dc2034b2770ce5349dc2b949277463b389dc2974a27709e1309dc3b848277094d3f1dc5ec4bc770841371dc2e949c7708f53b1dc2994ac770a3f331dc365494e5463b86009e8ee12ba5a3bb3f19a8ee90864a3bbc2c92182e4770bff291dc7ffcc4776c5b211dc2bfcf8770a472e1dc5d9cd8770ed7261dc26bce8770a1f2a1dc2afcc8770b7f221dc2b7cf07717df2c1dd296cd07709b7241dc2a64e07752db281dd8f0cc0777bbd201dc38d4ffb75bdb2fedd038cdfb70ef727edcb1e4efb723392bedd856ccfb71f6523edc7ed4f7b7220d040d56f6ef77a6bdbaa1092f6e655273db874594f6e151663db85f590f6e18027ddb86189776e1d0a6ddb86869376e118675db8fda9576e1c4a65db87069176eb14679db862d9676e14ba69db872e9276e1e1671db84a69476e199661db8be59076e10367edb855d97b6e3eca6edb869193b6e756276db84f095b6e1dc266db8bd891b6e10827adb877a96b6e190a6adb85d292b6e1cca72db841091e32a5b70bff316dc2fc485b731c73e6dc332cb9b70ecb366dc272c99b70dcb3a6dc3c2ca9b70e8b326dc262c89b70b8b3c6dc217cb1b709eb346dc246c91b70e9b386dc316ca1b70a8b306dc2a6c81b71f5b3fadc386cbeb70bbb37addeef49eb71f653badc38d4aeb7615b33adc3bdc8eb70c013dadc3434b6b708c335adc2ffc96b71fb539adc3894a6b70ce531adc2b9486b71ff53eadc2974bab70e5d36adc3b849ab7094d3aadc348caab7084132adc24b48ab71f753cadc2e94b2b70a3f34adc365492b70a6538add91b4a2b70c6d3a5e5856e7cf2415b90819f96e1a265e5b84c99b96e11a64e5b85349d96e3f6a565b87129996e19ca465b85729e96e153a5a5b8bb09a96efdd66f3ca52dc2ffce4b7488b292dc2ffcc4b7085f212ddeef4f8b754212e2dda6cc8b656c5b8fff9316ee0b6745b8baf9516e19be645b84ef9116e160e785b84d39616e172e685b84179216e1ade30ecb82dc3a14a0b70c95302dde1ac80b7499b3fcdc5ca4bf370d9937cdce3449f370e853bcdc3434af37739b33cdc29348f370e4d3dcdc2d1cb7370ae735cdc297c9737081d2bd55ce6e8336539bbecd98e6e1b3e439b840e946aafb370e852ecdd966cdb37081d26cdd566ceb3717fb22d55566eb6da5e00b2cdc241c8b3717cf3ccdc265cb3370e6f34cddbdb4cc39499bbd359c66e71a2519ba0cd9866e1012469aa0cdc3004fd370c312f4dc2e04dd371781274dc2e44ed3717912b4dc2ac4cd370eb120a551a6ea5367a9b869b96a6e3ef66a9b871b92a6e116e729b9da99494aa5370c01314dc30c485370e853e4dc2a64b9375263364dd79ac99370c133a4dc7d4ca937461b324dd146c89370e353c4dd9c6cb1370981344dc360491370961384dc2d84a13709b1304dc36c481373ab13f8dc7ed4be370e25378dc27149e370ae53b8dd7804ae375a4b048d59c6e1862471bb50d9ec6e17625b1b844b9ac6e1b9e4b1bae919cc6eb6c2531b8fda98c6e1c4a431b98209f46e16b65d1b8fad9b46e1e164d1b87459d46e1236551b850d9946e3eca6a1ca28dc241cf23717cf2c8dc265cd2370d9f248dde86ce2370e9f288dc7ed4c2374dad208dc7f54fc370abb2f0dc2eecdc370f0b270dc2e2cec370c5b2b0dc372ccc3731c707065186ed8e655a2bd0dc3a14b43709992b105a86e18024a1b86189c86e1186521b85889886e1c6a421bb5f59f06e116a5c1b865a9b06e1d6a4c1b84ab9d06e1dde541b8f989906e3fea441b87129e06e18b6581b852d9a06e1cb6481b84ad9c06e1e16501b86459806e1d16401b84c59ffae16165feb85ad9bfae12964feb868d9dfae17d657eb871d99faedc0647eb98209efae15ca5beb992492a8ad7d70c0125f5c3434e7d75dad29f5d038cc7d7542121f5d7bacfbd708252ef5c2894dbd7176f26f5c7ed4ebd72ce12af5c3394cbd7176122f5c2a74f3d7085d2cf5c39dcd3d7210324f5cf9e4e3d70a6928f5c344cc3d76f3d20f5c264cfdd70e11078857bae1d0a6eeb868693baef5d676eb862695baea1d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b2db3c2f6cd6cf0a8b25b3c7d6ce6cf0e1b29b3c372cc6cf17d521b3c28fcfacf62272eb3c7ed4dacf0c3126b3c2034eacf17752ab3c23d4cacf1f6522b3c5ec4f2cf0bff2cb3c217cd2cf0e2524b3c2b94e2cf0ce528b3c27848c75616786009059e1d0a7e6784619799e17fe6e6785889399ea44e7667aa109599e81c66667b7d39199e14127a6798e39699e19966a6784e59299e1b9672678bea9499e1e16626784c59099e17167c67842f9719e147e6c6787259319e1d367467862d9519e1c36646785dd9119e3f6a786787129619e3fea68678bba9219e3eea70678fb29419e1a46606785729019e19ca7fa7865197e9e1cba43acb7d3c30049f4f0c313bd3c3a14af4f0d0d33d3c2ffc8f4f32a93dd3c3a2cb74f0a8b35d3c2fac974f0d9b39d3c5e6ca74f0ddb31d3c24ec874f59273ed3d249cbb4f792736d3c5f549b4f0a3f3ad3c7ed4ab4f0e2532d3c38348b4f0c5b3cd3c296cb34f0f0b34d3c322c934f0ccb38d3c5f2ca34f081b30d3c2aec834f094b3f53c2f2cbd4f6ca73753c5ec49d4f08f53b53df29cad4f52a73353d0f6c8d4f0ca53d53dcc4cb54f0e653553c2b34954f5b633953d1c4ce11552a7868698a9ecfc642a7855683072f94f0d0d2e53c3b34e6256ca786869329e118674a7b3939529e183a64a784d69129e1d5a78a787329629eee4e68a78bba9229e3eea70a7a1ed9429e3eca60a7ac519029e1a467f27857297c9e19466f27857093c9e963a1754bb93c3004ae4f5b272d7159c9e1a1a472785669ec9e5d8267e2ad93c3a14d64f0d0d2593c230ce64f09512993c2b84c64f2ca12193c5d54fa4f17712e93c2b34da4f0ca32693c27e41bf97527853a9549e1cea652786189149e894608c2bc93d7f8c1a19592785ff9a49eba76085ea493c3004e24f0bff2893c7ed4c24f0e0d2093c316cfc4f0f0b2f13c206cdc4f17d52713c217cec4f0a3f2b13d210ccc4f0e252313c2994f44f0ca52d13c3694d44f1f652513c2104e44f0d411d585489e17fe6227878a8217a844f17ff3e13c7ffcb84f65c73613c21fc984f0e7f3a13c361ca84f0a673213c2d5c884f172f3c13c37bcb04f0d3f3413c7d7c904f301d3813c5ffca04f77c73013d5fc4804f09bb3fe3c3a2cbf8f1f5b37e3c2e7c9f8f304128dd5df1e2ffe57c7a3e399f1ea3760b9ea3e3c3a14f78f17ff2de3c2e7cd78f304125e3c2074e78f1f5b29e3c32dcc78f0e8b21e3c2a64fb8f09bb2ee3dee34db8f099926e3c3a64eb8f0cf72ae3ccee4161d65c787429171e3fc679c79c689671e180269c786189271e118671c78fff9471ed18e61c7845a9071e196a7ec7855a97b1e1d6a6ec7874393b1e12ae76c7877795b1e1b7e66c78baf91b1e192a7ac78ffa96b1e18b66ac7852d92b1e12b672c7878594b1e191662c784c590b1e16b67cc784a59731e1a366cc784cd9331e1c7674c786cf9531e608264c799249131e1c4a78c79c5e9631ea7c60ae4b463c3004918f0c313863c3a14a18f1fff3063da51c818f0b813fa3c5e04be8f0b9137a3c5e449e8f0ab13ba3c269cae8f0ae733a3c34048e8f0c813da3c3254b68f534735a3c3664968f23ef39a3c2074154d5347858898d1e154e434787129f51e717a5d47874d9b51e13364d4787859d51e1916554785ad9951e1096454786f59e51e608259478bd082d92d28f0c0124a3c7ffce28f0b1128a3d611cc28f1f8120a3c2decfc8f08972f23c2e5cdc8f17d72723c2c04ec8f0a812b23c3254cc8f52532323d038cf48f17292d23c5f54d48f09972523c215ce48f0e252923de14cc48f1fb52123c3a2cf88f0c4b2e23c2facd88f17a12623c2d94e88f0e652a23c3294c88f4d6b2223cc71cf08f0a3d2c515611e1802684786189211e1d0a70478fff9411ecf0e604786c09011e12c27f8785b097e1e13626f87858393e1e168e7787864a95e1e81360906b3c3c30c48f0f0e853dc3c230cb70f1fff35c3d321c970f0a7939c3c35e4a70f0dcf31c3c20bc870f1faf3ec3c3254bb0f698736c3c36649b0f17cf3ac3c3a14ab0f081d32c3d77cc8b0f5e913cc3d6844b30f0ac51a985a61e1c6e4987854c9c61e2faa51878be79861e1c5e41878fda9fa1e1c4a5e87b9439ba1e60824e8785ad9da1e3eb65687878599a1e1d164687848d9ea1e18b65a87850d9aa1e3fea4a878bba9946ae50f0e852943d6d84c50f09c52143c3314f90f0e992e43c9124d90f33b90bfb5321e1802748786869521e3ffe6487ae839121e184a788786b79621e163e688787809221e1d02708785c69421e109a6087864a9021ea8427f07873797c1ec60e6f07ad8393c1e1622770798e395c1e19966707878591c1e3f167b0784f59da2ab60f0b113583ccaa4960f7b233983c3a2ca60f0c4b0bd058c1e1d0a430786cc9f41e648223eeae83c7ffcda0f75072683c277c65d9750787429541e192a6507b0839141e2e52790786cc9641ea4a66907852f9241e1d0a7107840e9441e8f566fa0b083c3434820f08c33f03d448cbc0f0a993703d481c9c0f0ebd3b03c36f4ac0f17d53303c297c8c0f0e3f3d03c3894b40f78533503c7ed4940f09553903c3a2c1b355207aa109881efbf64207a9fd9f01e18da5c07b9fd9b01e2faa4c07874f9d01e3f6a5407a0039901e638e440786659e01e1b96580787859a01e17164807862d9c01e177650078ffa9801e2eea4daca003dca8cfff70e0d2ffdc303cdff70c5b27fdc296ceff721032bfdc3c2ccff70c8b23fdc25dcf7f70abb2dfdc7eecd7f74dad25fdd54cc733573fba89083a12a7f70e8531fdd780487f709c52c905f7ee1d0a5dfb86869b7ee98424dfb98209d7ee138a55fb84cc997ee1d3245fb99549e7ee1d1659fb85f59a7ee2faa49fbb0fd9c7ee677251fbbf7d8243ac3f70d0d20fdc5ddcfdf70e252f7dc7ed4ddf70a65277dc3294edf709a52b7dcef04b14566fb874291bee17fe7afb8bff96bee3ffe6afb843092bee18f672fb84bd94bee1bf662fb840390bee1a0e7cfb8643973ee130e6cfb8bc3933ee188e74fb84a3953ee3fc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98330bbd3edc82ef17353f3bc370cbcef0887373bc2a1c9cef0ba73b3bc7e9cacef0c57333bc395c8cef0d2f3d3bc23bcb4ef0aef353bc24fc94ef0b3f393bc5cfca4ef0cbf313bc3afc84ef0b5f3e3bd188cb8ef1fe3363bc325498ef5fb73a3bc2714a8ef1745323bc802c88ef54213c3bd038cb0ef32a9343bc3a2c90ef0a8b383bc2faca0ef0b3d303bdb98c80ef099f3fdbdcb5cdc055fb790059bede9842099ea7dbc2004ef6f0e852bdbc2434cf6f0bff23dbc5ffcf76f1fff2ddbd1cdcd76f0e0925dbc2424e76f0d0929dbc39ecc76f0d7b21dbc231cfb6f0ac72edbc345cdb6f0b1726dbc325ceb6f0d972adbc295ccb6f0d5722dbc5d5cf36f1f572cdbc2b5cd36f09d724dbc375ce36f1fe328dbc3254c36f673720dbd5084fd6f5dad2f5bd8adcdd6f0f21275bd1adced6f57372b5bce83ccd6f27f7074b51ade1d0a7ab784e296ade65526ab7874592ade151672b785f594adedc060e96b15bc3a14856f57373e5bdd79cb96f3249365bc205c996f17e73a5bc88f4a96f40b7325bc3664896f0de73c5bc7ce4b16f08a9345bc254c916f0b53385bc304ca16f0d13305bc314c5b7140b79d079fcdebd4a5f378b9e9bcde683a4f379f959dcde6cfe0e96ab9bcc1041d2d6737871a83a5a8e6f0e853d9bc2ffcb66f17ff359bc7ffc966f6fd7399bc3474a66f1f87319bc259c866f08d73e9bc32bcba6f1fef369bc7cfc9a6f0d7f3a9bc5dfcaa6f1fbf329bc237c8a6f1fe33c9bc3254b26f0e85349bc9c4c926f5421389bd038ca26f5dad309bd7f5c826f48373f1bc2714bc6f1745371bccaa49c6f0e8b3b1bc2a2cac6f0beb331bc5e7c8c6f6e033d1bdcb5cb46f3a99351bc316c946f0a5b391bc3c2ca46f0c8b311bc206c846f1fbb3e1bc3434b86f093d361bc3b74986f399b3a1bc2534a86f0a75321bc5e8c886f09253c1bca76cb06f316f341bc205454c148379d079c0debd4a50378b9e980de683a40379f959ff5e6cfe179eafebcc1042f3d6fd7874293f5e121a77d78fa195f5e17fe67d78bff91f5e3ffe7bd7b46b96f5e151a6bd78f9e92f5e1d8673d7872394f5e1a8e63d78fb390f5e19ce7dd785eb9775e2f5e6dd7868f9375e137e75d78fbf9575e19fe65d7853f9175e1dbe79d7a3119675e3fc669d7864a9275e1d0a71d7bc6b9475e138a61d78ba29075e536e7ed7aa1097b5e81c66ed7995493b5e1d1676d7854595b5e17d666d7862f91b5e60827ad7a42196b5e95ae6ad7b73187f7a95af0be5396bc3004a5af1fb5316bc389485af0e0d3e6bc2994b9af0c5b366bc288499af0f0b3a6bc2104a9af081b326bc350489af1f6505725e35e536e58d7a6108317ad1af0831246bc3a14e1af1f43286bc2ffcc1af17ff206bc7ffcfeaf7e972fabc5ee4deaf1fb927abc21e4eeaf0c792babc27ecceaf0bfb23abc289cf6af09272dabc3c5cd6af0acf25abc3b3ce6af1fcf29abc24bcc6af0b2f21abc22bcfaaf0eaf2eabc2ebcdaaf0a3126abc38c4eaaf0cc32aabc2b0ccaaf1fe322abc3254f2af49972cabd965cd2af405724abd455ce2af0f1928c85455edcae6157af009055e17aa7e57b02b9795eef2e0c2eb72bc3a149caf0d993b2bc3a64acaf0999332bd9e5c8caf0a373d2bc2fdcb4af0877352bcf9e494af0d13392bc3b4ca4af0bd3312bc2bcc84af0ef33e2bcbe04b8af08e1362bd915c98af69593a2bc254ca8af0c132ccb5915e17fe44578fff9e15e14da585787369a15e11ba4857874e9c15e143250578f9485da2c0af0bd52cd15015e1d0a7f97851c97e5e3e726f97aac893e5e1b320a36bbcbd9e5caf2f0e35330e59e5e1002479787429ee5e1b325b97874c9ae5e13324b97851b9ce5e17ee5397843b98e5e122243979f3c9f65e1a265d9787699b65e17a64d9785799d65e183255979c398be02cb2f0bcf22cbcc104f32f0e352a105665e5802699785e497cf2932f0f2138cbd865ca32f43c318335865e179e4197840e8c19afd2f0e852f4bc2ffcdd2f17ff274bc7ffced2f5a172b4bc7f14cd2f1ffb234bc301cf52f0b272d4bc7c9cd52f0a97254bc273ce52f096f294bc33bcc52f09ef214bc5fbcf92f0c1f2e4bc247cd92f1fe3264bc3254e92f304f2a4bd5084c92f40e3224bd76b4f12f66172c4bd385cd12f0937244bc2a64e12f1f39284bc2024c12f0e85204bc3434fe2f0a6f2f8bcc104de2f4c21278bcc924ee2f75e72b8bc2714ce2f0a77238bc7fdcf62f32a92d8bc86e4d62f0e8b258bc344ce62f0beb298bc2a6cc62f0d9b218bc5e4cfa2f4d172e8bc5f54da2f45170fb75345e1a1a75178fe89545e3f226517b70b9145e822e7917862d9645e1e166917840d9245e1c4a711785329445e194a611784d297602822f0a0d3f0bc3834bc2f08f53a935b85e1b2a38bca70bc3a14ec2f0d992b0bcc20447dd661784d09185e14de7a17a12d824dab42f0801350bc20c4942f0e85390bc2ffca42f17ff310bc7ffc842f79e73e0bc2a44b82f0e91360bc2644982f0a7b3a0bc331ca82f0e27320bc5c9c882f0ea73c0bc5e9cb02f0c67340bc399c902f0b67380bc239ca02f1fe3300bc3254802f5fe73ff3d979cfe795fe7aaf39bf9e15324fe78f9c9df9ecfce57e7871a8329acfcf542123f3d76b4f7cf0ca72df3cc104d7cf324925f3c2f1ce7cf75e729f3c7f1cc7cf080921f3c2f44fbcf0d932ef3cd5b4dbcf0c1326f3c39cc5ea175e7b3bd83a12abcf09c732f3c329c8bcf0e35212d5e79eddce59e7b8f39a79e17aa49e7845c9edeae3cf08b92f735479e186261e784619079e116a7ee7865a87fd2bdcf66e73dbd5bb9e2ffe4ee787909db9eff8656e784c39b04acdcf0e852373c230cf5cf0bff2d73c5ffcd5cf1fff2573d9bece5cf42272973c2bfcc5cf0a472173c5d9cf9cf0ed72e73c26bcd9cf0a1f2673c2afce9cf0b7f2a73c31fcc9cf0adf2273d859cf1cf0bc52c73c378cd1cf0ee32473c348ce1cf0abb2873c26ecc1cf0dbb2073c2eecfecf0f0b2fb3c3a2cdecf098b27b3c2e2ceecf0e4b2bb3c27accecf091b23b3c3a6cf6cf) (ReplayFast.packedGroup 6 0x586f2137c7cf4f8df09472e37c239cd8df091f2637c5dfce8df09df2a37c37fcc8df0c952237dbe84f0df17ed052f561be3ffe686fabd7921be2ebe706f846f941be1dbe606f8683901be160e7faf875397ebe134e6faf8fe793ebe105e77af84b79216aaf5f080133d7c20c48f5f0d0d3dd7de5dcb75f0c9535d7d23dc975f64af39d7c2a44a75f099131d7c3644875f0a7b3ed7c389cbb5f172736d7c5e9c9b5f0ee73ad7c271cab5f542132d7d76b48b5f286d3cd7cc924b35f75e734d7c2f1c935f1fc738d7d72bca35f32a930d7c3a2c835f08bb3f57db2bcbd5f0b433757c5d0c9d5f0bfd3b57ca2a4ad5f28193357c23f48d5f21ed3d57c2534b55f0c273557c24b4955f0c053957c38e4a55f0dc93157c3764855f0e333e57c304c93515cafb19083a12d95f0e852657c3314e95f3f2b2a57cd07460fd64af8742912be1a1a78af8461962bef2ee68afad17922be3f8a70af8ffd942be180e60af8f93902be159e7f2f84e797cbe19de6f2f85f793cbe1c3e772f878f95cbe126e672faa1091cbebb5a7b2faafb96cbe50da6b2f85b792cbebc02732f992494cbeebce632f84e290cbe198a7d2f853b974be3fee6d2f9954934be1222752f8745954be1176652f85a1914be2e86792f85fe964be5152692f940c924be18b2712f847e944be43da612f84a6904be1a9e7e2f8481978be180a6e2f871c938be1b92762f8691958be6872662f9244918be1a267a2f8fb896602b45f522f3517c2adc945f08b73917c5deca245522fbcbb988bebb9e422f8bdf9f0be2e8e5c2f844f9b0be3e8e4c2f84f39d0be18de542f847f990be81c6442faa109e0bed05e582f98208397ad05f0e852417de5dce05f5e012817c2714c05f32a92017c3a2cff9f0a8b2fe7c2facdf9f0e5f27e7c3004ef9f0d0d2be7d210ccf9f63cf23e7c2534f79f0d9d2de7c2494d79f785925e7c2104e79f0d4129e7c7ed41bc963cf871290f3eb21e7dcf855282992bb9f0e8536e7d473c9b9f08073ae7c281cab9f08a732e7c373c8b9f0eef3ce7c7fbcb39f0e6f34e7c5fb4939f317f38e7d81f4bc0151cf84009873e106241cf84869fb3e17fe5ecfbcbb9bb3ede9e4ecf84309db3e14c256cf873099b3e18f646cf86fd9eb3e190e5acf85c39ab3e1c8e4acf84049cb3e442252cf870398b3ebb5a42cf85499f33e13265ccf8b9c9b33e2fda4ccf99249d33e182654cf86899933eebce44cf847d9e33e13a658cf87399a33e16a648cf8fb99c33e15f650cf9bbc9833ec23a40cf84b69fd3e1a5a5f4f8be483862de9f090d27a7c7d0cee9f0bff2ba7c5ffcce9f1fff23a7de5dcf69f5a4f2da7c2c74d69f0f1d25a7c2274e69f09c329a7c7e1cc69f096721a7c32bcfa9f1f3f2ea7c2c34da9f088d26a7c2024ea9f179f2aa7d76b4ca9f173922a7c5fb4f29f32492ca7dd79cd29f0af724a7c3c3ce29f7ebd28a7c25b4c29f177320a7c7dccfc9f0c132f27c344cdc9f08132727c314cec9f09d32b27c264ccc9f0eb32327cd8e4f49f3b1314d45693e18626a4f84619293ecc1e724f85d89493e14f2624f8bfd9093e1a4e7c4f8b989713e2f9e6c4f8bf69313e9d1e744f876e9513e8f1e644f86869113e3f6a784f87129613ec09e684f87859213e16b6704f84a69413e1b3a69d8b027c392c809f09eb3fc7c246cbf1f0c5b37c7c20ec9f1f0a653bc7c7fd4af1f324933c7c7f94d11d478f87429ee3e1a1a5b8f86629ae3e158a4b8fb5479ce3e1802538f86ce98e3e124a438f8b9e9f63e10765d8f861d9b63e14764d8f871d9d63e1e16558f86459963e1d16458f84c59e63e1616598f85ad9a63e1a36498f85f59c63e12b6518fa4219863ef0b2418f94ed9fa3e141a5e8f84209ba3e3fca4194a747c3a14ed1f668f2b47c2b14b21d668f874291a3e861e7a8fa54796a3e138a590eb547d928c12994a8f86869ca3efe1e528f992498a3e5f52428f8b9e9f23e1d165c8f86ce9b23e1a964c8f850d9d23e1636548f84a69923e3eca448f85ad9e23e1e16588f84f59a23e1802488f85889c23e3f6a508f87129823e15ca408fa55182d92fe1f0c012f87c3434de1f083b2787c28ecee1f0f0b2b87c3a2cce1f0b0b2387c206cf61f0b5b2d87c2facd61f1f652587c2534e61f48432987ce5e4c61f0925251d50c3e1d0a7d0f86869743eb21e6d0f84e29343ef21e750f851d9543e1d16650f85f59143e117651d0bc87cc9249fa1590f8fda9a43e1c4a490f87069c43e18b6510f852d9843e1cb6410f87859f83e19165e0f87459b83e16164e0f868d9d83e17d6560fb96b82d92cc1f0c312307c3434f41f08c32d07d3fdcd41f08b52507c3ad4e41f0e872907c7cc4c41f51e72107c367cf81f0c5b2e07c296cd81f0e5b2607c256ce81f17ed2a07c3c2cc81f0c8b2207c3a2cf01f098b2c07c2d6cd01f094b2407c346ce01f0beb2807c38ecc01f32492007dd3dcffef094d2ffbc3434dfef0bad15a753fde180277f7861895fde1d0a67f7a1fb91fde17227bf78bc896fde154e6bf78bf692fdebc0273f784e294fde3f6a63f796688e2f287ef0e853efbd8ddcbbef090736fbc5fb482554df787859d7de2fb60c3caafbc3a14cbef4af722fbc30c4f3ef0d0d2cfbc230cd3ef08b524fbc3ad4e3ef1f3128fbd479cc3ef0c5b20fbc296cfdef095b2f7bc3c2cddef0c8b277bc262cedef0b5b2b7bc252ccdef0d1b237bc38ecf5ef286d2d7bcc924d5ef74f714c852bdea84272f7943694bdebc0262f784e290bde198a7cf79954973dea3466cf78ba1933de1d1652a2ba7bc2c44a9ef0d9d327bc339489ef09e53c7bc5c941bc158f787739a3de166a0ca6a47bc38d4e1ef79771999543de3ffe60f7bcbb903de2e6a7f77844397dde150e6f7785d393dde3f4e7777872b95dde1a5e6777857791dde167e7b778b9f96dde1d7e6b7785af92dde177e7377864a94dde126a6377874290dde1a1a7d77aa10975de50da6d77af00935de138a75778662955de655265778745915de11764d20bcbbc3a14b2ef1f4334bbc2ffc92ef17ff38bbc7ffca2ef))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffb3ddfc273cb77f0bef35dfc3c7c977f317339dfc2cd4a77f1fed31dfc3664cc3943bf8fff9f6fe11be5dbf87539b6fe1b2e4dbf8fe79d6fe12de7fc2aadfc2ffccb7f08e722dfc375cf37f0baf2cdfc247cd37f0aff24dfd188ca93d71bfad5f946fe1e4261bfbb5f906feec7e7ebf8bd397afe14ae6ebf849793afe19de4622bb5fc3474ad7f0e67335fc7d5c8d7f08af3d5fc5fbcff855abf85ff9aafea57e4abf8fab9cafea93e0b7ea95fc3a14c57f0bff215fde5dcf97f5f3f2e5fc3824d97f0d7b265fc2b1ce97f0b172a5fc325cc97f0a57225fc2b5cf17f1fd72c5fdfb7cd17f0c95245fd5084e17f5dad285fdca7cc17f286d205fc5d0cfe7f0cc5205b57cfe17fe6f3faa4f93cfec2be773f852395cfe2ece673f876b91cfe135e7b3f850f96cfe157e6b3fbf6f92cfea67e733fbdde8217aa67f5421319fdca7c867f0e853e9fc3434ba7f0bff369fc217c9a7f4f9f3a9fd117caa7f0943329fc5d0c8a7f32a93c9fc2d14b27f0e8b349fc2a6c927f547d389fc3c0ca27f5e3f309fc2534827f0a753f1fc31744d595e3f84619b8fe1a064e3f94cd9045aec7f0bff2b1fda8fccc7f0b67231fc2b5cf47f0eaf2d1fc307c8c456a3f864a928fedbbe723fbbef948febfbe623fac1f908fee87e7c3fa21f970fe2f726c3f8713930fe139e4622ba1fc2a44a87f0927321fc7c9c8c45443faa109e0febb5a703eac1fc7f14d07f1727241fc3b3c8c45703fbcbb940fecc2e603fa3ef900fe1dce7fdf84379188abfbf0a7b37efc2fec9fbf0c0723115df7e198e57df878b99f7e152e4622a3efc3a14f7bf286d2defd72bcd7bf32a925efc3a2ce7bf0a8b29efc2facc7bf6e0321efdb2bcfbbf2fa92eefc366457f56ddfbcbb9377e1c1275df86bd9577e158e65df858b9177e192e79df8feb9677ea84269df94369277e8d6e71dfae579477e683a61df9f959077ed95e30eebf6fc2004bdbf0e85376fc24349dbf0bff3b6fc5ffcadbf7977336fdcd7c8dbf0e093d6fc2424b5bf0d09356fc3c2495bf0d7b396fc2b1ca5bf0b17316fc325c85bf0d573e6fc2b5cb9bf1fd7366fc325499bf729f3a6fd5084a9bf5dad326fca1b489bf75e73c6fcc924b1bf5caf346fc205c91bf223d386fccaa4a1bf40b7306fc3a2c81bf0cc53fafc3664bebf0b4337afca2a49ebf0de73bafc2ff4aebf281933afc87b48ebf0e173dafc38e4b6bf0c0535afc22a496bf366104ec5cd7e2ffe535fb0af98d7ed2be435faa4f9f57e3f7e5d5f853f9b57e130e4d5f86c39d57e18ce555f85339957e16ae455f85979e57e2e5e595f84f79897ad2bf0bff24afc33fce2bf0c1f28afc35fc9cbd615f85ff9057e2ffe7e5fbcbb9797e1dfe6e5faa4f825fa9cbf0bff3b2fc5ffcacbf7c5f332fc31fc8cbf09873d2fc361cb4bf0c67352fc299c94bf0b57392fc2cbca4bf172f312fc37bc84bf093f2c3c5f17e17fe5c5faa4f9b17e148e4c5f8bb39d17e1dae545f84d79917e143e785ea22fd017c1d09785f87429617e17fe685f842f9217ef77a705faa109417e9f3e605fbfcf9017e158a479ebfcfccaa4bf3f0e8b37cfc2facef3d4f9fb83e83432ef3f0d0d2bcfc7df4cf3f63cf04a651e7e18027b9f874296e7e17fe6b9f842f92e7ef77a739f859a94e7ee53e639faa1090e7e2e867d9fb14f9767e14126d9f98e39367e1996759f87659567edd3e659f87859167e1d16799f8ba59667e13d6699f874d9267e1516719f854d9467e9086619f86ca9067e717a7e9f867e97a7e16820d50b74fc332c9d3f0ecb3b4fc372cad3f0f0b334fc3a2c8d3f0b8b3d4fc5cecb53f1f5b354fc2eec953f7c9f05a15ca7e2e76529f9407822eac53f1f7d214fc2df475d17c9f86869727e11866c9f87819327e1a06749fbcac82532a93f0e85324fc7ffc893f4aef3c4fc5ca4b13f0d99344fd1c7c913f0c95384fc2d7ca13f175f304fc237c813f0cdf3f8fc3b7cbe3f09df378fc341c9e3f0b073b8fc3a9cae3f09a7338fc2e5cdf5d471f86189ec7e3ffe5b1fbcbb9ac7e91ee4b1fa68f9cc7ee23e531f84d898c7e1b62431f85839f47e108e5d1f85a39b47ebbde1f46a68fc30c4ea3f1fff2a8fde5dcca3f0ab1228fc3ac4f23f09a72c8fc359cd23f0ae7248fd77bc13cd711f8fff9447ef2ee611f9c689047eac3e7e1f86e79787e1ade6e1f87779387e163e761faef78227aac3f0c31330fc3a148c3f08c33d0fde5dcb43f41ef350fd807c943f0bb1390fc39e4a43f0979310fc225c843f1faf3e0fc5cc4b83f0cb1360fc31bc983f0bb93a0fc7fb4a83f17cf320fc3434883f5fe13c0fdef84b03f173d340fcc924903f0d9d380fc2534a03f17ad3f685807e1d0a401f84619ffbef2ee5fefa9f79bfbe14464fef86ff9dfbe177257ef8ff699fbe651247ef8b9d9efbe11765bef87859afbe1d164bef86659cfbe1cb6556ca9f7de5dcc7df6def21f7c255cfbdf08372ef7c7fb447dd6defbcbb937be8bde75ef8ff6957be610265ef8bdf950828bdf0e853cf7de5dcb3df346f34f7c5efc93df51e738f7c2ee4a3df0e5b30f7cc1a412b541ef8fff9fbbe16be5eef8baf9bbbe11be4eef876f9dbbe13be56ef868399bbe1d4e46ef85cb9ebbe3f9e5aef84179abbe12de272ca577c7ffce5df79772977d43dcc5df58ef2177c2a64f9df09c72e77c2adcd9df17b72677c3adce9df08b72a77c5cdcc9df177b2277c3254f1df09352891563be71a268ef8600923be1d0a70ef8686943be118660ef8fff903be16227f6fbcbb97dbee4de6f6f8fc093dbe12f6776f85bd95dbe198e676f876391dbe112e7b6f85cb96dbe12ae6b6f846b92dbe2fae736f858094dbe1502636f862690dbe106e7d6f864a975be126a6d6fa537935bebc02756f84e2955be198a656f874c915be6552796f8745965be1896696f8775925be17d6716f845d945be2f42616f8ba1905be16867e6fab37979be75326e6f862d939be1e16766f855d9b362acdf09973337c35948cdf1fa53d37d045cb4df0d033537d37dc18b54a6f8bf68265ae4df1fff2937de5dcc4df) (ReplayFast.packedGroup 3 0x1fff39bfde5dca6ff417f31bfc7efc86ff087f3ebfc31fcbaff0a7f36bfc39fc9aff09873abfc361caaff0c6732bfc299c8aff0d573cbfc2d5cb2ff0b2f34bfc27bc92ff0def38bfc24fca2ff1f5f30bfd61e412fd417faadf9f9fea4fe5e7fab3f9b9fe3ffe4e7f86cb9d9fe94fe5abeab3fc2ffcccff1fff233fd527cf4ff615f2d3fc2b7cd4ff09352d5f529fef2ee727f849a87f5aa4ff7977313fc3c8484ff76bf3e3fd0efcb8ff71bf363fc2f5498ff687f3a3fd11fca8ff1fd7323fc2cd41d2d447f85ff9e1fef47e587f864a921fad0ff79772c7b521fedd7e707fbcbb941feaf7e607fa311901fe2f727fbf84fd97efe3e5e6fbf843793efe60ce77bf8ff69465aaf7f0e8533dfde5dc8f7f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52ff863398bfe14ce42ff86ab9f3fe16ae5cff85979b3fe2e5e4cff84f79d3fe1bde54ff849f993fe1a7e517ea27fc2ffcf1ff17ff2c7fd7dfcd1ff5b7f247fc5ee4e1ff0e27287fc2c5cc1ff09cf207fc5cbcfeff49bf04d757dfe17fe6f7f8bff93dfe2f4e777f852b95dfe125e677f867791dfe1a7e7b7fa4df82afab6ff0bff35bfc5ffc96ff) (ReplayFast.packedGroup 1 0x1fbfe17fe5eff8bff9bbfe3ffe4effbcbb9dbfe89fe56ffb23e99bfe3f7e46ff843f9ebfe18fe5aff853f9abfe1cfe4aff84c39cbfe1b0e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| pos 36 ||| pos 76 ||| neg 106 ||| neg 119 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 36 ||| pos 76 ||| neg 106 ||| neg 119) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 36 ||| pos 76 ||| neg 106 ||| neg 119)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b76 : f 76 = false) (b106 : f 106 = true) (b119 : f 119 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 72, 152, 213, 239] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| pos 36 ||| pos 76 ||| neg 106 ||| neg 119).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 152 ||| 2 ^ 213 ||| 2 ^ 239).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h239 : (2 ^ 239 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h72, h152, h213, h239]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 239/2=119 by decide, show 239%2=1 by decide] at ek; simp [b119] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b36 b76 b106 b119
