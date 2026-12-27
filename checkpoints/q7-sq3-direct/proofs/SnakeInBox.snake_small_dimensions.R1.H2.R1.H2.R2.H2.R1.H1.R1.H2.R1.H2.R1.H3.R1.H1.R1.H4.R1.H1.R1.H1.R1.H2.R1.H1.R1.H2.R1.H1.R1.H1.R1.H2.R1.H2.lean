import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1187857) (leaf 18143082815497)))) (.fork (.fork (leaf 44531361882121) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 10671579283)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 1368103) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 30239724199943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 31338833174565) (.fork (leaf 57727112241189) (leaf 57728185999399))) (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 1400875) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130304812884133)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 131403384971431)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458746023))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 31339638464533))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 31339772698647))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57729259986953) (leaf 57729259970569)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 59929625469003)))))) (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 59929625501773)) (.fork (leaf 51132727140365) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 44535523155985))) (.fork (leaf 44535388905489) (.fork (leaf 132506252353737) (leaf 102158438020455122562727954))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206597))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 48934106488855) (.fork (leaf 65426781003847) (leaf 65427317907479)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 135804653068487)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 142057860575698924233867414)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144474900589715786290544798))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025113761) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 108807456308923179341512744)))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 149311710749391465442230478) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 141303419363537)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615675) (leaf 8523833403)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607285) (.fork (leaf 70926889607277) (leaf 70926889607261)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007))))) (.fork (.fork (.fork (leaf 70927023824991) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4227457) (.fork (leaf 4325761) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4489633) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4489661) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407763) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4424157) (leaf 4440541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424177)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 116559775957036))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 123157382692916)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 113261912113206) (.fork (leaf 123157516910646) (leaf 15772074038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))) (.fork (leaf 37984780302) (.fork (leaf 38521847846) (leaf 38656098346))))) (.fork (.fork (.fork (leaf 38790381618) (leaf 39327498320)) (.fork (leaf 39998783592) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 41478251061) (.fork (leaf 42149421623) (leaf 5145195))) (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 5390985)))))) (.fork (.fork (.fork (.fork (leaf 5472915) (leaf 44968337983)) (.fork (leaf 45639508545) (.fork (leaf 45773742657) (leaf 46444913219)))) (.fork (.fork (leaf 46579147331) (.fork (leaf 5751477) (leaf 5767863))) (.fork (leaf 5833407) (.fork (leaf 5849793) (leaf 5915337))))) (.fork (.fork (.fork (leaf 5931723) (leaf 49263829579)) (.fork (leaf 5939787) (.fork (leaf 6095583) (leaf 6177513)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6349397))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x17fa814d687fe07ff1805cc04607e103f101ce00e720756075703bdc0ef807ae03de03de81f4c0fa707dd03eec0fb4876870082253c14f40a7b029f029b80a7460436ffb01ff8c02e60232e19227ac0f28d89c2847a1f1915f4056182a30a6b43ff03ffdc02e602304cb98095151c09eb04f701e510f14b9d86c4e011100a2c508f43e322be85bb285611e3b081a0735a0ceb433b360b44124066c066dcbc6b00b97fd6dbdc29ad0ffc60172f20213c814f45f95039c01d581dee07bc07d35fce83ff03ff80f548f5b6fcab7fc509e579020ffc0ffe2ff501f840fc40eae03be01eb81ef40fa707dd03eec0fb4876844a79146d14d6885f2ffb17fb914fc0897044d0829c827815689d8b0a8e1f65a1c650d9205a120955f95466b013caf2641ff8132e5fea07dd5fe9827c5f9583ff01f840fc407ae07d383eec0ed0dfe02fcbdda58535a1ff81ffe857e1031a335d0ce2866c0339033ac0d603c8203c5227b8b6f68a7f2fdaa54fafcb429ad0ffc0ffe02521790109e409e604f3813d014fe5f9503ca21e290fc207e2039c83ab80ef807ae07bd03e9c1f740fbb03ed37ec80ffc21f72fcc0fc6a28db06240ffc043028e4a335d19b4866e4338a19b019b60cde0339034180d720688034b01a001af606b021572164816740f9a6d42334dacd6c16821cfc16861cfd79b47ffc29ad1ffc5ea82f5aa1290bc8089e604f3829fc14de0a76053d17df40fb20fb7073503a980ef00f5603dc83e7c0f248f0f570828de866b179a416f4863a6fa4a2e78173e0c1b060f818400c24073c03ac01d681df40f5f03df03ea80fbc0f2a478b37d940fc8c9420c6d0fff642403cddbebc0b2b2fac96d6248e4164816740f9b6d9eb7d5d10be5ec6a67d14d750d4833dd0cf8867e43360336c0ce406920695834a81aee1c6a6f6404fa8200b7d11104c08270755c810af958100516f4df1f25ac0100516f4de552f9a22a6815360f4a07b781e110f1cdade905146b52f9803c68b9403cae11f4863a6d330a3a8b9403c5ebcaa5f22425483b780ee20eeb03bc83b6915fd70f208028b7a6f8b212b012b40770077703bd80ed88edb457f047e4fcad7c301e34079103c703c9c0f008afe273f95e3916753d02bd724b58057f17c190e9428ea1d0d5f022f8023db851d41e1a1e8e28ea0f055efe42a4bc858200a2de9bdd85ec9442f97bd115340a9b07a503dbe41051498bde088fa6d33063a8f2c07058b66e5b90b1e50592059b02ce8bdac45262f6e2217c086051c9466d2336c1a14590447a7a1e994d0063a235de3c8466ed13764b4c419701e17040145bd22a6815360f4a07b781e111ed49f954364837d815ac885f375347ba92390626046b49d6a8e4a335d19b486716d40a189811ac066c066d819c80d720696035849d687ffa2be815f6335191c90a6b47ff03b381d94075c03b001cf81c7e076903b321d8819ac5e9bb33308e70535a3ff8bd425e9a438f17a74753429ad1ffc0e7607dba3358bc9889e6bcd50a6b431d23ff8bcfaa1f7466b01998199e07d803ec83ed80e680e6a03a903bbc0ef007aa07ab01ee00f720f9e07cf81921a7d287194364887580f2489e69da70a6b6f3aa279813ce5e776f34de6c87ff01cd2f3a57932bad429ad1ffc5e6c03ec81de00f72475eaeb5057e85470a6b6f262279ef31c1c880e580736073b01c9151d4392ebcbc0e8a039301d7973254f9ebcaa5e5703b503b3c1d740ec6057f591884a79794af274100508220412903b0401441303aac0eb514820b421f268a4f04f82f22a1cc41ccc075007652e4069f3d74fd0e50072a0747973d03b0411f114d687fe07ff0239c09485da1442f821ac086008660435178bd120e0484039a375f439c4100108f8863943ff03ff8bbec8b4702d202d28169605a6073303a780ea00eea03bb01ea41ed60f6e07cf21f400fa20fa643ea03ea811fe0481040b2335815fc1006427c033690ce2866c066d819c81a9e0d4a035817814a0a63eba1ffe8f86457d977100b7887906e3081f2515ee8b2f2efc818045c743ffd0aa20c2b160f07fe07ff03ffdbbc207d903ed23edc1cd40752075301de01eac07b907cf8406109f00cd76bad219b019d62069a6e307fe2eeea3d18bafa1ef2bb7c8cd62eb9975b90e8c0400440b2335d0cd80ceb2eb7214680e540e8f076f83d1c0f5007ac07af82bf809f00fff47a5a2becbb82994b0f2c0705ae1c5718479044f400f0507fe07ffa1f840fc4073903ab03ab81dee077c07ad81eb81ef40fa707dd03eecbb505d3f44f581e51bb5242daa7cd0592a13d0a6b50fba14600ffc0fff43e322bedff5c29ad0ffc0ffe2ec781ce00eac0ef707ad81ef01f4c07da6ec9a87dd0a31146e14d6c51b428c05f6a2e0c100108f88ffe2ec1a1024120e0484039a239ac0e740cd6027c5c98831ca3ff8baf8863c063d01f6119ad75ba1ffc5d7507db01d481dde07aa03dc37ed866b175b6eb941dbaeb7411f1bade8906badd2197027c5d3f823e218e5168e05a402d3039981d3c0750077501dd80f520f6b07b701f441f5408ff0240813e093625d5442c902ce80f92b92d16ec8f8687ffb75081f0c8afb0c9e811d95bb28fff4675a19d90cd80cdb066b81a900d4437e002ba22218e10c2bf8165646401f5d0a6b42de218e50ffc5cf345c3817100be40be602fa02fa81cd60e6e075383aa80ef40f5a07bb01f481f7487de02df173d509485d2242c902bf88c800b2b1f7f5d202e500fbf8535a3ffd0a305d1b457d8f8a87ffb74281f2ec9ba443582198a3928cd7457f02ce891f2066c2dc802ddd1a6c06a102d412ed82c1126e91ffe885f0433021a8a3928cd7433722bf80cd80cde067b834180d0c068e0340169cc096c4f402e3d87888767216869f3c16f10c7287fe2e6622e281716060e060f01ce81cee0eaf03ac82df80b8207e16e7021648b9aa53e70ed35cdd03b4b2ad69f3c29ad09485cd56e6c016807e3c29ad0a305cd0b9a50fff69f322bec7c750e5c5bb23e3a0ffc086b0435141228e4c100114d685bc43ff03ffdb930854902a502a58152e05c6072b839680e920e9603b901e900f6c07ba03de21ef80808080e02e11727cb942dca2425201460b9380afe28552272c32961e580e0b0568c1eccc78c442f970d810bf63ca95ad726e0f808afea0a705922e4d119a03e042bec7b354f9c3b142cacb8301d8a080085bc43ff170c9095204aa04ab0255c0e420e46073f81d041dbc0771077581de41dee8efa040381700170c0afe0535b71f4b8eedc76428c5c7082c9171eae3c411104ddd190016563bfa9e321d72b8e8075c6560cf198535a12900ac25c6f28298efe87ffa3b9915f65c352e1e03b69b8be8887022203b5db8c24f40442f8f2e5e65c2ce8b721243208f88a6b431ca1ff81ffe889f5d660eb4819d686764677233bd29c6066c066d833780ce00cfe068f8341c1a6e06a2035a01a68139e8bdf029b014b814bc0c6a4485a31ed2ec214f4032614108ca587960382c4dda0ad1963c9166d6cde10d41358043513628200211f10ffc0fff6dd42203c10f4087b021f021f80e3c0722039481cb00e640736039c239d8100c0405023f02bf8b7e65c19457d872eae0bdb9284a7a0418535a164871028b36059d0168009480e7a444fa146019d686764677233bd0cd80cdb066f019c01a1e0d1f035201ab80d780d1e069781a880d74069a0a7196fe110bf3b0e0e5cb894274701c91b4d4392e1ffe857e2df3039e9b7d4859202d116f0910d638fe0e5cdbad071fa253dd27c1650b7be5be1108da75b0397421ac931c38fe0e5c87fe07ffb6eb41c7ecacb5077a54f917ae0ac6056382f6c0d5c8d5e46afa19b019b60cde034701a841ad4069006a5035b81af61ee5057531eb5a9f62fda14d68fff508daf3308eb68ceb433b233b90cd80cdb066f01ab81a1c068a069d85570159c85666dcba2a7c1454568214d685bc4252021ac4cb69b060800847c43ff16ded08a408a60453838f80e800e8e03a503a7c0ea8075643ac16e3815fd6e4a0b78856645672b71049f62e3ab72048efaf1d15a34ca5d78e8535a3ffd0b240afe059d0e1b1323084a4028c023ad19f48cde067701d3115f65b7c27a00f2087434217e6f5c29ad16f4863a6ccca1290b6ae8b9e05cf8307c0c24073c03ad029ad1ffedb5a42c9063f91674051807cda3e3d15f652020cb834725b4f00cd7478b219b090900cf70683169cc79bc3ffda7cc8afb1f1f07fe07ffb6c48a7cc8afa057d815f89ac45b4603e3239781dce0f67074d01f210f4c0f878c810a6b43ff014600f8c8ee7072f03d9c1d340f87b6790b2bb50907a62d9581f09165e591a9dcf48164ca5879602b460b764f2a315690d9206c606fb01c201c3e864a16565a846d8a16c6110be51c94433011309f608cd7466d219b90ce289cb03360336c19bc06722d4c48e3a761910f09f6089cb91c7086a10d494938200a29ad16f487fe07ffa1648b5d884140256025680ef8881b040f817280b983586428c16bfd15f63b9e1ffe8adb057f02cd8167449ba442f813511b7c8dbf437121b181b1e0d9706f7037ac0df8055602b00ad6acedb2d60b5b85add2d6f016801d6e0e7b03d903ebc3e508afe0ad1a652e855416803e0cd8207ffc100514d68fff428c16b1908245acd457d815f8167407306d423696cb39a5aa5903b530c059d01cc19374da5b28e4b4e863a6c100516f4dab1454d02a6c1d2e0f4a07b786fb42aee50aa64dd2217ca3928ad6466ba37d90cd806c9067587e568ed43ffdb512da8d457d815f83fa08b3a2d423696cb39a0e8a6d4523ffd08884ab868e4a219819ae8cda4337219c50cd80cdb066f019c81a0c0686034701a601b0c0680068d035ec0d6004d80a71da3a857f143d9b4f028ea1d0f5a6002c402bf8b4ec89cba1555a8128e4886a6cf4c335d0cdc86714336033780ce406b906bd81ac2728d2ae1a743472615fc0b3a2d37d0aa823e222dc29ba1c0f11d70fff6d35a1110aca52ae28a4d69a69bb3698a11f4863a6d31a28ec147e04889c214ddab47704016c808b7a87ffa2be815f60f8703d35a5a84e5cd93acf81688910be51c94433021a808980cd7466d219b90ce2866c066d833780ce40d06034301a380d3006b906c301a001a340d7b03580136029c605881ce9368e816745904a05f047c4535a16f10c728fff500d8bc7818f68b8e462382efcb4501ea45950226e90ae20a5f28e984b6823e229ad0a6c0a47065da16c8485d2ae0435243972cf7a524cb3e48cf7433e233e90cfc866c066d833780ce40cfe068781af01a5e06a8034c835dc29c643aa42351682016741f0a08f885bc47ffa226d110e057202b80242da3a259f7430a03199160e85e0058b01898130e86be14d68639463da292c14beca8208ec846a875509cba0cd59e9466ba19b90cd80cde035cce5bacf0a19b019fc06bc10d02538c0cfcc8d573a50cf7035c886810d04867206bf4e5183ff03ffd0e720eae03d703de81f4e0fbb2cd105f6981840b3a07cd30b6ace5c21a84353396ab39015682ce3d0aaa0a8c50883ff11369086051c944350335d19b4866e4338a19b019b60cde0339033ac1a0c06b9034401a580d000d7b03580538c5cf2cd361e4101e293cb4b2ff03ff107b0836a900f452b814c008d007a043130a1783ff03ffd0afc086b284e8e6e81f8ca4f8459dc4d483ff1638cb2e007e2039c83ab80ef807ae07bd03e9c1f76076843ca2253c0b420a6b43ff03ffda11e87c6457d0158482a241e9228da1e2914f6044416eca33ad0cecbacc03360336c19fc0d170349034ac0d840d07068f43cfac89165b5775764521ffed9172cb422bec1cbd64ca080288fa4535a3ffdb2265931420801048091c091e02060243c0914072043932253c903a8afe021e0796008880b766ca40f20914ee17d1467f21a050cd8067003470346e8fcc18e519d6867643360336c1a2e06bc068f0136040360c7b432b164e11b7cd7e903633c7c826b226ad095c098e04dda4cb499f455a24dfc1005b240894f2293a209c1d14b606421e0369d1b548dab436301b240d940e0e0388837dd0c9439f81d8c0ecb03b081d7915fc194b0ad1c8ef94754cad839e01d68a7ce1daa1c8f638a15fd358a15fc33510fd60e649976c05882c8521cf258bc16841d8c0ecb03b081c809bb41e580e0b0978ac7947e550d9206e0037b01be01bec0708263a81351098c098e0415215800ba28aab15ad063a5057a1b241c0c0711038c8183118348606032421950194e054842dd229982db4272ec7041d089e323aea0ffc09972c4c01f880e720eae03be01eb81ef40fa707dd81da1129e07c64535a1ff81ffe8afb2c4e01584b05a043c0825305440d92451b5cd68f1d840d00dc70373029ec0a7c0a6e029d013688b82add9428b033ad0cec8f3643360336c19ae0cfe03420345c0d840d070687034781a6e06c02c509629912f43900544f07fe1dd6211901f348b269b8507fe07ffa110808883cbc0f1507fe02c901678a1325f6a080288fa6bd9a104008220412043f81104091c091e073781cf00818040e0487812280e40894f2c40216480b44059e073db370839842de9b0f4477b473da217c15fcd1b21ffe8561057f010f0b0e88afb1cbd0b7a472f21620b05a14e32c311606112f409ab46df21b89b07c86c606cb82e3c1bdc06fc02b00ad7820023ffd110c08870222039299896cc37261929bd00b04583e04d5a135912f404ae2c2521a4179728cdb044b9320508480cffafa30a6b431cb60c9b03c8536052f033f918f6866c0615019e00d28e9b216f48dbe437021b890d8c06c906cb838380e2206fc02e8a45b43064273db03c89af4340a19c068dc1af11af486be46bf2eb310cd80cdb0338019c819d60690068d81a082fa257bc5bb3047c4535a5f441216852e2be2aa278535aeb3040f414e32bfb85f44113e8ceb433b233bd0cd80cdb03380345c1a3e0d070687034781a6e06a2036001a68affe8a6e1ef23c798535a18e509d489cf6befa1808135e852418f70a6b467f233fd0d02866c066d819c019d60d7f03480346c113e8538053bd7df837021b850dc486c903650365c1c140dab037e0ec3c5bb416f10c728fff42752273d17fc06020300826bd20168c7b45c7217e40b50a46608f88a6b431ca242d0a5c57c5468fa1a450cd80670034c0342dfe7c29ad0c72d7bc42752345d0c04066c063da1a61d47c100108f88a6b47ffa2218110e4c814485a212a8d655ea91d74d7af1dd595a282c9016880b3c0eff66e10774abd412d62bcfc1d680ed4894f1020a16480b44059e03f2337087cdd5d9c0ac257940a4207c7caf2e8e7e44a7c552857f13b149ad73cbaaed25771073f03b181d960afe05bd35e012b468dae436c2d3750d8c06c906df0387c0d90060c49d2817a04d5c10051ffe8adb27320ea610d9206c8037001bd81bec13a5056ba15b109ac93ad2c870401447d2253c8a4e88aa0455810f015fd431a0b2450ad725f074807a501d85129e106246f321b242094859202cf016881e9ecdc20f6507fe07ff01f600fb207da47db03edc0e680e6a03a903a981dde077803d503d580f7007b907cf03e7cacb489cb2b9e0ca452fa28cfe4336033ac1ffc0fff5034d4358535a3ff81ffe885f2b9581d990948043028e4a336919b60d0a0a5c22bec4124985c4297268087ff0239c132e07c44535a3ff81ffe8afb2b82a1288128c08971dd6881e8ae2007dc4a4204129784220400364818e11bcc0e1a070f01c44184d578e9da6104a502001b241b8e06e606f3038681c3c0711038cd56b8200211f114d68fff42b093c5c08f88a6b431ca3ff81ffed6c1676995b2c1e1e84441e412eb309db40ceb433b233bd29c6066c066d819c019fc0684068f81b081a0e0d0e068f034dc0d4406c0034d15b747bc854fe0a830400423e229ad0b788a6e029d0f36c9902884b042501090635604ea45c72c5f86bc209be6066890ba920931410d9206d806e381b981c340e1e03888abb6a9143ff80fb884004535a16f10c728ffe07ffa5210ad2c84441e4135a2d75984eda0675a19d90a7c0a6e029d019b019b60cfe068f8341c1a3c06c01e6d93205109431ab027522e390c04317e1a4a831ed137c87994f74012b8642424071f2d0ffe0787b490498a086c9036c01c4455da3c21031c2309aadd4100108f88a6b42de218e51ffe84441e412824875984eda0675a19d919de866c066d819c019fc0684068b8347c0d840d070687034781a6e06a2036001a681b143de41ef50150579b630842640a13a95fec042418d58180862fc090b45c7231ed137c893742ec015e0f72c3ff80f2487c447ffa2bec1ffed6514222516e904951c987ff11d7114d685bc431ca3ffdac4e8540029c029dc2fa28cfe467fa1a010d02868243360336c19bc0670033901a381a940d8603370357c1a360d7e026c0806c3d4889ba463da17e4171c8bff2b15118fd188cdcc60800882e2a10101887ff118f110be207a2b0e81d99a3928cd74336033ae8b7c239c43acd618436481b61576c265c43ac86c9036c037980e22040042de218e51ffea0a71d6613b684124089f4675a19d919de866c066d819c019fc068406878345c0d240d2b0361034780d3404d8100d831edabda55f00a420f7a8aac29ea4441754238535a3ff829c754d608008a6b431ca14d81974065c04dd215f1105c084b99030a6b47ffa272cab7489b602220eb309db420922ae20227d19d686764677a19b019b60670067f01a101a2e0d1f03610341c1a1c0d1e069b81a880d80069a2a818f7aaa05429ad0a700a770be8a33f919fe866c066d81a380d21502a08008a6b47ff03c3daafe55a1429c05f4519fc8cff4340a19b019b6067003588359c0d200d1b1223826bca99404e96640a20b8105f561208008a6b47ff0227da9960ceb433b233b90cd80cdb066f0345c1a3e0d2a035901ad0135e24472a6513205105c041604179561009d28a57029b064700a021e660b788bfe03008305943302e3a0800847c47ffa2218110e08972640a211c109404241d123526c798c89af43462346d19b60670068501a0507943ff81ffed485231e354880f24a6ea107d23c3d0889554e11f48a6b47ff026e913768520029082fbc0a908799460b2276c14cc315e77590a6b431ca18e91ffc3c825d6613b6841240ceb433b233bd29c6066c066d819c019fc068406878345c0d240d2b0361034780d3404d8100d831ed0cac06486a95154bd0a740514028b03cf9643c1e6614d6854161c18148409f2bd9211f48a6b47ff0295c14b60548479f214a9d2ec29ad1ffc0fff44e581368a9f00f0f42220f20975984eda1049033ad0cec8cef4a71819b019b60670067f01a101a3e06c20683834381a3c0d37035101b000d34550245373de4823e229ad0c72d40a4523814907c04242e14d68639500dac8687ffa26d8a9d68d7a435f2eb3119b60670044301a401a364c8144d7d4ca8a719530c135e54a62a628227d41240ceb433b233bd0cd80cdb0338033f81a3e0d1e035901b000d3454cb1494a25e813568dbe4370a1b180d940d8b06d587f75a9363e6aa83f4bfc14d704004423821287448d49b139f04006a518fff8200211f114d6863947ff03ffd1a2e868c468da19b019b60670067581a601a140681044fa1108110c08871e5e13205121687994212014b8126e851605b32dd6820023ffda9268886044393205108e084a02120e891798c88fa4535a3ff814ae052c02a423cf90a50e97614d6889f4675a19d919de866c066d819c019fc0d0f068f81a880d80069a97fb04004535a16f10c728ffe04a3015000a700a77053d85f4519fc8cff434021a050d04866c066d833780ce00672067581a380d2806b106bf81a401a94066e068d835f8a86a88972a19b510513963cb02a05226bc139e84e944bd021280bc4060204d5aeeb1102c8b8e463da36f91b7e86e14457020b8174e0ba603630363c0d9405010f740362c0dd20dd706d581e653d263e5a0b78863947ff01e4909b026ea0787ac81040360b8e463da178531b43ffd74ceb84a080085bc431ca3ff81ffe88972a0f81e4909b026ea0787a26e940361ea44417031ed0bf24c8145c72212d31b410010b78863944e595029136c09af04e7a13a510940bfe030081808102c8c1645c7231ed105c082f05f78309c2ecc10010b78863947ff03ffd1e1ed3f8040b220b8630209be45c722fbc0bf40bbe060b231ed0cac303e080085bc431ca3ffd15b6084a18d5813a9171c8bfe030101748182c8c7b432485fe8547853d9909c2bfa78cc100511f48a6b43ff03ff8094851aa428c14e7908220412022001104091c091e0735239bc0e728e77039e0335815fc0997027c03979a40052020a7194f20a35a1c9a0c728fff44e591d35088853a128e48b76578ec0ceb433b233bd0cd80cdb03380343c1a2e0692069581b081a3c069a026c10e0c40360c7b68e78393d13160530027724ee91b9c8dcf43630363c1c3e0e0f038c1941866ba19b019d6f20a0ffc0ffe29b681f640fb48fb607db83a980ef00f5603dc83e7c8c78885f0435010c0a3928cd7466d219b909f0066c066d8337819d60688034803468a6e214b868b7829ad1ffc079250492f2080884185c44d783c3d0a5c3c7b68e301e65983b31421ffc2e1015358f208787c1ff8a6c08cd603f081f881d5c077c03d703de81f4e0fbb228db4c3284942de90c7487fe299aa2e78173e0c1b060f818400c24064403ad02e5c0c8207e2457f03e3da40014e3027c02caca084c96d442f810c0a3928cd7466d219b019b60ceb034c03428a67a53390f433c82078b32120a3a43cde1316053004d5a742050fc1ff8a664b6071f7708fa431d21ff8a6288b4e05a781d441ddc0f6f07d3a321815fc05b84703a38291c1686c6036481b281b160e0e070d837d80e240b7a427c120bd274a2192285a860c83ff14c200fc20eae03be01eb81ef4530b42cc509d83ff01f1982a3119a11f4863a691da28ec0a3c0a3e051f81d200ee00f4a03d801220122c0c87027c14ad513960afe03f4a1fe80ff007a647f7148001fd614e329010265c0c728fff456d82258a56e8ceb433b233bd0cd80cdb03380335c1a1e0d170349034ac0d4806c2068f01a68a39204d807e7a9f801e0c844421c18806c18f6d1cf079da13e8131607e847e721fd01fcc07f107ef83f780fdc0fdb295d03f29415e8fd6436481fb00d9c088e1f9713a5421c9383c6c749f8079043c1a14d68f1a69060265ca52c045042181472519b4866e457f0336c19bc06880348034680f4cbc82044fa3c19135e04420c2e214b878f684e968e302ff81e5e860c4965bcbc844b033ad0cec8cee4677a19b019b60cde03380335c0d080d0f068b8347c0d2406a4035701af00d8406790683834381a3c0d2a069b81a880d800cfa069d81ad00d3451c90a71925a4a1f0cfb1057f03c19135e07e95494aa3f81f9e897a079da13e80fd0c42603f523fec1ff407fc07fb83fd80ff20fef03fb03fa81fce07f203f803f7c1fbc07ee292604e941f94cc5047eb21b241fae86d007ed011283f342de91b168d8e43630363c1c3e0dda038701831143e8bce181f06f146f321b180d920d8b09d2cc508200b47a5104c075909c90265ca40a0e8a6906147c414d6845042181472519ae8cda4337219c515fc0e9a43360336c19bc0672290001a601afe06880348034680d6014e31e410227d135e0e874c2e2a4a50a5c097a1e3da13a5a38c0bfe0745a183125189c4619fc868043360337819d6066e28e4845084e583a69a3e48cfe68ff0680835e235ed0cd80cde0675819b8a392b76609b009ba4f52212b817de3fbb497c8c1aa8f5233ad19dc866c066f0335c19f451c985313c828a4104f828d73472910be51c9466ba19b019d6040145bd3476515340a9b0abb9207c79041e12a3ae8afe27ad51d44ad1a43ad057c2bfa477d1970485cff51049422dc185c2c2a14d6aeb4452d813e50a42ca82873143e20800886602180816823e229ad0c728cd7466d219b90cd80cdb066f01a601a1406900340034681af632a04291029180a42090b463da26bc119e14f809d30afea3570b2b9fc9052e73610b2ba1ed07fe07ff087dca3368c1b073b81d641df607b007bf03eac1f7c07e147db319a47e3c1ff81ffc518f03f101ce41d5c077c03d703de81f4e0fbb284a07da87ff145580fb20fb7073503a980ef00f5603dc83e7c0fb8c63c442f821a810cc0430080c213e019ae8cda4337219b019b60cde067581a200d200d1a28b5255a1a2d607925e4103ff81e1ea88d4daf513114d70ffe28b3945883c9418e9415e86c9038881c650e8c29ad1ffc20925e41061711e1e89af02971314109d286c905ff180785bd218e9a28e8b9e05cf8307c0c200644039e01d68172e064103f2213e092cad8120800d10744350219808600816466ba33690cdc866c066d8337819d60d0a034401a401a345111427c12d608faa0afea25d20925e4114008c2e4100516f4d118288d9448915340a9b074b83d281ede07c15a971bfc9e41143eca23aba8e229046408795aa3a878bc100508243c82903b0a6b50492f20830b889af029709431e3dc55a01dce04f825ac03d9c1d340f8703d3039788c801f22799850fe68809440896b143e213de3c2a09f04b5823ead0dd895e12d608fab26ee1e1c8791640d95598ab401e9a4e5c100511f487fe285522098104e08aa0455811581234091b074b03aac1d5c875903ad02068103c090e024483a29a1980eb742d004e4a325429ad40d004505cd691ded79983cb90675a33bd145c066c0338033f81a2e06bc034d026be4c6d42c4a1680e7e427c0253c08780b7a431d211e11b4e8daa46d5a1b180d9206ca070d838280e220df705bb2183115ae866005e78c0f8535a12909fc83a6aa1580e7e684e87f410b05364e0b3c4dc20e9d07fe284581f840fc4077c03d701ef01ef40fa707dd81e51a130d09b2fb50a6b4252509083ff02ce89b843e6a14d6d08f4252142448b82886b20a89488a7f214889d13508d83ff13c643b4429ad10d73c0e14d6cf3c425213e0ca0c80f8f077383d9c1f0e0f8e03d303c791f1650672834a146009f004004535a16f10c7287fe24e92217c10d408660218020599f600cd7466d219b90ce2cf010f8507c8427c46408c7da2ce89dce1f0a0b78863968212306c0c1c0c1e077d81ec01efc0fab07df02df80b825043027c141481f8e85a08c810a6b428c1413910d70e62080087fe21cc2219808600816466ba19b01ace06b905ef8c67a81d8a6ba80a8cd441e54078e076d83c680f2340e210d40a2e2731add9827c140b908008b3a078fa65c110be08660218501ba7a007808535b19001e5685182813a21ac744d238aa0402dd96761833b99f600cde24cb0f1f82002217c10cc043027d80205919ae866c067593d0079041e0208008a6b47ffb3f909ffc886a0433010c0102c8cda43372824919b60cde0222061710d100690068d014b8135e3c7b42d8c83f8535a81a079722dd95cd68f33019d68cef4336019c019fc0d17035e01a68135e4fed4517498d827c13fa131fc358626b14737a4c2935888e6e8770705104004535a16f10a304faf103404d60797239ba16ecaf17878ec442a1cd693c7893bc0ceb433b233b919de866c066d833780ce00cfe03420343c1a2e0692035e01b080cf20d070687034781a6e06c0067d01ad00d74069a023b33ec4135e2929547f0109809f4098a621302f2831a50f607ffd3ca85bd4100114d685bc431ca3ffd10d4086602180205919ae8cda4337219c54124866c066d833780ce404440c2e21a600d4206b9034401a401a340d7b0358014b8654089af0a71813a578f686010301120fd738c8b8e463da15e00ba80ba6064f8ae78200229ad0b788b7a42a481528152c0a9702a601dc80f4807b603dd03dec0f7c0404040702dfc0b840f1b47b333d449ea4885f0435821a809f0464003e0214609e5407b467b00f2089e803c1e0c7287fe0675a33b90cd80cde035201af00d6806ba057b2538c17be0602738b04f88f750a6b67a58b7658f50851802d007c087ffa217c09f005a0059d01f010f68cf400783a11109dc33b9a98a086c9036c0568e635c13e09e708762656b4f19a78413c640ed40ecf075d03b181d96076103b493cb48c803b5a16f4cecf278c339912b468dae436c2d37590f286c6036482e3c15540dbe153789ab8535a524c145e12455d4b32c184a7bb95a76a076486af2357d40f48cdb066f02218110e0444034801a001a344c814485a26bc10944f6e725eb9924a4232ad40b05370a737405188523066c066d833780ce40ceb035c834280d10069006b7034681af606b00a71853ad4124bc820c2e226bc0a5c04e96519a2efc180c8cb70b44898aa6e10f1e831caeb309db40c7b42d8057a87ffa16a40c281ee54583a351919bc1aa60d488d4a43360336c19d60cff40e94dc20ebd0ffe02c902cfc9b843e5a274a8d8b436421b180d920e1f036c01c640c1895a39ccf094f02d0bb918535a12900a304e20275ba1cc80f2289e626f68556516744d933f8b04f8273f93acd0e5339420800847c6738a21ec087c0405023f0392d11368ceb433b233b919de866c066d833780ce00d0f068f81a900d5c06bc068f034bc0d4406ba034d0538c0e5c8fff457d93a38274a86c8436481b602b46d37e14d685bc459d0e2501cbeb9d2656aa524c27e28614269b014d818cc84e845e31fbf8535a279813ce078049d2a362d0d908d96436301b241b2e0e1f038c81c2648744e950d9086c9036c0568c9cc84e6316ec83c7997be1f0a0c7493c649d04e5c859d490c8675a33b90cd80cde066b833f819f486820c0819221af7394632cc1493023b233dd0cfc866c033901af01aee14e373a50a6b431d21900190e0f1a44f30100116f48fff456d8265c274a8d8b46c721b181b1e0e17070f81c381834860c45ff01e9915f63cb924ef0b765181eb9ad0675a33b919de8bbe05c7819b019bc067002ff2343c1a2e06bc067d01a68136c09af023b213a151fcc49211f48a6b431d213d89be04dda451d81478147c0a3f039481220122c064027072279c4fc03c1a1b1e4f2616f48fff456d810e4274a8d8b46c7236590d8c0d8f06cb837581c2e0e1f038483069512007a649e4a17f95bb284d204c58176819dc8504079da33781e5e8cfa922b073226f689fbcaacc381d0d8c66520800847c47ff01028114c08a70241038f81d1c074a074f81d490ea80758066b1374109ec13a546c5a1b211b2c86c603648365c1c3e0719038499428535a1d1113cc4dca039f2e1b24ca429ad1ffe84a40475233e919bc0cee0ad3074c8535a16f10c728fff66c9a15f8153c4acd5d13010d8086420634435854f819ae8cda43372337d0cd80cdb066f019c00d3806a1035c833d80d10069006ab034681a7e0d7b06a70159129c63a8102ad12b8515b40b8e4537014501856098a0318ae6c0188e7c520ffc0ffe25efa217c9a60156826c0135809b0e877843be2335a5db536100ffc0eae9ae90ffe26ba23a9919ad2ece14d68a2f1d1704f650cdc8671466f019c81af606b00a718524e570c1ff81ffc4d69473521ce50e408cd604a78168499ec1ff89ace3dea0ffc4d640f8d0ffe03dcb2c20763452e119ad2eb60ffc4b041f7704004535a18e51ffe85180433010c0102c8cd7466d219b90ce2866c066d833780ce406b906bf81a200d200d6e068d035ec0d6014e30a75b34d8946689af669e03199188e0c7b42d4814900bf419420b788639430a030ac18f6b726171d05bc42f102629171c862606158c6683ff03ff81ffe8afb2690934600fc40739075701df00f5c0f7a07d383eec82a21f6a14d68a2f1d1704f65752614932570a19b9974c538e08008a6b45bd218e91ffc0fff664f013e099584cd44221022189902884704251338c0fb20fb7073503a980ef00f5603dc83e7c1e1ea991266ba1b241b8e06e6038c8136879780799428b030b899b00f3e666f01359231204e244e3a36f90c90854202fe01b18533e05d1437481bb013eca6e619ac0afe25db12ee096b132ee080284b9025c0a67c1054acc113574c8314d70401436401b80c0ac29ad0b7886395d66081e8983294e3029c029dc14f617d16537233f919fe868143360336c0ce00d7f03480346c135e04e944e7a2f1e4f9c100511f4cbb62656b3244992ccc194455022ac1234091b0fd6039f90945321a1d0f2ed208008a6b42520219808604c19440b2617119b4852e02d8811a019b60d0a126f0a6b47ffa111040f44c1944a3029ec796d29ba080288fa44db131a110ff312e08840401447d33211115408ab048d0246c3f580e7e44a7931ad26e44e86989731a20c4c052c98f90400440b221b919ae866c0ce93e890a71831990d72866c068b8347dcd84100516f48fff456d812e4097005d1441521558157e2b5a0c748fff456dcc5d831d23ffd15b6329a076303b2c0ec217cf0ad1931410d920de60380038280e22071903062306917f406484330019840b74a2c00a9106e01fdda26ad097204b854df0401447d224780818090f039023929129e05a12619213f0987886c903888748261cc1b481b5408cb11ef0fff456db82d8535a1458985a4c234725314911c9c86e644b781b25fddc100511f488aa045587eb01cfc8e874745a11e912defc729758b29a03b083af912de3fbb43648371c0dcc04da79790a6b5d660eb484124089f503d0538c19d686764677a19b019b60670067f01a101a1e0d17068f81a900d840d07068f01a880d80069a25f732fcc135e4bfb4537410d8200229ad0b7893f15494a14b0109405e213150a6b5e5b214b871d8853a72b7047c4535a16f11ffe94eb4537014e8821ab5d51c760cff412168b8e42d501544577429ad1ffecba525d5918f1977a8afb1e3b1277808a0a06825582e6b419d686765ce0927910888066c066d829b80a7405161d660824819fc0684068b81b081a0e0d0e068f034dc0d80e40295fe14780a4423358976d2ed60e78075a962f4ae61d754bb3975d0e4a975908fa424607eb01cfc894f8adf0e5e194d0ec7994d0ebb8535a150014f617d14b87cae1866f0d7b8200229ad1ffecb88429c8150029c6c9de035e235e91af686be43360336c19bc0670067581a401aac0d6e03370346c971408166527a26bd0888226e1ffe888611370fff65c10522115f64ab042224b508535a18e91ffc0fff658b226d808884b3125a812bfc96b28a8e066b01998199e07d9073503a980ef00f5603dc83e7c0eccc63c4324229dc14f617d15909033f90d008799433603378185c068e035c8357c18ccb20406251f748773cb5687ff124583ecc3ff81d8e87c45cd0851e0129f15c214d68fff457d8f1d840d009971cd68f2d975982092108da25180a5c0ceb433b233bd0cd80cdb0338033f80d080d1703610341c1a1c0d1e069b81b000d34438e429d38ec8535a2de90c748ffe07ffa2e78173e0c1f0308018480c88073c03ad02e5c0c820fb7466b0e68415fc0f8f457d8265c796c8946027c125e065341daa16f48ffe07ffb2ac115f40afb027c12bfc960e8b9f039e01d681f6e876a466b329a87ff12c0d0fb28cd62f734af7466b12be01d752bf214d684a4028c19678763a29ad094849b532cf08e795df0ffe073503a980ef00f5603dc83e7c5f9c3c3e95cc0e5e07ff12b9c1d4c0f5603dc83e7d7094253e57243ff895c61de295c485a12b4505a18adf05bc431ca18d118d48c4706250185018560c7b45c724c386bdc16843b1429ad0c728c7b452f0311c0a828c6646170a4b9cdd081a0e3f45211725eb901255a92b0470d838812561216847674e1f2560416843ae429ad956e4abc44f3cabba55c016841d96076193df4ab21fff0a6b44f34ab482d0876987ffb2ac1136c044473430a6b50340e6b4132e4a74453d814f814dc053a0228233ad0cec8cee43360336c19bc0cd7068b8347c1a7c06aa035b01af01ad606c0035d026bc95264a6c951305bc431ca3ffd544e84e945e381808171c8c7b42fc1ee88200216f10c7287fe056d12a0109d289cf45e3ca488200216f10c7287fe07ffa2059272a0552057527b9417ec8bab67fd4a2c2536129b808a08ceb534549e48535a15024f5c100114d685bc43ff03ffd94868946029c05f4519fc8cff434021a050cd80cdb066f019c01ad4069006ab035b80cdc0d1b0350026bc15b44a4f040b2617251b410010b78863943ff128cd09d285e202130213c180c8cb7032c858e82de23ffd08a08ceb43360345c1a3e06b604d7928cd0bc40b8e42a8c5b282a902ba93dca4e5a14d685bc43ff013a1139e8bbf052f0c068200211f114d685bc47ffaf2e493bc49ee65048114119d686764677a19b019b60670067f01a101a1e0d17035e01b000d3409af1494aa3f80bc40b8e4fdfa26290aa20ba6029b010988cbd103614d685bc431ca25180a700a770be8a33f90d0286824336019c00ce40ceb06bf8346c1afc211b44d78617109d2b1ab030102e3918f68ba63dd149da732549de24f2011412fa28cfe4341219b00ce406b906bf14eb8675a33b90cd80cde035e01ae8a75c29ad0a8014e364ebadd982d083aed4bc49b9629881af20b788c66450ba1859a98429ad1ffc49cb425201f111dce49b6937f0ffe03e223e1c08028a6b64dea279813ce49be0ad1126fd08251d361d35265611cf25561ece0e5e936509978eb70b2b21cb811453cf07e6e275c1c8214d685180517475b874d49ae8535a1460145d1cde1dce499324caa265c8edec99e4ad1a36b932964879436303c790a9c0e1f022824cf95c55267091de3c7a139604506486033b90f848cde067d496b8763a253ddc8c29ad8c8007c8428c03b1d129ee68a0b78924555bfa4f88177e13f145c721752303c2de90c748b9e05cf8306c183e06100309019100eb407de05cb8190414d6c96d428c028ac799807e4479ba3c590c6c852604b79972a4b430e607c7c2cbc2de45ca20b310a46799807e4478b231b90e288e2a4715a1c590d8c0d8f036481b281b160e1b06e581c440dc249360607c6fe8535a2de90c7489e604f3813d014f4491c2491124bd173e0c1f030801cf00eb407e4479523c5918dc87144715238ad0e2c86c606c781b240d940d8b06e581c440dc20afe060d24e94476c89ab4270826fcd7b4100516f4c91623bda12b012b4095b072381d080ee00eee076da4ed5dd442de90ba00e5b07a503ddc1eff14720b7886396470a17d091dcc82a90db0afe2f730400423b223b908d208cf022d07f3840b43069914418320802c8f905bb22ddd0b5811c52359a38bd0e32c893436301b24155406f909e321b20105493a5055f8ad78200a381d90e6c82f436302aa80aa80d8b041522afc8654b82cf8cc5eed1a7c8d3f4350219b019bc0670067b819b80d030a621ece0ee77909153e91b148da42f901de81eec07de03c42a3a8793521250a9d23520b30482723e3856683390d778200a2de991948a9b07a503dbc1eee0f7f03c7320a03c241005918e8411903b04016461220981d56075a90210afe19a884f5816f4863a64398556490f248932457a307c0c220612064583ca91e2c8f8f6424121ae436cf21191388aae02b4b20d81bec86c90388830690c18c8a203c023c18c9542de90c74a89005fd017f01e34e9729122078047830568c902c8b7645af91acc90fe3c2e1c5ec8770e33488f54750f1a85bd2568c16ee8b7645af8a3a890fe0f1f6359a38bd0d8c06f9070f84f190ad28bcf0c19040047ffa2cbc0aa447dc23ef881686d721b610d8c06c9037c81b20ad64381d1c1486c603648362c1bec56b2165647dc4ec10aae2417815a50df286fa46fb21bf10d8c0d8f03648365c1b160dae03688372c1bf60711037104e942b460c1a430622ddd51d60f9b4df181005161e8b5a0465212e0083c04e244eb84d4a41848228293025bc0a088dd646eba1b181b1e0d8b06df9c43820023ffd110c185c440b2233c126e8cda466d8d0a870721c250d8c0d97037c836589b6520aa3e64381d1c1486c603648362cf9bc2cac15747eae2aef207e08008598135f30a5c109c11da8f988b2b901d078442b4a4d78fcac39bc0e791d361c0e8e0b436301b281c1d195e329615a30805a2ddd0c0c06053a0d0e8754750e8a8200211f10b788fff63ee11fa90cd80cd7067f01a900d6c06bc040b222188ff0090b4c7cb1eb50cec85c1066d81a88818c16f10ffc0fff4457823b90cf88cdb06730341c0d440d6b041b2b70431f42baa19d60cf7023b2100108f88fff508da221830b88816424d033690af48cdb1a95046a023b233dd19f4866c066f033b9d37c100516f484ac04ad0391c0e840770077702bf89ddc51e066a20f67077383e3de42411f11ffe869c469da1a794408866c066f019c019fc0cee067d886ac23b410010b788549054b02a5c1cb40e9603b901e900f6c07ba03df0f2263cf418e50ffc057a457b232dc603c11f119d68cee63c3219b019bc06a4067d015e9093411da15fc0f665e3ba114116be0ceb433601a9015ec8bfe03062387d0e2486c60365036b81c1615a316ed04504675a19b016560684133f811f11ffe8ceb433b233b90cd80cdb066f040190d440cfa4c8905bc47ff11dbd0a9205c603d201ed80f7087c0427c0f2240b4119e614d68ffe027c11d6c0fb00734073501d481d4c0eef03d503d580f720f9e07cf918fd13cc09e703c92a3a8787c100511f4c74b420901238123c0e460737039ed8ea005a08ccf0a6b44f30279c0e4ca8ea1c9504004535b1cdd0810071e039481cb00e640e7a639d838fd129e05a2233ca27984cf0392e14d684a40dde816822eb51cb10b240a6b4a4221290323405a007d703ad80f621c0c0f9146d9075b81ec81f5e07c1077f03eb81f8e0eb607df81ec48afc46db237ea26d851d44719076b2253e36d42de90c74c6fa4545025382b468dae436c21b650db486c6036481b281b2e0d9a06e50387c0e1006e4071b0136836b68bfa02fe019210ba28604057f060c8535ae9a113ce3c5e14d6c6eb44f30e6b408a0bcb90675a33bd0cd80670068b81af00d340d8a04d7c6ea936b8f2b857f0d37d0d9206c80370037d80f90c60c230001e89274a09ab456ba15b1275aa67e31303ffe40823b5a14d6c6c5235fa128809480a7e236721d280ee20f4707b7457ea35311b251d3e0eeb03d4457ea33721d040eb88afe73450a6b476f03d288d4289e604f3ba8ea35da253c377a0ec68c130a6b635611a9113cc09e72356a3c3951bc1e4611f4863a42d602d680c908b6a123f45208bad040145bd22a6815360e9707b79bfc85a383baa33cc7c7c8cf287418bad08fa45bd218e91ffc051a051d81478147e0729072b03a380e9007a403d483d591eb407b00244024588afc04f81e6603c19375010624378a1bc91bcc86c606c781b241b160e0e0db1a1b801c5605fc0637a17450bd4b1ba1ffc466e472d03a580f7084f82338a128a2eb51759129e1bbd0ec50ffe2333a39b81d5407d8427c02bfa32043ff809f04656443d038f80e540e660735315fa32ec221d07942bf9a39c29ad1ffe8887022c0148849341c494484100511f48ffe2324a22a811560456075322068103c090e024482bf8f91c3ff88c8cc60d0e69463807c301d301e96463f62bf463d9a973a4f87ff03eda307518e81ffc0fb6652346090a3c3a4f8200211f114d68ffe07ffa2bec8c2688a60453824180ea48eaf02030ea25799846091e3c01cf909484623147507448535a16f108a08ceb4677219b019bc0d0f068b8347c19f409af023a229b8144e39c2139f0ffe230683ed80f540f9e1e662e12a304c5d68535a28ac144f17ee0944094b4a150a6b431ca3ffd79948a5e04438e9c063dc29ad0a58295c5513a25fd362429ad14dc45f647e3a13e22eb418e50c748fff5e66013e08baa8afb1e5c8b76519d6866c068b81af0135e45d61d3421e890f38a6c70795aa89d09d2897a0301063cd18f685320324819211c5e86c606df2711857f3a4f831d21e610f3c87c847852149812de1c0e0ac1255cd0a640714471521b181b1e0dc607178372c09b411920c9107fe03f081f880e720eae03be01eb81ef40fa707dd03eec855089b622d7916c43b442e995c55146d13dd02f614d687fe07ffa253c0f8cc51b457d8158414f4053e0537014e840d024f842282f2e419d68676421e055980cd80cdb03420345c0d780d07069b81a880d8009af04f70100108f885bc431ca1ff81ffec18703ca2c6ac09d289cf45c721808084c0c7b4c7e017e06bc2242e14d684a20252014e014f60a7e0be8a33fd0d028cdb033801a401a36456e8a370e5e074d3b91a2b4a39b81d54077a22938ecea2ac01da41dac876a03b083b3c1d8c0720076583ae81cfc3ccc057f03aed13dee93e16ce05b474651f2622aa21cf00eb5149e8aa404f88a9708fa448d0246c1d560eb75b0322bf9ab4d15251cdf149e080288fa4f8f9149d0824087f022001104091c0e77020601038121e048a073daf33015fc09af072526cc50a84452c0393213a517fc043c137a01831345ed1a24ab6993c4364818141c566a6215fcee520f22a8ea1e1d0401447d211047978393a080288270743aa3787454dcc83e0c1ff81ffc07e103f101ce41d5c077c07ad81eb80f780f7a07d303e9c1f740fbb03ed3129d0b24450143ff1140c89f687fe059d22058535a1ffa27e429ad0ffc44d20bed313e9094805a10ed107fe07ffb136915f4057e02d082ce80ed08f9a621e0659c32cc078a43ca211d913d40cf7433e219b019b60cfe035e0341c29c61e5a6263a1b2414ae06d8038c8568c7d9706d60ffc05a1059d01da11f34b92d08a10f9a455b1b5e8535a1ff809e409e604f3829f814fe0a6f03ca21e292fb487fe0f2d21684167406c903b423e690db007190cb30568c7d960476467ba19f10cfc866c066d819c819fc0692069581af01a0e0d7720daa14c00f408626063322859185c13e614d687fe21b331199198e0544054702a3c7d968e2f438c21c650e3486c606c781b240d940dbe06e781b200e1006e42246a279813ce0a7e875f07fe03e3229ad1ffe8afb1e5c8f1d840d039ba22342129088542dd94675a19d919de866c066d819c019fc0d17035e01b081a0e0d0e068f034dc0d4406c0034d01ff88870078a44d7910e80ffc41890f2907fe082507688535a1ff8887c84a20252014e014fc17d143b4233f90d02bb9543e3219b00ce00afa1e2f0f2e419d60d1b222101ff80878104a43648371c0dcc444303c5226bc83d20794426d10e01791a273e74ce3ffe0ffc0fff44f70e99c3c550e7c885110261ffe89b6875913a51e5ba9298200a2de90ffc0fff44db01110885204d921c704e940f2889ab426b26d85055454fa1d84524d095c1ff887301f1a0800847c4535a16f10c7287fe07ffa178817be898a45d382ea80ba80ba602010109808ec8474459791035110e04604485af3287f9c27fe1ffe93f14577253d1e6541ff80ed0894f1dcaa1f1915f43cb91e3b0b7650ac220680675a19d919de866c066d819c019fc0d170349034ac0d7806c20683834381a3c0d37035101b000d3414e321f02524c87c443ce03ff03ffd0f14844487a307fe21ee0fff83ff03ffd87aebaa504f7027ac0f1487944222438e83ff03ffd879c078a4222084ac871c0794426c417d84db026bc080288fa43ff10e412094843c1494a1b24408028fe04bd036d80f4089ab5dd6236f90dc286c603650362c1b561fdd4af60237808e0091f4415224a9e3f416610ecc1e510f14c2900f8d04440595b98e859590e9d3f36e61616561f9b044da33ad19dc866c066f0335e1c8c29ad0ffc04f204f30279c14fc43900f152dd94675a33b90cd80cde066b833f819f50a620ffc42ae0f29047c4535a18e56bd0bde405238149012168c7b5e1522d99af4c18e509b02e315fa90a6b43ff025180a7017d1467f21a010d0286824336033780ce006720675834981a360d7e108da26bc0884185c44e7af2f012fe0f36427d3a8883ff03ffd43ee0fc66154226d8860e076844a781f1915f624f842b08211c08008a6b42de218e50ffc0ffe07ffb0c990a800538053b829f82fa2bcb91034033f919fe86804340a1a090cd80cdb066f019c00ce40d5706bf835580d7006a6068d835f8135e432703ca2e699139eb1ab04bf81808084c084f05c72313c18f685f80f7402bfc0b322c6e13d507a60ffc432203ca227aa148423e914d687fe04f3011412acc0ceb43360339c0d0809ee021e04129485820401d1221b24157404660703038280850a3b804bf8403d0f40849074bb0a6b43ff012908560079444f3027b80c72863a43ff10b0c85be86c906f301c6475308afa0a3c291b908a0bcb90675a55980cd80d17035e026bc85c48a5704e7a13a512fe060203d0231ed0a6406490c9107fe02a430669ce9c1ff81ffe8e2b0637b0b6515f61f1a0ffc246e4228233ad19dc87c64336033782acc0cd70673833e80ffc046a055d0868108508b2704bf83e690f408c57423b0b7a431d23ffd15b60a8a04a70568d1b5c86d9436301b281b340dca070b81c500dc80638426d10a90dadc272c13d41e5a436481b602b4642900a3c3a958535a1ff873b089e70f1505da7acd3a655031a335d0cdc86714336033780ce406b906bd81ac1ceac2cad0d0433dd19f6866c033801ab80d3c153e73990fff457d829ad0ffc056120e2a13d014fe0a6f053b029e83cb486c9036c036d80dcc0de6070501c647d9641e903b4309ad10cc043008242335d19b4866e43360336c19bc0d06068501a001af641a4836b0400431ca1ff883d08cfe467fa1a010d04866c066d833780ce40cf7068301a180d2806a106ad01ae41afe0688034b036181a4c0d5f06bf107b084740f36427c814980a90a0975103a299c0a6022500324880990f408fc6463da2d7c5d688624065da285917fe0426098908fa42de218e50ffc0ffe07ffb085c0a90a0975103a299814ce053003248247d404c87a0463da2d6c16be225007e32535c0c480b57065da2ffc171c8616031922e98175405d4057730718280c23e90c72863a43ff014a00a52091f43242195816d40c7b42dca16a083f804fa2101a309818540fc651220638820023ffd0ca089ff4280217e0083025ae83f48c2a51df05bc43ff03ffd1f8ca2d742348891018de86384311030984d98865042613a9987ffa1240110efeea0879061608f888fa431d21ff883b28528029481498123e8648479b2126016d4090b53191be2847d21ff80a90a0974533014c08348891f43d021a1109200b5b03360403d19d60cf704678846d08e8844262a707fe20a88b76519d6867643360336c19fc0684035e0341c8310076860c4906c114ae08fa4f2d21b240db00de6835508fa4f2d21b240db00de620d2015217dfe05281fdd0247d0930403e11f487fe05330299c0a60091f501321e8109200b5f44a3047c447d218e90db00de6038c815210a403eff0294014a4123e8648424c019581216bbb637c528df7d97043c20c2a53d9f65c41290d9206d8036e037980e000e0a038cc056831ca1ff81ffeb9d843c52538c0888201b063da19580878047c4535a1ff882bc8a57029b0297c14b61f8f4485a1e81177c414944c581b241b8e06e8070f01364181c277a14d687fe1c7a214e80a420f36427c905410d9206d806f301c647d96fb5e10bf04f20ffc10a75d11a119808e007a046270a168200a1ff81ffe86c806d50429d11ee84700457020a9124c88c702d50f9a8535a1ff81ffe8997204a229ec0a7c0a6e029d10308825089eb04f701e510f14844420782824810cc043020910a6b43ff102f40ed0894f082521b240db006dc06e381b981bcc0700070501c647d9640ca03ca2136881e0078a6086a110879780f36428b0f58c7e3410010b78863947ffaeb30113ea07a0675a19d90cd80cdb067f01a101a1e0d17068f834780d4406b204d78273d09d2884a0301018043e6c0c7b45c7217e1694c10010b788fff42220f2097598207a0675a19d919dc866c066d8337819fc0684068f81a901a0e0d1e069b81a880d800cea1e6d821b91096084a02120c6ac09d48b8e42fc8d784137c900f42ec024dd0af040c60ffc0fff44e5901580f148444103d0eb32058c29ad0ffc05a10bed214603b4429ad0ffc051805158289c43ee0fc6479b21e812ae6a34d425d23b68200216f10c728fff444fa824819d6867643360336c19fc0d1703520341c1a1c0d1e026c0806c3d4889ba463da17e4105c0b8e425b2412117fe09fb0425b1e58200229ad0b78863943ff03ffd7fd684a20252015000a700a770be8a225c0ed08cfe467fa1a010d02bacc1049081e80b42066c066d833780ce0068e034a01a841afe0688034801a581a940d26068d90054209486c9036c01b700de00de60380038280e323ecb2027a272c09b0405603c52806c40b4a060463da20b80bf2104845c72212d04d501490a5205485f5b22078829a825d14ccfc6e080085bc431ca1ff81ffe8794601901e29135e04e944e7a18080c02084a063da2e391314904842fc02838105e082e020b02bb90b500c9a02dca140454e8e752080085bc45bd218e50ffc0fff5ff804121108e084a02120c6ac09d48b8e4301017480bf23495063da7ba01e6c84f907cd2142473d2046403d0217450990eeb2080085bc45bd218e50ffc0fff44f5827b80f28878a5ff804121108e084a02120c6ac09d48b8e4301017480bf23495063da7ba0137c8f36427c83e69095c05091cf4811900f4085d1447ba13207fda36ae0800882e1aea89be836501b844d541ff87f0e07684433010c020908cd7466d219b90ce2866c066d833780ce40ceb068501a400d000d1a06bd81ac07f9889ee799b0a6b431ca617114b408cf02a0a24dd148c40aa7f50bfbd436481b601bcc07190ad18fb2c113e985c5f7f811a00b620548452b893783ff07969e66c1b8026b423e90c72863a43ff079690d9206d806f301c64123ebecb0533015210a520526032423cd90cacb76214d685bc431ca1ff80f28a0925e410110830b8878a44d7814b809d289cf430102f1c12f40c7b45c7219240ba43f90436481b804d5c3ffd15b606d806e381b981c343eff026d02fec272423e914d6863a43ff03ffd112c08e704a7816847c54104a436481b400db006dc06f301c001c1407191f658fbe114ae053602a42fc187eb2888602220fbfd0f148cfe4294014a47e36066c048fa19210f28867405b5014b010dc87a0442382378089212860800847c447d229ad0c72863a43ff022587e6c89cb0297014b014bc089f43d0231ed19d686764677219240cd80cdb066f0192119fc0d0706750242d09202dc1448fa105816d408de1e45886e8200218e50ffc07945f8d81e29113e8ceb433b233b90cd80cdb066f0345c0d480d1e067501360403609ba463da20b81974065c04372212c2be441d06d5c23e90c748fff456d814a00a52091f432422da80b728b5e5f86a223c08dc12860802a6935cfa836f911ee86c604639ef9835e235f90cd80672067581a08113e88fa43ff03ffd110e04440807a7be83c54100111f487fe07ffafad00f28bed71f6c21af11af48d7e43360336c0ce406740675834280d04089f44430221c0888086e4807a1e2908480498049ba247d20a68b5f05ad85b99f5abec88535a1ff80a4005485103a299814ce20a6134981e296ede05211e6d063a4667019a03244100114d68fff42a0a1a610d34866c03380335c19fc0684067788205110c088708242403d084863f2414c9a4e0ffcfaa214d687fe1f2381e297d2e3ea7044faeb3019de8670034d01505198efa6608008a6b43ff03ffd110c3e704336019d00d30086e42a0a2128198e3e890a718f7787e3410011ffebe6a422102218110e3e704336019d010dc88470425010907d068d7a435f2336c0ce00690068db9b09f3e21a410d228cdb0338033fc1a16f37214d6863943ff0273d09d489ae0301031ed148c0f365e5e2f2f5d11c100119ae0d17068f841211094e6c2080085bc431ca3ffd113ea07a1d66033ad0cec8cee4677a19b019b60cde03380345c1a3e06a20359033a80d3409af04e7a13a527e2084a030102f1c10dc9f36063da2e39105c05f8064d85d98535a18e51ffe84441e41281e875980ceb433b233b919de866c066d833780ce00cfe03420347c0d4806c20683834381a3c0d37035101b0019d4069a06c53e078535a18e50ffc0fff44f5827b80f28878a42220f20940f43acc0675a19d919dc8cef43360336c19bc0670067f01a101a3e06a403610341c1a1c0d1e069b81a880d800cea034d036287bc83e00429e0291c0a48100f463da18089ff4100114d685bc431ca3ffd0a82bcdb04372212c1094042418d58b71c5fec04ea45c7231ed201e85f9064b824dd0af02bae14d68639429e0291c0a4837bd18f7047c4535a14d80a72052e17f1890b8535a18e90ffc242c08252f084408006c90637a18e11b8e06e606ef037980e000e060705038680e32062206130f5940f2884da1ee02295c0a58054843d0232991b9c100108f88a6b47ffaf67108883c82503d0eb3019d686764677233bd0cd80cdb066f019c019fc0684068f81a901a0e0d0e068f034dc0d4406c0067501a681b1423720485a291c5fecbcdb0425086e8200229ad0ffc0fff43c52f5e50cd80674067581a507ae6889f429e01108110c08871e5e021b91e6c884704250109073ea3cc6447ba26bd115c068c468d2140119b60cde034b03498142e13ea08008d17068f8f4e5135e084a139f0a6b431d23ffd15b60ceb034c0227d0a82844202900138909c884b903288bfb847d2f52c31d423e914d6863a43ff029ec0a7c0a6e029d0f4104858104a5e10881000d920c6f431c237781bcc07000703038280e323d4503ca2881c0a90a660465f016e5125cf2ea0ffc0fff5e9101e29743a88471e9ca19b00ce80ceb04372221844fc100108f8863947ffa335c19fc0684068b8347c0d78104851b9026bc110c04160485a13a5113e8602033b231ed19b60d075b83047c47ffa11107904a092103d0eb3019d686764677219b019b60cde033d033f80d080d1f03520352c0d540d07068f034dc0d4406c0069701ab046e435d51af3890b8200216f10c7287fe07ffa27ac13dc079443c5211107904a07a1d66033ad0cec8cee43360336c19bc0cfe03420347c0d480d07068f034dc0d4406c006750f36c10dc884a02120c6ac09d48b8e4301017e418f6ace00c7e100f8200216f10c728fff441701058630209be45c7217e80c020c7b427522f2d8f2cf2083c5426d9d334273d08f88a6b429c014b8b78c11f1139e86904348a336c0ce00cff068585f4507941b24373425bc0a4c138a77a6247e1a3ebc740d21097a1357047c4535af2c114ee0a47097d3c82823e229ad40f43acc0a718f25c121697d11e41233ad0cec8cef43360336c0ce00d1f0683834381a3c0d37035101b000d34373745372fe38535a33f919fe866c066d833ac0d1c06901e41214e1b9bc22b812f4eeb20942884708930a6b44f30279c1e36a8ea1e0f0f1e54750f0a8535a3ffd13ce0444113f04610445092f838085b69cd82dc8c274c26bd494cf1c047d415e90d488d4a43360336c19d60cff734f3c565e36a1219e28c23e90c74bc58449f02da809403bde109f011e52094bc210364818e10e323be60c9106944695219b019b60cfe033b3bae847d2f12848fcf1507878f0d211f4863a42433c4f9e172f12c31d4f0807898bc3077d53c0e78630cbe785f0dae46d7a1b610db486c606c781b241b2e0714038101c201c6c0c6f4fff3be8882521b241bbc0de60380038280e323bd30b7308fa448fa552436c4f081df5432fc784231be4858104a42db21b24703429ad0c7289460c7caeb3019d68c7b433602d98bedcea30200c2de90c748b5b02dca381d1c148e0b436301b240d940e0e071581c4818de86384328830dc32e8305a11f4bbfa02dca381d1c148706436301b241b2e0da60707038bc1b540e2b037a031bd3ffc05484315024a9097c23e91256092e02a421bc51bcc86c60364836981c1c0e2f06d5038ac18de9ffe0315212f831d253d8324418e9197c16da0c748ca6030e030e80a9088cb43792363c368c18e91b4e8daa436b21b180d920d970717837981c5c21220c910b7a431d23ffd15b63bc60ffb8800018de863843290192116bc86282b0708fa431d23ffd15b6046e024f07fc40a9090cf4637a18e11954062805af2e784187c295a08f8863947ffaeb3042368c7b4675a2d5894b45f456ecc10c9dd4c82004d5c1ff815fc1df230b8829e0c748eff42c4047791b7c86e04370a1b180d9206ca06e7038bc1bcc2207038b01521246c06384653064889eb01ff8772290981def07fe1dc7242603f141ff81ffebb89457d842603e341ff8770c90980f5d3b81084c01ff81eb60fba76ff07fe084c075683ff042600fc207bc07bd03e981f4e0fbb03e32ed5c1f8cbb6b480ea362d0d9086c603648381c0e280719664f3ae805bb22ddd756a08fa431d2ed6d0c7c0b6a09a88eae50d8c0dae048fa24ac6ad223de11f4b2c85ab48eab1c11429ad0c72863a43ff03ffd765e8a7a053d814f808783a5a5d74027b813d60b7645bba1e290f288b5f1d5a816a008883acc044faec0819d686764324219b019b60649067f01a100d480d07063da461c0c040ad74557057c8535a18e50c7487fe07ffa10f074b484f204f7027ac0f14879442220eb3029c63ad21d7402dd916ee8b5f1d5a816a040f43ae15d81019210c9205ac063da3e6914bc0602761b08f642c80ad782de2311c164c0c66465da30ac1b0e8b8e4338017880d22dc9a11f48a6b431ca18e90ffc0fff432b018f816d40c7b49a8817e80a483ab94363036b8123e892b05ad0447d1f34854e1c77a2bb90d8286701a8f04014705242990d920df60853a10b856bc18e975a60b764703a3829215606c6036484d4474648daa06fb0429d0c7ceada756aeb1a0d7286ba43360337819fc0cee40e906bc46bf219b00ce40ceb03412074847d218e90ffc3a9e431f02da826a23ab94363036b8123ebaab05ad33ef86d381be411ec90bd11ef0e2f438ca38d90d8c06c906cb8369c0d9006da27e9093e11ed08fa43ff02da8123e8b2605ad0f9a83ff04d6009a2a12b026821e297528937a0c7487fe0324216b029ea3e6a0bf02e3a11f4ba560c7509472ad906d8738904be74d706b05034219c80ce24f66148c15061e34a8ea1e0d20004ff8a10a9cf74e998743429ad0c728450453b8e6990a0086024d9b0aaf0535a16f11ffe94e302ca0e7550ac88514054f82a78171c8aff062502c69163685b111b71efc1fff0fff508da221cacac22f8280ce6b412f612c8735d3a661e2f0444423739a41fff3a1e434e21a790cd80670035701af01aece75611bc247e0c9086040ba308fa431d241290d9206d8070501c6416ec8b774f45a1280f4a4d37d0d920708071582de90c708c6f5d1b8e90016ec8b775964238bd0d8c0e1f32ef063a4703a382d0d8c06ca071781c480c9086511835063a465f0197816ec90080c1908fa431d236b81c5e406a0d728d764336019c019ae06ae068b04f65960c1ac140da81a273ea23da080286c806d5020a9118c23de0b285bc208028b7a5cfa823d911eeba031d06020a91b168d8e43630363c1b7c06de04d5a17a80a1c265a11f48a6b43ff0231808c20f36448fa144811bc1e82080288fa4535a1ff84d269eb706df23cd90d8c051206c581e81105488de2607040146d3a36ad0d8c06ca06c581b84c0ac10050e2ca00043650216d0efc10051c1c870943630365c1b4e0d9610e5b9a385bd27fc40c708c3b02e8a1c2553228d9706cb21cb83ff03ffd73481e2a0b28e74a0a9085261e6d06344635216f10c728c47062526ec82de23ffd0acca1ca456722adc8f0cb76831a4824c635438280e3287e660be262a19d68cee43360337819ae06ae034532c1823e23ffd0d388d3b43360337819fc0cee0be884d1c949c3ffd088846be49be10020d4286a243360336c19fc06760be884508535a14e0274c1111c34c4cec47bc13e0f4ac1648733687fe0a3c2e48d15fc1d5a70f639230397029ad1f0c39321a9d8e6450a30e4c20b421d7a729e39845c982e61c7028047c4535a33f812168a47683104680b5384769c0a0cfe8228a81a019d686764677233bd0cd80cdb066f019c019ae0cfe068b81aa80d780d070687034781a6e06a20360033e80d74069a0a718868008f88a6b42de2e4bd29d694931c4d0242d72b605414fdfa1264126c0c4a02f0858e8535a16f10c7285360292031ed188e05b206332d50d18560bbf171d0a6b47ffa15f808a2a0701034033ad0cec8cee5baa219b019b60cde029e0291c0a420524068b834f80d780d1e0351035bc0d741537026c02b68412c37bf3a3f0a6b425201684763c2ce80b421d9208008ceb4677219b019bc0cd7067d023b908ec88b639b10a6b47ffa2bec71ba8a7b029f029b80a740a2f028b0146008a28ceb433b275b00cd80cdb066b833f80d080d17035201ab80d7806c20683834381a3c0d37035101b007128387c1c80216847654100108f8863947ffae3b01216b8f4063da17e85b82ace0188c89be8623816c01976860205ff9f8f87ffa17e80c281942080085bc431ca16c431f8846c040b2c604171c855c02be22ffc0c020c7b426c201b9c430114519d686764677233bd3ad8066c066d833780ce00cd7067f01a101a2e06a4035701af00d840d070687034781a6e06a20360033e80d74069a1c4a0e1f008f8863947ffa2ce80b4238b542d2016981d94b7e00ae9047c4535a16f10c7294e310d001d9129d694931c4d0242d0b6238a002a0a63f10a480c7b46238bd1518cc8bff257b0a6b429b014b814be1fbf42ae1ea88535a291c5fc620170a6e8c81190a4100108f885bc431ca10f810fc090702420806c6f7e0c7b45c722ffc0b602bde14d6894604a381290710085a11c7f047c5c3e016841d94552a0b42865e0800847c43ff01148114c0e3e03a001d5914d6b86f428c0ca6839f429ad70d684a402d0873e82d085c0039f411f114d6863947ffa87dc6eac8a36029d029dc0a7805360523814906fe0b812457d02bec0e5c074c07c3063ec0ffc38261c2601df00f5c0f7a07dd8e0907e342de90c74b82f45cd8173817d605f60323032381cde0eab0bdca15180c148e1f4388a1c490d8c06c903650362c1b5c0daa070582ddd16ec93f405af858e8767c6fb40f4ce0ae0e000e0a26a53827472381d081ddcd4c670301f220ffc352d0fc507fe1c0c07c6838a238a91c5686c606c781b241b5c14d507050568c5bbc3e1c1cbc0e9a1a9735778336033ac44dc100108a28ceb433b233b90cd80cdb066f0335c19fc0684068b8347c1a7c06a4035701af00d840d1e03510356c19f4379e5bf621648290898ed5baa823b908ec846a045b0de550e62205a1ffc073403a903e79948c11f10b78863947ffadec46fb48b4a02d30dcc10bf20b8e42ae057a8200223b908ec8419040b22139b954100108f885bc431ca1ff818f6b7bd443d010f810fc071e039101ca40e580732039b01ce11cec0e7a457f0d4b86f7e0b8e45ff82bd909d20aae6c7905bc50078fff8200211f10b78890b45b3024dd5e8a8bff030102e3909b020036e570400423e21ff808a408a60453838f80e800e8e03a503a7c0ea8075643ac03ad908e80afe039f2d4b9ad4c3e180e980ffe1bc921648290884765bca81cd1948c63b5326885a01cf505bc47ffa1cb865228ada1bc4051e015d485f91bc28b8e9948a51e06f08b77d0f9105bc47ff03ffd171c85f902a882d5c8f541ff8177c0f8b07c783b9c1ece0f87074d039780f4c07c6427c0d5dd69ba6d9a080288fa431d23ffd15b6089604a78c84820948648436481b380db00db6070303828123e8b5b0231016e5125e85b64223220f8106e82a60ac2dc8a6e843ada08008fff4675a19d919dc866c066d8337819ae0d3e068f01a881a7634304567215990aa00ab7102d0400423e229ad1ffc08a6045381d490b44073e425204e6c475416f16408247905c72178827546ef4e04c16c065dc11f10c728fff42d201698575c11b040b411f10c728b4a02d3057a8535a180014bc13aa0c02262a14d685bc43ff03ff81ffeb67403f101ce00e720756075701df01eb607ae07bd03e981f4e0fbb03ed23f192fb436ca457d051e140d024f849ac0824842368ceb433b233bd0cd80cdb0338033f81a2e0d1f0352035980d7806c20683834781a6e06a2036001a682fa2345a1b682da110a7c0a6e18d582e390ba405f91a4a826f91e6c84ae02ec02ba96db807a05aed813a96bc20aef2b370b7a4ab9a1c510e2c86c603650362c1c1c06e109d281745099026aa0ffc07945b3f227ac2b4690eb453b07fe1b5b21288129e15a343b4236b90db086da436301b241b2e0714071b031bd0c70a2bf07cd22c9c32e01f1a14d685bc43ff03ffd29108afb09ac081a049f0884710490846d19d686764677a19b019b60670067f0345c1a3e06a406b301af00d840d1e035101a682fa2345a1b3f2da1114dc31ab05c7217e4692a09be479b2176015dc85a805bba3829214c06c903b4238ac144e15730f4105bc580e2d7a1098235f01a140b8e831ca1ff80f289f8f426c027ac1576201b114ead09863dc100108f88a6b42de218e51ffc0fff5b1d0d86d10f4043e043f0241c0908071e039101ca40e580732039a21cd81cec0e7a457f016806a5c35a9071fa129011368ceb433b219b019b60d1f035201ab80d780d1e100d8137918f685f905c721cb90b78863947ffa2bec17fe0af7457b232e8155c0bcb0275013e03e76392e1ffc0452071f01d001d1c074a074f81d490ea80758075b22bf80b40361f03a62d4b81ffe8afb0228a33ad0cec866c066d81ab81a3c06a2027c34918535a1288094835a90e7d0ffe1b0781ea81f3c32914be8a33f90cd80ceb07ff03ffd6bf21f126c0686894345219b019bc0cfe067735fc857d98fb857f331c8200ad7cc47d42bf9a96cd7c50d5c8d5f43360337819d606801afb23ffd6bf08afb113d0f8607a597d187ffa114515f4d622115408ab08f30afe6b8d05bc431ca3ffd0bf405f9063dac1e85c7418097a2cc2e180e411f111f635e102752d7446bb614660b788639430081808171cace018f7040042de225fc0980081658c08b8e831ca3ffd0bf420b0494105bc47ff05374692a0599057f82e39635604c002ae02f29a21429ad6b1884a20252052106a5a15a2198e0d6e81d6e0e7b194d0ed69ad9a14680e540e8f07a381ea06b52865e1ffeb5a3457d8d6986b4235991ad3a39980ea00eca4f41a13d88b644e68be8c396c1d2e329a1d8d0f671acd223e90c748c8f073381d44122e11441d973596472b01d2065341d86080288fa5ac7a22a811560e7e5ab48479827c039783d063b1e1ffeb53b1aab8114515f618fb6b0b05a01dff352d1a9b0cc7037da07c843d30d1001d343578454382a280a8c094b4a110e5e05bd213e069be86c9036401b801bec0708071584e9418de84d642b622eedab04369d1b5486d6436301b241b2e0e2f0705038b9993c100516f485d145e7017a40c188569456ba20ecd17c33ad0cec8cee4677a19b019b60cde03380335c19fc0d17068f834f80d480d66035e01b081a0e0d0e068f3540831ca1af00d847bd61a6e06a2036001ae80d34d4e608f8890a3dc3342e1a968d44d1c8e074203b803bb81dec352f1dff05e2171d127b42a3196485bd218e91ffe8adb060f818400c8805c905cb831f80c8207e44635a1c511c548e2b43630363c0d920e1b038601c440bfc0c1a4305213d8607ccc7008028b7a5a81a2a6815360e5b074b83d281ede07c142b4a37d90d9204f80cb234df9a7c22d1c1ccc075003d483eb91ffe84f80cb203e1915f6d2461ffeb443457d8d168688034b4075b81ec81cf604f805bd2d341177c34dd0ad18d37d0d9206c80370037d80e1013a5026b215b11776174611f48e0a3cff0b7a46d721b610d8c06c9037c8387c0d900708060d24e940ba28bb60ad90a6b42de23ffd171c9f8f42e9017e4137c84ae02ec02bb90b5034ba4ad1a4ed51b5c897a03630c0711b7c0e1f053732e985bd22ddd20168e0a4865217a08fcc23e90c74b4a1451d81478147e0e5603a401220122c06400643813e033b8a7e10831267e51bce91b333ff3473027c0100511f4b4924455022ac08ac081a040f0243809127c8e1ffe85f904b309be8cb2016f116f4a6341a3e82e39177c13c64363038381c5e05d14d7f02ddd16ecb2c84715a8ed90d920bb703888c1a82de23ffd0ba405f904df212b80bb023b60577216a194c4100511f4840c02070243c091404f835bf346845c7866d0345e183216f49a98438a238ad0e2c86c6036481b281c1c071103708174518348bb709ad04004535a16f10c72b2fd05c72d0950a7c0a6e1a1381360403609ba463da2578099c04cc05ff820594d768abb17a2a19682f342b69a20c236c58dcd0fd09f07c7e1d3407c8472f01e9809f0329a0cb2098d01e3cb432196ca2ef867dcd0c214d68539672b05bc58308fff82c901680290898ed47d7065c03e44c1b04df412f98d541b2504d429ad0b78863949c7251d05b880bbf026c0806c18f6857c56e3832e82a0c226d19d686764677233bd0cd80cdb066f019c019ae0cfe068b8347c1a7c06ae035e0341c1a1c0d1e069b81a880d80068a035d01a6815b4cfba3ef218c60800847c431ca31280c628614063da1800197684ea42d9013041216a017102d14eb1f350400423e229ad0b78863943ff03ffd66e88a6e029c8ce5409b0201b026f226e918f68bef02fc815c4095c0656052f8296c171c890b45df0124062a40926440b222b8108e0f8f19e523eed19accd460c7487fe19d822a38151e21f7466b019a0670a94c6039c83ab80ef807ae07bd03e9c0f40864842c9012d962408719422c021dc0d9210600ed10f6703ff01f191d340ee7072f0cea109ec3c7a08028b7a47ffa2b6c112c0c1a470fa1c410d8c0d8f06c5838380d980d9b041521745111c0aab09d288468200211f114d6863947ffa14b814bc090b463da2d580bf4065056e0a26f90aec84185859047c4535a18e51ffea01b026f226e918f685f902b88297c196c14c60485a3199124cb1525fab0f67031ca18e90ffc3324026c0806c09bc89ba463da2fbc095c065619ab22a38151e21f7466b019a0654007e2039c83ab80ef807ae07d383eec66a806484a7b076883ff0cd4c3e341ff99814cd441dcecd3616f48b9a0793a13d8bdcc3e3c664a0e5e199eaca8009f00c1a470fa1c450d8c06c906c581b8009ac93a5421e0e7e87c383a680f4c0f1e427b0652c2b46331943e423c7909ec0c1a4dde8387d0e228712436301b240d940e2f07158382c16eeb2c816ed05a165b909cb072f02de90ffc331b45cd03eed19ac04f82f733318427c1488884c0ec78535a18e90ffc33044663887dd19ac0cce033401505654007e2075701df00f5c0fa70324214580ed0b2121e6d07fe197d07c68bed2168465401da20d9206d82b470fff42fc8257c4df4cbc50ea20eee03eb0ca681d96b2a007d7a1680cc2410010b78b2c4040b2c604171c8bbe0773b2e1860d2183117de0bfe04df213a9095c097a23bd0f8f03d303a68653432d942d001f2165403b1e16f48ec7595001f2132c813c64363038381c5e05d14d7f02ddd16ecb2c84715a1b240e224cd20c748c6f431c232f8faec3b9c1d340f8f657f0a6b45179e79831ca3ffd655a84c1027522ff80c00060c463da387d0e2285fa036301b24137c8d8b0370012b8e21c16f11ffe8b8e42e9017e4137c84ae02ec015d90b5023b6194d01e9994fcca6c535c29ad65300ec743e4214614d04253c0b42426216f485a00cb2031bd20168b7745e710ca8535a1ff81ffc0fff43ec81f691f6e0e6a075301de01eac07b907cf8c55d0a7c0a6e029d0c57508883178027c0c81d0a280518028b03cf90ecc879959090c84c40d620680228a33ad0cec8cee43360336c19bc0cd7068b8347c0d4806bc068f01ae8643c8401447d216f11ffc0fff421e01f11647a101844238c6ac171c85f904df212b809ac8dbe46dfa1b810dc286c606c781b240d940d8b06d701ba41bae0de606d5820a955da08c60477a237821aa8a4e123f040142de218e51ffc082b18c087dd1630c04ea44bd02f2c0bc40bca04d5a15f11b7c86e1436301b281b160dae06d5820a955da04700feea1648167e063147cb2185105843ff80f2484d802980875909bc8bef175ca1b2415147d9209b05f225ca018ea1c5e8719436301b241b7c06c810e581359135684ba04bb2a6f87ff087dc64021f720b788fff42fca46f8200218e51ffc31dc1035811453f1e8ceb433b219b019b60cd7067f0345c0d4806bc06838347809b0201b026f226e918f687c445ff8c7790830055c023e23ffd15ec857c456f82d98124c242e20308abb4c6b206b020023ff840d004514675a19d919dc866c066d8337819ae0cfe068f81a900d780ce6068f01a881a5c31a9040b21f110b788ffe07ffac6ac171c85f904df212b812cc05d811db01e6515d48aee58da225fc63163cfa0c728fff42752180815de0c7b45ab052cc431814660982060109d5047c42de218e51ffc0fff58c087dd1630c04ea45e5813001e7c87c4457b215f1632009be42fd02b7818f6883645b30242d08b808af0a330ffe0257012c8476c0799428ca55cd0b240b3e0cb80f9682002c5f80c0209be420d2b8a87ffa17e412ce26fa0c728fff42fd017e418f686003ee90a6b47ff028a8145c0a26051781e650ecc8f3e50fb81f7111f494840ab9a1c511c5c86c606cb8362c1b5c06d6080e8abb411ec88f7446f0118848fc3ff81e1e89ef18ac03ff96e9c272d7e743ff81ffeb1505034a0688457092f82002c2ec7ffc100108f88a6b42de218e51ffeafc544e58bf45088830cf589121788171c85f905d50175011368ceb433b219b019b60cfe03420343c0d7806c2068f0bc79137c84e604e7014f0148e05240485a31ed62468afb05b3051d0126e8cbb4284010984c5481ad5c54c3bc40d6c46208028e2f438ca1b180d920dbe0364233f820c04b6823e2114128e80ceb433b233bd0cd80cdb0338033f81a3e0d3e035e019e41a0e0d0e068f01a880d80069a187a02b68620030fe12170a6b4523b02d8535a16f11ffe852e09ae21505139e8bbf026e04fe45c7411f16038a479182604d70485c11f114d6853910358114128e80ceb433b233b919de866c066d833780ce00cfe068f834f80d7806790683834381a3c06a2036001ad00d3414e31223ac1301216935c582c305e8535a3ff85fa6301f58552291c6178889b4675a19d90cd80cdb066b81a900d780d1e0351081ac61081f126170226e09bc89ba42b8a6758535a18e519d686764677a19b019b60670035e034780d3405414273029797ea4100108f88a6b42de218e51ffe94b8457d811412ad80ceb433b233bd0cd80cdb0338033f80d080d0f035201af00d840d1e035101a681216852e1842015050a480c7b430102d98126e8cbb4213014201794262a14d685bc431ca3ffd0a78307942fd017e418f69f7445e5adc78200216f10c728fff44df2c1b03ee884c105e5840615b8e041a17fb8c7b8200216f10c728fff44b381760102c8aee44278325c5b8e31ee171c92e4281b0bc709d3063947ffa32bc18f685fa064b91ea8535a16f10c728fff43010180418f68b8e42fd01490153e2ff70a8304004535a18e51ffe8a471816ac0e029e8054144932297818f685fa04df22bb937d40650420c02a7809fc22fe14d685bc431ca3ffd0a7204ea46578180418f68b8e42fd204c8535a2b6860448539031ca3ffd09d48caf063da17e816ac47aa14d686394a9d8fff87ff015840f88847c4535a16f10c728fff457d8114119d686764677a19b019b60670067f0347c0d780d070687034781a6e06a2036001a681b142ff60485a14b826b886020300831ed171c85fa0292026f90a8285d8064b8aee8535a16f10c7287fe07ff03ffd148e2fe3429c8538c09d48caf03008332d171c8c97064b026f90bb02bba08008a6b431ca3ffd0a8294f4052f0249918f685fa1670026f90ca08418027f04b6900d8c7b87ff049983e243ff81e1e89ef031d2b7550ccc0ccf032421c6554d686c9036413a587ff03ffd0f2484f6103483ff85e3621f703ee2bd0c5c248a6b42de218e51ffc0fff44db01110271c04514675a19d919de866c066d819c019ae0cfe03420343c1a2e0692069581a901acc06bc03610341c1a1c0d1e034d0136040360c7b432b0be390a780caf065707d3d5f228bcb5e4d0ffe02f3215703e243ff80f888400423e229ad0b78af7557be01505148e090b45b3024dd084c0986426221420178e32ee08008a6b431ca296c0cb82f2044278986823e229ad1ffc2e6403cca13e45ec805414fa7a7d5c13748a5f05df012b8096c890b500badcc8200211f114d685bc4290014d8148e090b45b3024dd5ea60cbb42be21790109c0b8e500190188200216f10c728ffe05ff81964171c850a100183cf9102c853004670bae43b3432ed0b1815f20b78863947ffab849088804514675a19d919de866c066d819c019fc0d17035201af00d840d1e034d0136040360c7b578f07dd10bc20bbf02f003ff85e4aadc70f89047c4535a52e15e40207e0a830639465d057c82de22e98175426ee08008a6b42de218e51ffeaead4a9f0524c5c202e1244db0111008a28ceb433b233bd0cd80cdb03380335c19fc068406878345c0d240d2b035201af01a0e0d0e068f01a6809b014e3100d831ed5ddc85e20fc7a261d0988a00d029b01890084c285a14d685bc431ca3ff80f88aee24290815053e9e865c065d017842be4100108f88a6b42de218e51ffe84f917588bb2d0a6c0a5f032e032e83e9e84de4fab826e9121685e1025b21060124c8adf0af3047c4535a16f11ffc054142900291c12168b66049babae40ecc88ce080c2800c40e685e105ff857c90eb21b240db00de6157685488535a189014b6142a1ffc0a5702980816c79f418e51ffc0fff57288b8405c2489b602220114519d686764677233bd0cd80cdb066f019c019ae0cfe03420345c0d240d2b06b301af01a3c0d6f035d01a6809b014e3100d831ed0cac2e58079f214c00f88863a47ff0b9900f32ae7a03b3287590d9206d806f301c6455da21290c912e78459794eb823e229ad5cd4054145238242d16cc093744670406140061f74461b03118319429ad0c728536065b07d5c186c18ca08008a6b431ca14840a829f4f44dd21970196c04b202f322aec40b429ad0c480a5b0285218c90a8289fa09f3097a5c9d066606678648831ca3ff81ffeae0817080b849088804514675a19d919de866c066d819c019fc0d0f068b81a481a5606a4035e01b081a3c069a026c0538c40360c7b43e22100108f88a6b42de218e55c44098644c3a213c178e057c45b3032e812168a470a830400423e229ad0b788624052d81505148e05210485a13e416cc0a16465da1098178e7be21ffc2dd51e1f063a43330333c0c908719436481b20274a82be0c748ffe09c703c3d5baa8cc702a202a3c0ccc0ccf0324238bd0e30871943630363c0d920da706cf8373c0d900ffe022824d6019d68cee4268a19b019bc0cd7035e033e80d742de103b32b748257ca182030484f182002b7742030841827f50400421302cacca049bc0635456987ffc11605b8231ee25f015061ffc2dbd1475079287ff01648167e148447cb2524ca75c3e590c748b3e0a4e052b0324418e5195e06580af905bc42f082f2c268429ad1ffe8b56052509268535a16f11ffc0fff44e581f1115f62068168dab6410944094604a3812900a700a77053d85f452ad80766467f233fd0d00868143360336c19bc0670067581a500d38069006930346c113c951804d7861710fb889cf55c80211c0ab2097f0260ab9b8535a18e508a08ceb433b233b919de866c066d833780ce00cfe03420343c1a2e0d1f035e0341c1a3c06a20359034ec0d3409af169d8b54c590c847c4535a3ffd5ab0853602970242d16ac092656b3813a10c021f7442fc204b82de23ffd5abe0aee42fc02e39179605e21597040042de23ffd153e041905c7213055c0413a5572013f10f72a2bbc565c100108f88a6b42de218e51ffe888709caa242d0ab2052e1513a13a5572004c102130180815969f74449ba31ed174c057809f20ae78200211f114d6863947ffa29b8544e84e955c8018080c020c7b4fba217e05a52888709caab170485c100108f8863947ffa7b9515dc857805ab032681216ace4049ba1098141e262a08f88a6b431ca3ffd598004504675a19d919de866c066d819c019fc0684068b8347c0d2406bc0683834a81a6e06a2036001a68135e2cd9429f029b80a742a274274a25e80c040601063da7dd10bf02ce00485a126014d68ffe1674a1b181b7c271104d5a1e6508780a2b0ecd089606c583678274a044a56c1097b026608c143e6c17661ffe888705ab02bb9124c865045532c2c823e229ad0c728ffe1651a2ff809d284e8452b814b80a580a5e04bd0242d1e7c8c7b42480b0680f32852604b78a461134e93a5503d8dbe8535a3ff8112c09460252014e02fa28766467f233fd0d02866c066d819c019d60690068d82279135e185c44e7a211c12f4043c15b0226ad08928dbe43630d9e823e229ad0c728fff4228233ad0cec8cef43360336c0ce00cfe03420345c1a3e0692035e0341c1a540d37035101b000d3409af16368b1fc121688871641831ed14bc060209d30ffe160d01e650a4cb16e14d68639431d214b8139e84e944bd0180818f686490324238bd0e3286c60364836f80d9013a513570400423e229ad0c728ffe07ffa195818f6abe9160d01e6558b6888709caa242d0a5c09cf421318fc823e229ad0c72ac50429b0327c193c0a4a04e7a13a5588e242e14d6863956150b1190a5c054144e7a13a5192e060157e10400423e229ad1ffc0fff54e70242d1e7c8b56049322bb908322b805616019410a7214e304e7a1f7109821f7442a8825bc1f2ca3b6059f157382de22eb8a08c11f114d6863945f783258182c8541470fa1c410a5c06c606c78242d1b8c0d9b06e5aa3c823e229ad0b78863947ffa2918580c29ce0485a13e8110e0b5615e9a24990c9805f8022e02e393d72860156ff04004535a16f10c728fff429701505139e84e9464b0325c0c9406010fba2afc1272a897f0213013e8126e89ff42bc12c9820023ffd15d68aee42bc07cd9084c24de08f88a6b47ff01480151405420294014980f32abb3060b22fbc0bf804e115e421b181b7c2bd30485a14b8139e897a134f047c47ffa23ec110e0b560a6e8a738124c8aee427d01170ec8c11f111f48a6b45bd23ffd1b5c06e9037603838123e85d1424c02ef855d6890b4fba225e816ac06181513a14e4328411f111f48ffe07ffa387d0e2286c603648362c1b5c0daa048fa1260539c090b479f2221c16ac09264457011600ecc901d046f08ef879f213e815948acb4fba21648174e0baa0ff8827fc2ae61e660b788fff42a802a7c57009ea5171d0fff4675a19d90cd80cdb069f01a8815b40aea44439548919d9018823e229ad0b78863947ffa114119d6867643360336c19fc0d17068f81af00d4409af09f1013a509d08a6e029702978097c097b0922a242d18f68b8e4f9b02d58174c2bba14d6863a47ff0265c51d4079244f30a9ac553e2b3242e9012e40bf804d446df236fd0dc086c606c781b241b8c06e90376038bc1b960711026d081ac182c89c644e3a81a017fc05420293014a408841f7444fb019210cbc0a1f079f214b0098011da113d0401447d22de90c748ffe156f8a9600ecc89ab5035836f91b7e86e04370a1b181b1e06c903650362c1b4c0dae06e301ba40dd80ddf0707038581c5e0d9b06e5837980e220dab026d0174555da2aff4302019210a520bfa08c92152109c89b5b425c01250090c082a4477a11c0535418e9182c860c45fd019210c748ffe03e22abb90a640534065f82f590abc0568055f8239847b4abac2a4423e91294a9c211f48a6b47ff014a00a4c091f43cca27d8093029b9079f214494e7429ad0b788b7a47ff01288128c04a402a0014e014ee17d143b3233f919fe86804340a1a090cd80cdb066f019c00ce409ab5035833ac1afe069006af8346c1afc0dbe437021b85135e06c6036481b281b160e0e071781c441b5605d145df02e3955608bfe09d30401431ca18e91ffc0c1645f782fe80c908656063da7ba01f2c8b3f108da23dd30b888c731fb0a6b44bd0aa510a7017d1467fa1a0519b6067003480346c8d7c23e90c748ffe152c01d9954f084b902fe0a66d09ac8a8a02a1014a00a520dbe43702a8990d8c06c906d7036dc1c5e0711048fa1921182c88de033004a18535a3ff8533e206b545308fa431d212800cc429aa094c247e08028b7a436401c2151d4100516f4863a454581998199e299b0324238bd0e3286c60364836f80d90070804d5a13590ba284c94d092a38452b881ac547a09ab46df21b810d8c06c90388811f11ffc07c44228233ad0cd80cfe068b8347c135e04e945ff0305917f41bdb424809a0c485c25e9513c136809206d6e105484c90ba30a6b47ff03ffd537085280293014a40f328a2b1034829ad1ffc29ed44bd0a8481e7c852c14d084508200a2de91ffe8adb044b02e3c097205fc026b236f91b7e86c606c7836ec1b8c0d9b06e58265909b408173fcb08fa431d23ff8533e85d2025c817f009ac8dbe46dfa1b810d8c0d8f0364836b81b8c06e90376038bc1b960711048fa136813ec0648460b21260138e865e022101f110a2084514233033ad4c82866c4d7708fa431d23ff813568dbe437021b180d920dae037481bb01c1c0e2f03888247d13ec0648424c0a7510bf80c16432f01f11143e29ce1e7d0b7a47ff0174553720f3e43e2211f11ffe84504675a19d919de866c066d819c019fc0d17068f81af00d44069a06c50242d135e28fe44438538d4ae4316c50fc23e914d68ffe14d1a289c1456299b079f21e65533e096f0c79a26ad5230892706df236fd0d8c0d8f06e30372c86843ff853141f12236433ae29c6150616f484c804c78a6442e8c12e40bf804d646df236fd0d8c0d8f06e30372c09b4271a08028e0e4384a1b181b2e0dbe06cb1815823e229ad0b78863947ff03ffd15f620680228233ad0cec8cef43360336c0ce00cfe06878345c1a3e06bc035101b000d340d8a04d78a5285298090b42480221c52b80f3e548c225e8139e84e8429b014e414bc06010a7a031ed171c85f8032822eb8577429ad0c7287fe07ff03ffd0a5828fe4274a273d195e0ccb464b0325c0c02097f0f9b0aee8535a14b9341c100508f888fa4535a3ff829c628fe079f2a4a512f409ab548c236f91b7e86e0424801b181b1e06c90485a362c1b8c0dcb06f3014b809b405484274a249c0c0204e244c5212e0c7ec11f114d685bc431ca3ffd139e84e8429b014b814bc06010485a31ed171c94f402fc0309c328423e916f4863a44d5a36f91b7e86e043630363c0d920dae06e301bb01c1c0e2f06f30247d09b405484db1a127017f405fc0288a192118b6174614d6863947ffa14b009d2854144e7a18080c02097f063da4e543e6c0c9f064f0aee8595823580c4c21b808ed0b2f32e1063a47ff0a37919ac06660667839a81d4c0f5607cf819213cb61c66080288fa4535a2de90c748ffe07ffa2b6c112c288d1385a12301234091b03a803a991034081e04870122415fc1c160fcaa1b240dec06f806fb01c205030a79e042f810f01cfc84a414482387d0e20871243630363c0d94070107178366c1b960dff07058222c514405485386a299c0972064842e8a1814513012ba45bb215782db418e90a840529032422de9112c04480ecb22e3c512e85923f9f0fff456d82ddd16ec8b5e45b38155089042de90c18a80318350401447d23ff809440a8705450a1ed10fe0440022081238123c0e6a45bd22bf832789f95537a26cf8200211f111f48a6b45bd218e91ffc08961400a217c503086c9036701b400db00dba037301ba00e220719140f01cd00ea40ea6077781ea81eac07b807cf03e7c4d26a71206df236fd0ecc86c606c78219808600e0e070b01c28102c8cd7466d219b90f88866c066d833781a0c0d0a03400a0d40ba29d964302824e808908c16425426d0117f4049003242242d18b604680c7e2296879f4100508f888fa431d23ff81ffe8adb044b012e40bf80c1644e521818124e088b43242247d107e049802ef2242d187e0620412108fa44a70a03c502c891a057f1f95837001c20c16c23e90c74a0af436481b602b468a3f4fc10b7a43a8882bd4d2686c906df21c440d8c0afe060d218311c1c05fc030285d187ff09fb9168e0732074f81d441dd607a803db03e7d129e0ecb457f079690d920e0a0aaca164835e07f161ffc27e943a801ea43cd63e7a11f4863a47ff09f35147e074807ab212213f046ea03d942de915fc1e5a436481b380dcc07110dada18310bf8060502e8a38390e1286c606cb836f81b2c13a54d270ffe13e409f150e821e6b1ddf0ffe0229079ac3a94100511f48ffe07ffa2b6c112c2798475322068103c090e024482bf83f2a86c9037001c20305aa79e022409ea10d8c1d9642fe030690e20a50246c78366c445c3ffd15b6089606cd037281c3e088b1386a3069137e9bf21b3c8d9f43630363c1c3e0718328508fa538909d7d12740401447d229ad16f48ffe044b079690d9206d0036c01b981c0c0711038c838ec3f2a95a3048fa2be80e6807aa03dc01d99124e04484423813180852085a1349a36f90d8c0e0e070b09da90bf8276802e8a2dac368c07dc428c2760860b2276827242de90c748bfa02fe064a80c9085d1462d0bd685959fab87ff079ac0f5408fa4535a18e50c748ffe07ffa2b6c112c07d807db01d990f889e5a457d81b240d9c06d8037301ba00e220719138fa36f91b7e86c606c781ba40dd81d964385012e40bf80c1644e521818124e0648448fa222d0c92049c055581779184c0c3f061b818801f2c87dc44fb01e65165e05180fef8535d1e7c8cf750dc219b00c4806bc18f70b7a5349a4e951b2c8d97038489c40134e898e02e8a17f0182c89d7138d094a4a0f096f23bd0b7a425c81348abac7de10bf8272a080288fa47ff09b9510fe0440022081238123c0e6a52ada1b240dc007080c16a2de915fc26f40fbc2174509a40605098109df825c817f0138e92cb183505bc431ca189018960c7b46138b8e935329abc4d6ea1cb534587099371241893cb6379a11f4863a47ff09b5d169c0b4f07cfa796915fc06c9070505ba935329abc3cb493a54364836594d6e8d970e1306c90302936086150c7b8535a33fd2acc8cdb0537a1028535a289c14569af61ffe8442044326318200211f110f6113a4408872a0f389c0e0f4505bc467381ab82b3810a20e222688430282638182c91de45fd0138504bc18e91b7c86e0436301b241b9c0e0e071781c4534e418e9415e86c9037401c440e32269346df21b181c1c2688430282638182c8bfa0829a825d0c908a66427f040144d5a1359305a84c6025c01c2510548d971b2d066c035e14e38373037980e22071941e304b8105504680c7e299e8228411a0c7e429ad0b6204680c7e2297c94d433ad0cd81a124858211812162674820c0926831d2225843ac86c903680371c0dd00de6070301c64440e04d902a4299810c7c0606109a248d942f004c60891063a432428480194c20000c710ceb433b233b90cd80cdb066f01a900d440d3b1326086210ab00b2a057b22efc2b3416f11ffe8a9f057527b94174c1d3345970ace8443823b9092215d20800847c4675a33b90cd80cde066b833f819f408164f7a090b85ff816c02be42bf83e348a760b5016e608008a6b47ff0205930b88cd7466d2337d0930094603360336c0ce00ceb034301a501a140d270228213c813cc04f40537829d814f4252b1303897d01cd40ea603bc03d580f720f9f03c923c3d4bc68ffe128381d9908d018fc0f8908fa45bd218e917d60bee0323032381cde0eab03c4a80e91c3e871043630363c1b5c0dcb048fa14a0b59c97804ba6859212f5a1f051ece85a20c7e211a07634942c0f640f2b47d783adc1cf60f1752f10796cf81c2dbc3296568e08028b7a4256025681c8e074203b803bb81db6876c49da8269d25167c0e08028b7a52e322a6815360e5b074b83d281ede07c14de72253c377a3b1a4b7a07c847c3894100f4c0f1e474d039783e163c2a4b2a07b20795a3ebc1d6e0e7b078ba9685129e15a3476b236b91b5e86d843630363c0d920dbe06ed01ba831f88466046781e8913161fdf44d3a25bc4fb47ca90d9206ea06ed841281dac98fc42330233c0f449c0e04fb1fdf857f0942833080401447d296111156091a074523a1d3b721f9545bb21b2416be0daa129e093792bf239581e34906246f321b2514ec100511f48b7a52b8211040e4c8e4a4d98a7e55237206c90384038ac4ace31be205286c90364095900f009db9082082dd937d61d7a4a6e155a0d8385d188208957531f8846604678956909f495421d76a54531f91f6f0c75046812a28951943aca000046d01b2418de878143152130871587d7118de863842e9018780c580c2604b5827fc3cb43aed3e0686c9037001c201c5621d60637a7c6011b43afe080288fa4455011e408d039fa0c748e1f438821c490d8c0d8f0365038bc1bfe0de7070588b24324423e916f4863a47ff02e78173e0c1f0308032281916073c03ad03edd1e5487e4478b218d943e687144715a1b180d920dae06f30247d2b46052802a423e3d0a6007a1446798fc8c92a2a1c1514094e375108fa4253043b0fe24253c377a3b1e1c3e871043630363c3b2c8dcb02fe13a282de217500bb013460ffc0ffe03f081f880e70073903ab03ab80ef80f5b03d701ef01ef40fa607d383ee81f7607da47e3291b909e405460543081a02fb493764676205a13d41e5208008a6b43ff03ffd13d609ee03ca21e2946760444040b220ac2910a11b4675a19d90cd80cdb067f01a100d4806bc0683834780d4417d11256a15483e6c8419020d03e69177c0601108ea1b240db00e0a12598403d148e140f137d08fa42de2126026b8891f45e5a04a8535a16f10c728fff52400925c201e8a47125002bb9137c8b5604b3a49b82de218e51ffe85f902fd02e3918f6855c0300057c8200a29ad0ffc052e0c7e2119808d008da03b421e81087808f646d3a1b590d8c0d9706c581ba40dd80e2e0415255cc131e729a0c728fff42d8816c0201e8c7b45ab20a88535a16f10c728fff430102efc18f68b8e42fc01490175426fa08008a6b43ff03ffd45ae079444f304d6040d0233b040b220ac110c17da119e091350944094f0ad1a1da11b5c86d8436d21b180d920d97038a038d80c708c6f515f83e69164e60124886a11b4677233780d68056102de21ff80be08b7b0be323af0a442846d19d686764677219b019b60cde067f01a100d4806bc06730341c1a1c06a20354033e80d5817d111d808fb12154412926c887ea0b7887fe07ffa16203f5607684825210f00d9220400703038280e3223b80807a8fe848220f9a42d5022e829ba20170585220d9175e25aa0ffc24074257020d9115c045c047ba3cd90dac8c3e28ed0b7a431d28ed809ac86384637a36f90c380c3b0363019211c1c06280ba304004535a18e51ffe9f36420c815700c020af642be215b80b60092645250c7b87ff016204798059951f0811d147b6858a02c487cd90c0215f208f88a6b4457886781216852e31f905bc43ff020d908e884ae02c50162411ac23b602be21e810c02157305c7212d079b416f10ffc0fff42a902c9c0ed0904a421e01b2440800e06070508ee0201e85aa045d05374402e0aee4c2688368535a14b91b941c510e2c86c603650362c0dc2710e155e7afa14d68a7b05370114519d686764677219b019b60cde067f01a101a2e0d1f0683834b811f48a6b43ff01f19469a07684825210f00d92204003670371c0dcc0e06070501c6409b421fa11b90403d0920091f51bf214481e6ca36307cd230f808c80638447ba38b91b2e1b5a0c7487fe03d02146511bc14dd100003e690c708c6f430e018a8324423e90ffc04980c7e2247d08cc08da1024280000f4086d44637a363c0c5414d53e19047c43ff03cd90a32a35a03c52805c121688da31f9047c47ffa2b6c112c09b604b781498135e04e244e7a222d141e049041e504014535a1ff8144e0a2b03d023cd92ae68714438b21b180d940d8b0370820a9274a098f135722ec46670cd74337219b019bc0ceb034004d1c2fa27dc214d687fe07ffa20ac110c230143e32846d19d686764677a19b019b60670067f01a101a2e0d1f069f01a900d7806c206730341c1a3c0d37035101b000d3417d1116b08c142890078a44d784fc514ae0536029c814b80a90900f4293053d01e6c845c124d0a6b45370266c292246be08028a6b43ff08bc1145c0a261167a1da10f408714471721b181b2e0d8b036b020a908e042660b7884d04268a12f891bc1001094415a349ca836b90db086da4228a1b180d920d970675a19d90e280708071b019b019b60cd7067308af040b4272d153c1bc51bcc86c60364838381c5e0e2b45790a6b43ff02898145407a04ab98f36831d23ffd15b60a67065f018a00a9085b9508e814a05af418e90c381b08423b0b7a431d21ff81ffe86384637a8ac00c90862802e8a84740c3c8ab20ffc0fff430e030e81f348f3642a901178096020da14d6a2a244a305f4530b8882a2fb4229d436481b602b468a4e16f486c8037001c201c5613a5026b226ad0c708bba3eeb0b7a431d21ff81ffe8adb036c01b981bcc07000703038280e32226d1103815210a40223303c5214a40a50224403242414d0c708c6f45b5018a00b728b5e510c830ec161c076842e8a10f011ee8e0e43630da7847d229ad0c7487fe07ffa87e80ed0a24210132192116be05b4048fa12400a540548452b814c00f40a25003c52279c088804514675a19b019fc06840b44900f912207ff91c1c870943630365c1b7c0d9609d2826ad098c09d635eb0714511c071683ff0299c0c5205484637a148044660714438b21e290d8c06ca06c5838380dc2720208008a6b431ca18e90ffc0fff44f38111008a28ceb433b219b019b60cd7068b81af01a3c0816426c026e9403604b2063da3cd90cac0a4f0c91047c431d21ff80a5205260ff2219211e6c849805b5061700b7285a80df10242d19fc866c0675a11b85330299d098465c07cd410011ffe869c469da19b019bc0cd7067702059110c846e406680da11f4a1de0c7507fe07ff0521c43a81f6a08028b7a431d23ff8183e0610039e01d681f6e876a43f2218d9129e05a2038b280013fe286ca0215013180dc226ae16ee8b764f45a299814ce406a159c856642ac1f2f83640872d057c3ff819ac06690fb91f950306230690c0a060609ae9b3c881d040190e422f5cfed410010b788fff4567215990aa01f8c440b2179019ae866e4336033780d720d7b0a7186348535a33e90cfc8cde0339033b81aee0450453f8c66823b210a119ee866c19cf08ce0949211b83572357d0d60866c066f019c819ee06800338811d911dc8400423e211a008d4090b4457881685f785d9823e229ad1214076042521ee185bd22bf80c188c1a42b6218149974566d423697d1494a8ceb8200211f10b78887b039d0522508dc100511f4889610bd811211054893b427d04014214810b047b423e91ffe8adb0243024ec127e088f109e8858d0d8c0da7037701bc41bfc0e07023ca15210b728b5e508c0119052b4100516f48fff456d8362c1bf40e0e038e020a90b020cc6509f21b511b548d8f0364837ec1bfe070c06f3038280e22054842dca305916bc88c710a2a1768176c2c3e16f48fff456d817450bfc85ea02701236903284018200a37391b9e86c606c78369c1b1c08f64db2047986e381ba01bcc071142510e0642470401423ca23dd0854239a1ffe8444411d0a4f0a910606053388255182c927d0a9105b6404d063846530548847d28099127c16da16f4870833170a6b444f229f8227441290d9206d8037301ba01bcc0e06070501c440e321f135082029983fee05485078a1814131c0c16427009de847d28404f89c1a5850bc2998127c093b02a4280993ed084e03d5308f64ffb8369d1b5686c603650362c0dc282b231f8242e16f4a0550ba30400423e23ffd0b2420c11059a16780b440aaf10690829d114c08a7022a03ad91d368a9e02b221a711a74866c066d81aa80d7806a8058da538c0b0886303d410400423e218e51ffe887e072fa2a780ac8869c469d219b019b606a4035e01a880af49ee54161047c47ff03ffd0e50074603d521200200c859e033603d390d380aaf054f056487ff01cd00ea4829e0b6031ee0d9006e003840100530662dea131c60be414c135a0bf42bba4124818e080288fa46df21b850d8c06ca06c5836ac3fba88f7446f811c49824195817fe13f8404d0de63d6b059629d70606053384f0830a0c7b866ba81e033743e5929ba1e66410a97d1467f21a010cd80cde0675819b827b2227a113e938e4675a49f09ecc33f903a41b8522a623de148e0cbb45b3090b83630d8b83572357d0cd80cde067581a002fa2227e0ffc0bdf4fb29f748a9f21ac12aaa86720338a06387ff03ffd15f61f121ffe955544439565847b2107023cc100108640434102d0a6b467581a38113e8a7709bd06240a150a6b467581a38113e8a771375063a42fe012e4182c86060324214a40a9084ec23770b56054f8aee85ad081082be423e911ec88f74233024ac126e8b5f0b730afe21310dae436c21b180d920dbe0bdf904a85bd218e917d605f6182d1ffe4ff8a11c5000423e91c1c87084ffba80710d8c06c9046f810e81b4e06d8048fa118447bc23e90c7486d8070501c640b72864845ad8433d14cc247e4028100614d68fff4292017e826f429ad1ffe8a47323d07094ffba365c08e20d96105505f9096f89bb8535a3ffd13ce04440fc7a11450a420ceb427ca19b034943ffd0bf2096713770e2e4f611ff185bd218e918de8638462b018a436ce17461c1c870943630365c1b4e0d963fbb0401438a21c591c5c86c603650365c1b1606e1036b020a9087440e21116271e11f4863a448fa414d0b5c7c3613160530143d04014f7b040e447b410011ffe9f8c45ed854f90d608672033882059110c7c0216741d3a16746bba08f88cd74337219b019bc0cf70340023b908b0242e16741f2a080286c8037001c20207460b60b7886394675a19d919dc866c066d833780d5c06bc036001ae8171c94e30a75a30ac174c0c664f741f7982d08e7e8200211f13f36044e4675a33b90cd80cde066b833f819f40816423b223b908d008af1217040047ffa221830b8881642341c0b831d21c440e32060c460d21818a7bc29ad0b789f481fff0a6b42de218e51ffe9eb305c722a7c159c869c434f25f610cd80670053f81af01aec0c6a431a2309c188e31ee16f486e003841eea84c705d182de23ff80fb00fb6171d185c08a306e60374037980e321f6842a10299cc2bc18e909e09ebf0a91136d1acf063a46f301c440e320548460b2293cdb2c194832442de90e100e2b02e8a3158637c29ad1ffe89e70222017e408a28ceb4fa006768535a16f11ffc0fff43ec03ed81e1e89e702220555408a28b8e4675a19d90bf2066c066d8345c1a3c04d83d490afe0f8ca1b240d900df626d9040042de23ffd19ae06ae040b22a985c7416f11ffe8a9f02b101564f94c7c0c22747acc5c743ff8324a1f721ffc0778457f127b8d2406a6134d492f91c570ffe07b783e7d1f5e8afe330906c907051f0785bd2262c18ae1829134f1ee518f708fa431d2247d3de69053424b018f80b6c16e615fc1e5a4edc81b2416ec8b774814a2998f45c110830b884983de705bc45c721ab90cd8774a0bf00b5615dd049839b30d8b10550d0f06959c7f843788f6865d8c7b845784748373037980e22105345fd014a409c88c164276054882e8a26384d3c3ffd0b520c2f0ca1063947ffa2ba90c9c15d208f8863943ff03ff80a340a36051b814701474072a074781db81dbe0f4607a381ea00f548f5703d603d6d1ebc0f5f047f0120018ec0c77066b079e80ec0894f057f1ea286cb821bc0dac23da0a526d961ffe888602a80113920aa2b2e1a1c0d2a3ba10526061d0152114cc414e08008fff435721ac10cd80672034e019c4159c8550102d0606182d05bc42be22efc94d413044e7c3ffd0888137a09f005a13d2b05bc434e21a790cd806700357035d82a7c0c6a431a230ac94a47a2447d4198880d410050a4c0464023ca23dd21aa842a025e082a8867a2da894ec4129208886c9070502ddd3cf82dda11f492be487501b2416ee8b764814a128016d4433e3cee3d2e292653b208d45abe1ffe8afb0f152164809f00a6b4f2b2279813ce078c43c1279a939a4568e15fc1e6705938f4e847d22cac0f62994b0edc82dd916ee8b5a048fa128016d410cf436481b200dc072061c0e9c141c171e4805959e518705040a50b682dda14d687fe07ff0114119de8670034d0362819961506080084014535a289c14560518079d23cb90f629573422821c510e2c8ceb436301b280cd80d8b03708335c1a3e1e0a040b2211c105484ba04d3a25e8131609cf0f1904014535a72481e9c9dfc453d0289c14560518079d23cb90f6298eb027c055cd0e288716436301b281b1606e106fb8782808a08ceb433604019108e082a457f04e94155415b208028fff4415822181054845144c7819d9134e8cdb0257025bc1a3c09ba0f0504f80200276640f6298eb0dde8774508040afe0ef3023b908b41d1e079721e09187c05260edc818e116ec8b7742d61bd58535a16f10cf88cfa466d833781a540d6f06770114113cc09e703c621e09382c1c4b0797211680a0098f413fd0ceb089d1dcf3b69096b13ff08fa4535a2bf83842866c0beba279813ce078c43c12652c3a5c85420294014a4123e9db905bb22da8251488d604c58f3a8705a6bf8219486ca03891b078535a11d919ee8cfa43360337819ce06a406a581aa8200c8cee057f8114113cc0afe055d010a13b388b5f05bb22c6d1c1486222adb05bc42be22f1c94d4732c08ec9d8d11dd0b7a46e7038380ba28605368305bc4553a1760175c27fe14d69d11427e02ce83afc0460433ca336c0cec0afe02282759913cc15a34ca5878c8535a3ffd110c0afe0eb32568d1b5c994b036301e311c3e09e60228a183119d68bfe03360347c274c33ad19dc866c066f01ab81a76734614d69d5a0230219e519b6067602282279813ce078c43c121498e974100114d685bc43ff03ff81ffe84020443010643a3c044e43c1233ad0cec8cee4293074b80cd80cdb066f01e311a1e0d1f03510356c1ad606ba04f302d5c139e84e9457722f1c17ec8bab05d30319d24cc050813150ffe07ffa1a881ab60b570ae9063a4e0b0152114cc0a6709a302ddd1c0e8e0b436301b281c5e0712032422fe860d430d86354100114d68fff44f38111008a28ceb433b219b019b61006468f010604dd43cb908b41c214336033ac0d721cd7057f02ce8e82c1bb10d8c36fa261a432a08008a6b42282279813ce0a7f03c1211a8102c8cda466fa19c519b606700339035281aac0d6e06a701ac015fe05bc4e75215700b180b8e430b0c668e7022ef818940b1a45af82dd91c1690ca4365017f08fd416f10ffc0c0705c7215f10c2c0b1718cd0528123f046a102d15a34535a114113cc078c457f194b82de23ffd2a7c05664567215608f0c29ad0b788ffe067ba19f119f4866c066d8337819ce0d0f06958352c0d540d2a03510356c1ad60cee057f82d5c15fc0b3a02282279813ce04f40e5283cb9393a10064e49811a815740428458da2f284c3c27d850f429ad13cc09e703c621e0932961c160ad19c4b820021ff81ffe8886022d0140113fc8616020d02fd8577411a4e35c29ad388484f204f30279c09e80a7a03c621e0938fa95a346d721b610d8c06c906df01b200e1013a5305b04c40a15153e159d0afe0e0b071a130269c20467ba19f10cd80cdb0695834a838d40f2e4293015210a600f3a446b0189850b422dc185c1402080087fe07ffa712c1e5c88b70477219f119b60d0e069501a881ad6050044ff23098185c061903d8a25ad17ec06384443010681c568aee4364816a01c142dde0a4c096f02a422998205286c9036401b80274a135a15fc04504675a33b90cd80cde067d013e014d6863a4e122289c14560518079d23cb90f6298130dde855cd1c5686c9070501c4420528b7645bba18310a620660219f04764477222d808d4401a14d69813428c0535c08ec8f2e446b014981e7485300a9106f146f3a1b180d940e0e071781c48ca1411a0485c262c0a6063ce32e063b619ae936508ed040145bd2152415340a9b039601d281d2e077107a383db81ede1bac379d063a4abb815a50df28df6436301b241c5e0e0a0388840a516ec8b77460d22da897fc3ffd15f63d9e16be58ba1ffe8b560577224990aa00a9f022c04b6827084d687ffa221c08b009264683a336c0cec113a11f4863a46d7038bc123e85340c91063a438a238ad0d8c06c907178379886bc18e92aee0569437ca37d91bee86c6036481b281c5e0e0a0814a1c5816ee8b76431c2194891642a1c1514094b04a706ea10a92072c072d81d281d2e077107a383d281edc0f6f0dd6055dccb24164816760f6a4cb80f67823e218e536f88b4702d2016981ccc0750077501ea41ed607d003ea0568d0db086c9038401680372407864dc7a2be8cb246ded32c88b6e36a90a6b42de22de91ffe89e702220114519d6867643360336c0d5c06a20575a2fbc0bf20b8e45df06dd02e8c2bf8d73c2de92b4686d8436481c200ba285fc36e715a3431d236b90db486c606cb8387c0e280e36060b218e118de865e061b864887c3994c83030648820e082a86cd8372cdadc1005098c1af709dd0fff459702a78565410051ffe8adb044b01391138c883e11170b7a46d7236bd0db486c606c78365c1c3e0714071d038d818de9b4605e70c16831d2182017f4064843140cc684c704f18200a132809e2885a17ad0b7a431d23ffd15b605d1470721b181c2e071402ff2194431c42de90c749b160d90055680c188c1a42e8a2fe81c1c8708436301b240e2807190637a197832442de91c3e871043630363c1c1c0dcb02e8a1389176e13920c749b07470fa1c410e2286c606c781b241c5e0dcb07158139118de8bfa0314064885bd218e90c188c1a430202f3817f40c6f4cc9864885bd238291c1686c90365038ac0e246bca085226ae098c0401441524dfcc0a418e10bb4306a32e03e1e32e63d3e08a4071e03a083a3c1d2c0e9a4cb8074e8200a23e90b4019840d43a12380818040e023e229ad16f4863a47ff03ffd15b60e5e457d86aa5171e1a2f0306230690c080bcf02f402f380c0a0bef0637a1c990e288e2a438b227980d8c0d8f0365011411c1c0e2f06f581b841bee06764c9d819210ad28cdb072521924134e854e02ab234780d440d5b0222012b80b040aee44df212485abc2de9353087144715a1c590d8c06c90365037b81c1c071106fb8174518348bb602b4a16202b042de90c7486384637a6a440c189a6318350b7a470fa1c45332206c60364837b81c1c0df60d3785d18200a23e916f49a1a4455022ac08ac091a040d0207834901a6a470fa1c45332206c60364837b81c1c0df60715817450c708c6f42ee030dc0ad299ad4314856085bd218e90c188c1a4d30018e118de85da0328819789d4c2de90c748fff456d81c511c548e2b43630363c0d920e0e070d838bc1bf60dff07050174532540bf702ed02ed8181e8b0f0330197185bd22e3c345e060c460d21810179e0bce0637a1c511c548e2b43630363c0d9206fe0380838381c5e070c070501644327605b609e685b885bd218e91ffe8adb070fa1c410e2286c606c781b241c5e0deb06fb038ac0c708c6f4314017a40c908569430e0556847d22de90c749964451f81900190e19dc4cfca67fd1c3e8711438921b180d9206ca0380837d81c560e0b031c231bd0bd20c5602b4a16d8161616e216f4860c460d22f38337c999218df040145bd23ffd15b61991030623069337c86c606df037280df20e17038a018e10bb405fe42e8a4e101c1e870946c78365c0e1c0d960607a20a9274a04c61357040145bd23ffd15b619ad030623069337c86c606e5037a80df20e17038a066210c708c6f42ed02f380bfc85d149c20383d0aac0d8f02b6215a51bde0857058f856085bd2362c1c1c13a50cda017450bb40bb6031c266bc2b642de9179e0bce056ba31bd1bee86ca0e2d0b7a47ffa2b6c1c3e87104388a1c490d8c0d8f036481b280e020e0e06ff837d81c560e0b05af018e118de85b842db23158163e13aa0ba30d8b274b0e2f4363071485bd2387d0e2286c60364838381c5605d1461d863887ffa2b6c1bfc0e0732e30b7a4aaca381d1c148e0b436301b240d940e0e071581c480c708c6f4306230690bb40bce0ba319700f4d14bb0a090b5e0b710a6b47ffa2bec325a8a76053d0656908d0046a31d1187442002625c23e4568d1b5c86c6070f81c500c74860c431c231bd0cbc530e08f88a6b4537829d814f40476467ba19f10cd80cdb067f01a101a0e18fc2fe30e9a2b470dae436c21b690d8c06c906cb8387c0e100e360306264a860d429ad09e80a2e2d5f17d219f5130209e10b7a431d255680ba2860c460d21810a7bc100108f88a6b4234011a831d08a47312718040ab306018bf2c2de90c748606030284e40324429ad31a88a7e0537829d814f4191b290905aa045d0926829305488c8ca168077f4645d0b403ada080098f70c76a642d086008660c09863a1102c8cda466d83428c7fc11f108ec8cf7433e219b019b60cfe03420341c2ec218130485a63f0c7dc16803f24211c415416c449bc16803e4417585fb43ffd15f6113a08d0046a0c7498ed85d7861a8293025bc0a908de6436481b804d3c168016741f3a0f628b3b1e9d18130200211f131b608164433022d811dc8cf7433e219b019b60cfe068397f1823e2335d0cdc866c066f034180d005fc60800847c447d229ad290884a40c09816801f5e07b2075b839ec1d6c0efe059d01f393134885f021802198102c8cd7466d219b90cd80cdb066f033ac19ee0d06068501a001af618a50c50211a011ac090b43d1212402ec294dd02900291c0f388f1744b79847823e229ad1ffe853a0bb0989c823e23ffd11d684590485a6260c1f43ffd30248afb0f9104680235061703116090b467f21a010cd80cde067b819b82e3223ba08008a6b42de21ff81ffe85aa022c86131299c08ee4336019f119ae0d3e066d820592f760ce6068381a880d500d6b02a91868823b233dd19f4866c066f033f80d080d17068f81ad819dc186211371761441b215d916148a4a05d78bf6823e23ffd110e04440485a26bcc2ac100108f88fff44430221c809c192117f4139214d685bc43ff014b809d2893744e7a16c8c0b417584b5429ad19ee0d060477214e8bb0c13591b7c86e0436301b241b5c0de6048fa14c42a44126008d005a007d781ec81d6e0e7b03f203efc1f8e18280f9109ab426b22638098c05d144bb882a85bd226ad09ac898e025c85d18535a18e51ffe85b1049ba227d0a5c0a5a052f811101e5687a2463da3c5d1316064904d5a4a2c829c2f1c603420a90970135a0b401ec60b400efe059d01f39300818060228233ad0cd80cfe0bf287c88388860c820025fc07ffc11f114d68fff4443022d808a28ceb433b233b90cd80cdb066f033f81a0e0cfa0475223b908d0053a0bb0890b84438116408a28ceb4677219b019bc0cd7067d0205908d423aa08f88a6b4485a11a00b6204504675a5ca10cd80a6e0342093783ff016807e345f4869dc1ff81ffc069803620332c96f433789c7c11f12a9829ae1b5c86d8436301b241b7c0e1f038417c7825b09ba85bd23b180c188c1a426b226ad176e05e80ba3040145bd212b012b4269a0b7894ca0c730b7a431d22e6c0b9c0beb02fb02fb80c8c0c8e039b039bc0ea80eab03bc81eb00f7407d107df01720172c0c7f03210430921940e1f438821c450e2486c606c781b240d940d8b06d7037380dd206ec06fd01bf80e020e2706e58375c1bd60dfb06ff838981b5406e006fb038ac1bce15a30b56a16482e80885f0b8d8100108f888fa4535a16841d9e84a4021802198102c8b3a066ba19b90f98866c066f033dc1a0c06800bae815210a4017610485a126008d0091f4475a2938116e1e6a1ffe888702d501164493415080800847c447d210c010cc0816459d0168013568cd7433721f312e680621033603378123e8cf7034001240121684680475a22b8116e079a4282a14304fbc29ad2ddc171842a105acc2e3605a10767a1290167407cc4b97223e91ffe8adb02430128016bc16ea11f48fff448fa12402e50163508a30400423e233ad19dc866c066f0335c19fc0cfa0485a11d911dc88ce2e3317104b898a6b845b08168535a15212e2285a10767a14600b401f822e1c05a11d9f133919fd08fa4535a3ffd09480b3a03e625bfc123e8a4e029401e690f1288b7022205a9c477411f11ffe849807c5a2bec08a08ceb4677219b019bc0cfe067d0242d08b223ba2acc242e0acc855a25650a6b44f30279c14fc0a6f053d03c9d0f1296c60767a5b7013bc96bc44bd0262c16760f3f4a6987e0847d23ffd0a840a660b5981391138c891f424b025bc0b74879a47c5a16d915f60b3702cd011390fc087cc467724d98a6bc23e90b38059e0b5e2150814cc04e4448fa12580b6c16ea11f48fff456d8152109e08528048fa2d78127e16ea1ffe84420222013903c4c1141240811da16ee8b7642d402d7c2ca416a41e7f0cfa466f033b844dc23e914d68fff4b2a0599c1d9e84a4051385a20123e92a5424801258125c0a57027201e2513ce04440b1a811f108a28ceb4336033f80d08090b44678937823e223e914d68fff456d81260090c04a0049f816d016bc84f007c5a31781e4e8afb046b0279808a08ceb4677219b019bc0cfe067d0242d08ec84744595811600fc0879a461f0c6e8200a23e91ffe8adb0b2da1218127c0b5e423ca23d9118e086f10550401447d2247d125608f7423ca10a881cc217c2bc4100608028a6b47ffa2b6c2b4a0f2744f3057f00fc09642442f818e10ad884d64585810882ab423e92c5a091f4952a124014ae163a0af88ecf8535a3ffd09481634022822bec7c5c11f119d6866c067f01a1012168468126f0400423e223e914d68fff456d81260090c04a0049f02d790a908f8b42c10148015f616040767a129008a08ceb433b219b019b60cd7067f0352c0d540d070485a2bfc110e0926422c022bc0f348816461f011a81574136718dd04014af6211e5083804640415227d810ac287a11f48c5f0af403b3d2be284a0049f056ad0a908479428109f6847d2247d12560479423905b6847d223d911ee88de202904014535a12900a3015dc442f815b115ae89ab426b22178084420aa2b6a079a4200a23e91ffe8adb0ae3212180940093e02da056ad16bc854842c0818b80a040a060288a2c3d131e0aaa10550401447d2247d254a892e05ad024ac0c42058002832141509740a1b0869820a90b6c8abe0b2308fa427e027d82b56091f45ad01f312996854e09d2856c847d21280127c05b403170510857d845082980262c4ef455e047d43ae9129e49ee0b788b8e44b702f2c4cfc2aec5c7411f12acc04504485a33ad11ae4e6208f88a6b42de21ff819ce0cfe034201a900d6c090b44a3016c408d8093742be210a114be0bc7180f0c3b0ba308fa4293055cd0e288e2b436301b241b5c0de602a42252caadc3ff815fc1ee60ba2860509e3063a4637a18e10c540c570a4e14928a5c8c6f823e229ad19ae95610cdd0ffe0a3c07c489bd0cfe823e229ad0d5c8d5f43360337819d60680099d090b88fb85bc84a7091f82fe0c1a847d218e9169c0b4f0b71047c4535a1ab91abe866c066f033ac0d00045144a30251c485c4e68485c1b24825411f114d68cfe03420345c1a3e06b60485a25180a5c54120b788bd705ed8b8e82a0a53d014bc142915d7047c4535a16f11ffe939a0485a2518268e852e0675a19d919de866c066d819c01a3e0d3e035701af00d440d5b034d02b6829c605414a85a13700bf209cf4274a2f1c5c7410010b788fff444f222180888081644d78273d0982084f05c722f6c953418e51ffc0fff48f522ba9193e0a9e16af0400431ca1ff81ffe844409caa26bc139e84e9426081098180c8cb7126f0bfa0c91136420950b2629d7047c4535a18e51ffe8b560249031ed14bc150629c210020b7886394635218d11856061405c72311863dc29ad276c18e6299284d14268212c49ed429ad1ffe88870291016a81176249a14d684a4274908fa49aa063a846b0189808ec8a17499c0cf78535a291c08b252de165e4de20be82b6a0b78949309ac8b8e8a49848149b8c19b0675c23e90c74854604a5825381834891f4328934186eba363c71541b24715c3ff83e2423b9124c867c466d8d07823e2335c19ce0cfe080c2242d119c10a216f48c3a0527818e10e288e2a43630363c1c1c0dd7071b817450a0c8bf70457051f849342de91c5e8719436301b240e280708031c218782e8c43642de430e8324429ad0b788fff4537014e8133604ce09fb84ea89c28b8e83ff07c683ff033580cd43f1a1ffc148003b322d183ee416840b403b5a1ffc0fff42d4016a81956861c1f2d07fe057f07c686cb838b831c4114519d686764677219b019b60cde067f01a101a3e0d3e035201ab80d7806c20683834781a6e06a2036001a2808f885bc431ca3ffd28a0144842d20169815d685f905c722efc097c099e44db84e88535a16f10c728be605f382fa809d2853609bd047c4535a16f10c728fff4a1ba12f828508b8e451b014d80a4805f902ea031ed15d4940c15b5047c4535a16f10c72899e45d502e3917b40bbf027524d70146e05360a12090b82fd0c7b82de23ffd097c099a281d0a6b42de218e51ffe899e44af0257c25b28bbf0275213a10a720a5e04db831ed16ac0aee432822499160c2a9e154e2bba15cc249a171c85f9137d047c4535a16f11ffe86020275212f813340b8e42fc826f9148e053c0485a2d980af88cbb42c60937859588ee82ea0aea85af857c84df218040bf22e3a11f490a7480e91e08535a16f10c728fff44e7a13a5178e060205c7231ed0ba80ba605772325c193e150608f88a6b47ffa221c272a890b44bd814b84e7c25ec40b4100110ce0431102d040145bd21ff80958095a03a101dc01ddc13bb0ef9063a47ffa2b6c194e17fa112c0d9f06e793af831d2381c1c3e13a005bb218310cc00c0f432421c391b1e1c62276a49ee0c1889de470fa1b186e74199099e423e91296094e08ef2247d217c36fa089013ba129e4cf616f48acf05dd84d682ee05698324217450e3286c90e11136308030b2f045b88ee825c89ca821e0478831d2381c1c3e0b7746538c1a89020451867f219b0977419b019ce10a2174c2fda08008fff4443137c83ff013e075742fdc2e8c33b822843ffd088804514677233780d1404d144af825789b8c4db4675c100526fe056c4211020fc271410051074083709c50816466ba19b019d61142185c08b7047722c290cf88cdb0d5106c91b5505bc4675a4bdc171c866c0d5d0401456ba15a51076043910550622163d0cde19f5066c19ef06c90e33043926bf0a6b4517099e838405d1843b882a83648df685fb86488535a14b823b44d1e097c13420d149337466f033b89a3c36bc0e30406a16bc2dde11f48d8b436421b180d920da7070381b6011ee901416ef133a14d708fa431d22d680b58091f432421b691b2e38da17de306a1cbc4cd6199431ee118e20aa128c11420cd81ae60cd834ae0d12929525fd0e9a2131063a430623069205286600653905985db05d185bd218e91c3e87104388a1c490d8c0d8f036481b280dd20e0e071781b441bae0daa06fb0382c0ba28648447ba23d916ee856c48faa32a80ca405ac0465a434c1776141219bc357e0c748e074705a1b180d940e2f03890192117ee306a10548461123f0dce43630387c3064329c324411f114d6890b44a392ec894b0ceb8364871185230c7b8200233ad19dc866c066f0335c0d14081644bf04d08675889e85538ae7823e23ffd0d12868a43360337819fc0cee252705bc47ffa2e3915b405d602ec0aea823e229ad0c728a36051b8541823e216f10c728fff42220257c171c8be602fa02fa818f40aeb426f21248485c1c411b1e372e0bb02b9e080085bc431ca3ffd110c04b1020d02e3917cc05f415d510fc214f0c2b171d04f604f787808200a3ffd15b6100b456ba15a50b58083b0aad040042de23ffd0acc8ace455b01540153e081645c7219c50ce41ac2153e2b2e11f48e1f438921b180d940dae06f38382c924423e90db01291123f07fe035201ad8180e15f21216866c19fd0c4a171d04514443890b847d237981c14054844970b778388a1b24370423e90c7491c503242247d1c5e871a491a21b180d940e1f03720306909c013660cd8335e08028b7a43ff03ff80958095a04ad8391c0e840770077701de11dec077c43bf0206c0b9405cc0903848ac09f0499624923ffe11f4863a491aa471424a606484717a1c610d8c0d8f03788387c0e1c0548430624748123e9234181f08fa431d22da80cc0091f4306247480e24854843650de7857d924582a422ddd125c247e080085bc4228233ad19dc866c066f0335c0d5c068a0268a134112f604be21a504b1171d060613bd11fe16ed08fa431d22da8127e0648427721c611b1e373e16d419220a840a8608eb023e90c748fff456d848510cc406484717a38d90d8c0d9706e50381c1c2e0e1f036d02ddd123e8496027111c6831d22dd91c0e8e0b4383246b90d8c06ca06cb838bc0e2406f408ee8648827c0480c8fec2578268c464467d423e923f086c90705046e8814c47e4705447c423ea86ca03890c1a836481b808ef42f6817bc2e3a0c748de70705846d02a4418e90ca80ca702a422ddd0de88d970e0d0fff444f233ad0cec866c066d834f80d440ada15d70a9f171d08f7449f1014827c09a7831d2183123a4475e19d684ea43360d1f83308548847d21218233411ae16ed08fa47ffa2b6c125c052805bba1c111c168d8f036501c300e2405fe1835063a46d721b690d8c0d9707038387c1c6c0b76480f060c84f7919282500b76831d232a80ca80b7748040c1a86550b778365071283360345c1a3e09af139f063a47ffa2b6c112c0e0743822382d0e0c86c606c781b281b2e0e2f06cd8372c0e180712037a019211116464211f4863a45b5012800c9085484717a1b18378c2fe84e343378677418e91ffe8adb02a4213880cc205fe182f09ef05fd09c7823e223e914d686f946fb237dd0d8c06c90365036b81c140dab05bb22ddd0b501170023ca22b81256091f424c0242d148e249a11f48466049f10f785e78ad7847d22de90c749144448b84524214e86c90705038780e22071905bb22ddd16d4064842d60329c0c148c0f45e782e3c22a40ad7488e88f683650dab87ffa2b6c203a887606c5a1b181bd406f902ab0569847d243f1127c06c907050b76847d218e9223690fc436481b601c140e1a038881c6416ec8b7745a78247d12560b5b032422d9c0cc0040145bd23ffd15b6060a42ff22e3c176c111f480ea10a81b168d8e43630363c0df20def02b00569847ba15b11b5686ca1bef08fa45bd218e91ffe8adb0853a1b240db00e0a070d01c440e320b7645bba2d3c123e892b05ad811e50c908da746d5a19800d8c06ca06c5837dc203a056c430522ed82ff410050d900daa06fb04074858411f111f48a6b436c03828123e8b76424802d7c1216852e126f091f436486d885bd2381d1c148e0b436301b240d940d8b06fb01c48203a060c460d215b115ae8bcf05db10ca82f6017b85c7419210cc415220a908a07450d09f785c7212c440b41368271418e91bcc071902a4232a832442de91c0e8e0b436301b281c1c071202e8a2de90c748beb02fb0c1783630dae8200a23e91ffe8adb04958247d1b5c86c606ff02d790b0c08c70856056a82b622b5d11ee84210217082a8705242990d92046e0364109a8200a381d1c1486c603648362c1b540df6080e820a911ee84210ad90daa080e88f6847d22de90c748fff456d813e008781060436481b601bcc0e0a070d01c440e320b7645bba183118348b4f0653817d80cc01062032422e780b9205fe48390247d127c04a0047b215211b5684e1036501b8426b423e91ffe8adb049582d6811ee86d446d5a363c0d940deb0370837dc09ac856c425c0556847d2416c31d4100516f48df6082522a682b6428ec0a3c152211f4863a448b03e3c324433b919bc34ee11f4863a436c037980e32091f4324214a014ce1522080286c8207b040043ff03bdc0f78205a20829029436486c88200a13e0205286c906d501b802070886f021d082a8200a23dd11ec84d644d5a108010b620aa0c728fff457d815d115d4857a432702d9863dc23e90c7486d8070501c440e32091f45bb22ddd0c188b5b033006488200a10e010ec20aa0c908b5b123f040047ff03bbc0f70205a1256247e12168816434023378337411f10ffc0f5b07d3090b866b0183116ee871243650e0b8200211f119ae0cfe040b23d181ed6242e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20591 24686 == pos 7 ||| neg 8 ||| neg 43 ||| neg 84 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 7 ||| neg 8 ||| neg 43 ||| neg 84 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| pos 116) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20591 24686 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 8 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scIncC 7 3 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 8 4 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 9 4 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scPropC 10 4 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 4 (by decide)), (sz.scIncC 12 4 (by decide))⟩, ⟨(sz.scCapC 12 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 7 ||| neg 8 ||| neg 43 ||| neg 84 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| pos 116)) (b7 : f 7 = false) (b8 : f 8 = true) (b43 : f 43 = true) (b84 : f 84 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [14, 17, 87, 169, 184, 193, 201, 206, 232] := by
    by_contra hno
    have : (pos 7 ||| neg 8 ||| neg 43 ||| neg 84 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b43 b84 b92 b96 b100 b103 b116
