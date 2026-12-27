import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 13087318147) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432583)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110511187370117)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 8247209713667))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059465)) (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59926403964941) (leaf 59927477723173)))) (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 130304007577765) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61026049777679)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 65425170161703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 48933166964805)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933166964745)) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 59929625468997)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 114912724033677)) (.fork (leaf 130306155323533) (.fork (leaf 1695823) (leaf 61029271330891)))) (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 114912858267791) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594038632592)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 48933972369477) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 134705007206549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 52232775720983) (.fork (leaf 48934106488855) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426767385) (leaf 103972048137830297449857048)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969932960)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)))) (.fork (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 70926084202605)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 151125025727869210456785076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393785) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4325719))) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4489661)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4407775) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4456943))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 16643981323)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))))) (.fork (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 11543085075)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16643981331)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 942115) (leaf 1990691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 11677687854)) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa7f47ff94c4d0974075203bc01e441e6e8f3b079fd2c78487a29fd1ffe53084234012401d3e0eef03c2a3c3c0f154b1e14fe8fff297e23ab81df40f8f03e603e6d0fa409fb02a0212e2816c29fd174c8fff296794bad178e060c07dd81ff00ff0d2ed427f14b18a0464f4b1f9d52c61f808fce853fb4b9d0f2807a0a58952e2477f01e201e2c52c6a2e70fff296e03fbc0ff20fb729635170a96d21d668c4429fda5ae8fbfa58f0a7f69682315c1fee09fb29422303e8b8c4e86961429fd1ffe087a074f01d441d7c87610763827ee961429fd13f74a3213f6079ea1c552b9475d83c1c0f3207d907f303fa8a5088c0fa2c10400695b210328da415010ba4d2ad42ee01f80a2dc0fcf425c11a36813c1001a54e840a03b014a11181f46620a8085d2694da2ed80fa004b8294e340341ff48d0e05b7d1b2a8b707e6a945a2b78a51c528c4200217490aaa0556055701014101e05d602ecd28882002205c181f4a12a2ea516e03ead16083eaaa21da044059097bd0fff29021480ca4f08468074f01de00f0c8ece68b701e010b21435ea368054045d3232ed1ffe526442f102f1819ae0761078781fe11dced1b928caa3f390b5c059028c5012e25e6c3ffca49007fa075f01e140f9c07dc03f801dc9a2dc0a7f47ff940880fcad0ce42c802a1c0a8c0548054b0528d99be0dce437421a201a2e0d4f068b5119a91b23aec1e0e0fb607f581dc5a47c85ae28caa2b7a8cf41501a0445160456f016402740518a025c4c0c82002243da43e846902350247c0efc078a0407024680eccd228078bb45ba8134329c81365175453fa2b780b20506802a0212e286ac1501a044520629041458115bc500d28aea3438a426877542c84be182a0348310f920eda42c814628097134560a808a4602a0212e2852d1e7d9ade3a6e0b5c0b6ea32b0752a3110a7f6811147210d000d0602a402a5829468dce437421a201a2e0d4f06bf836781a2c06d428f6a11a01d3c077828ea517382a034088a39a8ade2804104d10b5c51d3425c947801e2e076507f7515da8d8832eda3b251d64335033580f15454a0efc07c907db5134a8ea23c1e8184163286f43ffc1d7c078507ff94379163d03821ffe516f5f728509882954582a3888468078383c3e8d743ffca38285950f0d0fff28df216543fc43ffca37685950fe151b402cad1b8856f516087ff81fe81d7c07cea33f519a28b70795852350a5a81101d69165f02921ffe058c23cf946a50b2a1e16a34e84baa3370fff28d2216543e7416541ffe07fa079b83edc0fb945ca1d760f0703e6519783ca50e2a81102b7a807d45b83ad43ffca2c01fc2a326075a880d059526b1a29fd09fc059023cf9408810de4392981f0a7f44b350da87ff821e81d3e0eae075fa1d880ec80a7f44fd945f19ee60b271d6d517803ae345d1a1b11eaea044516068054f72a8b70effa8b70eb6a8b70780a8b6d0cea8b707e887ff81f95164e0a7f47ff83fbc0ff20ebe03c283cdc1f360fb702ca01dc909fc0fffa19f41cc681182c9d3f843ff80fc42f2a0593940880fd293a102ca81dd90b204f4e9a8d0a7f681101a00150e054602a402a582946ccdf06e721ba10d100d1706a7835fc1b3c0d16036a144d0a270513a4b0f81660a1bc1fa60eecbf79a233059503bb2afe90b207bc2174c8cbb688c23078183e06110b0f944ad2e55446a0a80962720a491050137484dc47b321f110f7884c00266143b414ec0f5644ff0297826ba276e164e3f3a2e0f1022174c8cbb6881a317c0c62059502a021dd5148c40ac43a0a1bb00e30161f0b83901b03e78c14903da2133081241f1a2c3e50eb68778bc8c826c38fc220a0e828a1e250f3076f21db81dae8ed6686926041ffb54088a1a32f9a0a8084b9a18d502202d8408d8200334c02e9543955e54172a158d905247415431a1ffe4406459b8b6787ff81e71a044058ca12950220b9501371829340be0b20086ea18f5022a1a9502203c44d4e874fcbcd83b114029d59443d68635408c9ae54246a04733721ffe502203f2b3d281ffe07e568068ff6a8114cfe820021749a15250a642aa81558155c0eaf077d83e3c1f7404050407817580bb20a7f44fd8a21d6426d022058f8fd7d29028d374344035fc164e07d5443796d4a81101e44164f404e2742502d284ea1d600efc07de02c60564da0453db2a1268751077781e780b18059503b4306f9a04540829edf06faa062058ca0d504004487a29fd0ba4d0220543815180c4c14a3666f837391b9e86e8434401a281a2e0d1e034c8353c0d220d16036a013711374d06e20b59102d082c081a42120134008c285de424c8261a69a41001121e84690235440ba82782c9e82b4259814fed022051d810d87f68440b4463a1a650d348688068b81a401b4c0dce036f0587ca01910260eb40eff03f303b79a0440592280f0fc682cc01d680fcc0480271a83ffca0440b37281fa1808880c8b2f05b3a3f191b3cbbcd9b9b4ab302d202cbc92fe3f16024322439a02208e623c421bb00e82065c5fb92f9b856f01632813c26e9886f357e1e4c07c8059381f292844859002404d1582002205ca01a3bfea03e8f0603cc4d43a80514df858f935d52c3e8da6436a21b590d100d17068d834981a740d1a88250400420650108238d00ea8040795a806d008a559890e856f4fce834caef366b8c29fd09fd1efe080085d247ff812e812ec097703a801d481ddc0778079381e641e6e8f3a079f03cfc0f428c0f053fa4e849fdc85480a51a37390d100d4f7dcb2f2a0bdea164010de09b746a7a1aa10d5286aa434401a281a2e068c069b8347c0d280d77036f034d8290204644463b3f5816df2f36121e8a7f451d8ff240b6040930a21a126667a429fd0a808fff0653834180c0c4fb3425d01d400ea4077803c883c9c0f300799079ba3ce81e7c0f3f025c029fd090005950767a13f80b204f639acf054042e9232e91ffe4d4a27caa315c0c580c5a0663819941d8c076403c483c580f4007e007f5017540bb00cbe033081fe509704f9803ba31e9609a429fd09fc05909ec30cba47ff93e05199c076003b101e200f3c07de07f303fdc1fde8540425c13e158f4104d214fe8ee6427f016427acd3ddc9ef20fff27ba83af89ef4478a0ee54f7414ff0fff27ba8f9b87ff81e159ee33daa09fd3dc20b2005950e9d4d658f5905909a894f6d02ca8768a3df94df8e7131efcacf429fd1dfe075a03e509fc109fc4d75839905ae02d94bcaa7a8019591b8e86e54bc121a201a2e0866967705d245db02edc0fcc86062186a2cdc0b5c0b66979505ae05b34bcd853fa259810dd33fa0b223f6a14fe854047ff939300ee493a002c811e9c0f64cbd307eba65a49df68a8f279b01ea913fc4f2d452f028dc7bb50c5c240a4cf246d321b510d100d170693034e9fd3c29fd0a808fff2780021bc981e8a3b028d028dc0b5c0f8647bb33c651bbc0e5b039803a189c90cf140553ccdb82a021c081c7e07462671c0de82a021bb81c5e071a072d81cc01d0c4e4845538fdb50d0a4f03063d8239c6208cd6c42b09513a6a48326c816c51fe14fe854047ff829d80a343e1a9df285ae85f50a7f42a033b190a9c0550055302a9c7eda874443a2a1d190dd80ddb06ef038780e2406ee27732259a6bbc3ffc99b6885b218d100747f68452103d525204118e84644453011049d9c8dba46dda1b790d10068a068b81a941b4c0d470354bf078200a31590c548612061b8277d13ee88369a97054067602257815360a9f02a94dc082a023ffc85f4886f218d100747f68452103d525204118e846444ff0ff00114c05b0266da12210a808cbb47ff82cdc0b484d9c2739019b10e88874543a323a3d0dd80ddb06ef01bc80e080716038f01c480ddc07150703935881eecb93d1fcca31590c548d4f435421aa51aac8c37034401a281a2e0d1b06d3035ec1aee0d8627402153014f44768092d0401453fa15011974855444fba14a808520a97440f219e8103e435b48493be98487a12210a808fff033b029ec9b36c35b4388a1c490dd80ddb038b01c780e02071402aa335880a54053107bb21259727a3f9944a3031590c5490920354235590928cd2e43450346c0884391306bd83619df4c3ffc826885ae271ec0e0853fa3ffc0a340a3707c323dd918f608e7065b33585193738560a808b1e1e048f05032d24e2b45538fdb50e8887464747a1bb01bbc06f206fd01bb81c0e3a9067110a7f47ff816909b8a05b0270821468146e0f8647bb231ec11ce4e145d482375d1bbe86ec0378039780e82072e26b0a2cda3ea42e99121cb01660764ab3a6e4812210a808fff1f6511e2c8bb407aa43d9211709be2ba90421c8375d1bb486ee43760376c1bbc0dfa038f037dc1c1e070c038903a5c0e040746206ea29d814f51eaa0800840142442af4078e240cd0467a2258103c883f040d22ad815ce8ace26ee0125932ec88f706ef012190e8d32521ffe0700438121bb01bbc0dfa0821024391f0c88e707bb2e4f482908c564613c42582e9232e91b3cc06a1b3f054047ff814008f161eaa0a808fff03f2a2c7897a735d21ffe059009d012f619b7445d91fed0cbb47ff9338d0e00870143812381d0dd80ddb06ef01bc81c3c0712074b839b81d1e42fa443790c687f6807aa5fe00231d08c888a60220935fc16bc4d9b033622e1e3cdc10010ba48676062310d6d13ee84cc15f8213711a9e86a84354a35590d10068a068b8346c1b4c0db606bd81b781b0c4d6903102315977d28bee020a966785d3232ed9a4ecd762676819b10bca86198017086e99cf0c969ae70b1f882d096f0ee505ce99d9058e99bd06994d7b869a82c802c7c76f01d6a0802c0b620c6881e82e922e9cb5445e1830fafb968f3e859028670e9b880d0c7b8351065c5403cd5286e72373d0dd0868803450345c1a9e06a6036a026e909b89626268984d485d3218900bca991c0c150a7f427f11efde21410a440f43c1a6a1c150108e00a5f946707e942c84bcd89cf4bdf8487a3ffc0b700eba03af01e100f3407d803ed03f7d0fe20fe703fa012309a3c509e0800881a422481090230c26180984bc9a14fe8d4f4354a1a201a2e06b906bb98a8838021c091c0e86ec06ef01bc80e820e6e0747b95d853fa150115bc4d14025c016540ee084fe02c8016d65e6d3434a11c10010ba4884e026802b9d17ae177a14fe84fe02c80259810dc05b0053fa28ec181e41941cb410cb481260575667bc333853fa28ec181e05b020ca105890aea86880a098343e1924100199d6243e82a4400760018231d7f9e119281d62e9a188c33fe0928844942530209e205c16c0604441d320ec418b824421501096804b6092d16af14ff43ed6201170782c88fd787ff82b7897b0c7bf027803f5d181e47a72668ace41fb6c29fd0a808fff043792f98981ecc8a54c292f419984851a07c3223f819360a7697d504014487a122114fe854047ff900748a42478b1fda052040f5484644463a27f8114c2bd0264a0121911f4047e047f012591f0c870143812aff91bb60dde06a7a1aa50e180712037701a201a2e1949040f235dc0dbc081f031525bc9186e09360c5c09f78244215011bf486fe4376037780e000e0e070b81c46636c12210a808fff05af1304c803a452123c58fed0290207aa5fe001191118e89fe02208229857a04c690243237e90dfc86ec06ef01c001c1c0e17038881d101d2c0e3f024b229ea06ec10010910854042e923ffc98320f8655ff2e44c1a9e86a84354a35590d10068a068b8346c1b6c0d7b036c835dc0dbc0d86031523159186e06122621237780e04049644a3029e887aa98d34201019d877d28ba70c4104014487a122114fe854042e923ffc0df806fe070b065d811fea3ac048721259107e081b02360239c0e008701470330f551eec86ec06ed81bc00a6c04a9070f01c481c74070e054ba40e08bbc89f7429501798179e0a7b4ea70488423e023ec092c870246ef23d9853fa3ffc146e051a81ed0a7f617d3074e1ca4174997dc85d405d78303c08008a7f659ca36e91b7686de46dfa1a200d140d17068d8343c1a6e06a506a381aa40d2c12050a4088531118ec2720212026e90a34135297d88fea979b47bf1d86cbcd8243280e51bf494692c730a7f434081a080a900a9686b747bf02c907ee8437c040843785b511afe8688069b85205fb1c3ffc1fde07f903c2857183d943ffc1fde07f98f7f2985149d0e40dcaec2cdc97948c0f8f3f4bc0452381df00f240f9a03e803e980b240f9763dfc7afa3e3928d488144b5f460792e8c14fecbaa02c912eb0975e879103cc01e851e5c8d0605afbee3a2032165493e327f20ba48bba93690a7f42e922edc1e1c0ffa62032341a53e415010ba48a461e3892e6d176e0f0e1efecb398200229fd0ba4cb6944bb025dc0978079103cc03cf80808086f0767a2cbc1e5cbef342b90169097088a37028d01e3995583c7e14fec09a1f72aaf4078d60d4f435421aa5954a068803450345c121c8d8706e70347c0d8c06d0036f011b011ce14a303c72afad0c548c56452b9e70820031a300b2a086f021a810c40ed8077003b31076440d429fd0a8085d2465d329b895068a461f8b01654181e4406659d218b018b4062e0663819900cca078902ea81760197c066103ba216900b244b0904872239c1ef48a3723d221ac91ace8688068b8343e31e4169259bc1749802432ea14fe85d2465d21648961204864487211d808e208e6047391e210dd80741251c8174547fc85c0059f81900500e2733433b0325c4ff44782434102a1c152c4b10460d818381e1c0f874773218a12cfa8dba44cf2a7582002243d95d688d6084b23bd9514614420c480dfa46fda1bf91bfc8dff6559a1bb01bb60dde037801bc81c1c072c074b0397c1cec0e87059b128e40ba2bf5e649e217045df8137c030531f5111cc47883481090f453fa32e90c4804864487211d808d8047104730239c8f1086ec039d01d04947205d151ff21700167e06401403819714e66860a433b0325c0bcc27fa23c121a08150e0546054b12aec956c8526048b812380ed88f6e43df25c6580f8417804cf8267851fea1de0ba487b943e0b052166ea353e2946c35b21778ed786fd237fd0dd806f2039a81d101d0ee56e11ce1e3b464b840d5121cc84806ef3f5e8244237e91bf686fe46ffa1bb01bb60dde037901c000e58073503a203a580dec0e87024b22cd85df82be26546223988f1040960c4ac4d385d3232ed8fa82be002f2afd850cd8864a02e8153d853fb29e91e1c0ffa468301818880c8a7f428f474082ca8303c880cca7202c911e9493e247f194590a7f47d3a34180a3d1e0a080085d244bb025dc1ddc079103cc03ce81e7c05950487a12210a808ecf42d20164894148f2e45230303c136e8d4f4354a35590d100d17068d834dc1b9c0694036f0361829023f0a0a51818a918ac96384463a11911e348c370453011140af809fe024a22b9d57a0094605638125990168b9a02e6120f09090243a10b605a4944d0401437f01215085008fe2402a20d880641e041fb60f9603f503b7d8f5c3f7a0800854042e9232e9940c897604bb81e440f300f3a079f128291a1c0a4602c9125fc1e5cc86c0607826dd93328d4f4354a19d80d100d1706e701b78cb6c1e850c0c0b5f2049932282a0327ed148c059224b2126d093e20c0f2203216548e531fd20802848842a0232ed93de49bf64f8a34380b24059592a707f64880c7f28487a32e90a480526077b83e780fa249e507d3b1ca63f94100509108a7f42a0232ed1a1c059202ca921b0922a0c0f24ccb24f10cd20dde0743124e508d8047104730239c092cc80547b721c051c0c842a0427828dc57068ddb0378018c80e520e4f065b215e00cf82c5e0a8085d2465d3265092c4862c031701e2493688d0e02c949b283ff31e963f9429fd19768c0f2203325fc90d80774648a926659278866906ef124e508d808e6047381210900a8f7a441f828dc51fe0a0f42a29207a20e4fd791bbc06ee1d4812456494c15010ba48cba460d818381e1c49644687016480fd88c0f0314236e91b7e8688068d8343c1a6e069623d803b9975208876021c8375d1bb486ee46efa1bc50dd80ddb06ef01bc00de40dfa0390839781ccc0741070783a5c0e0407460397039bc08ca08ce059b47e687fd31e823f94150192b28d0e080721d191bbc06ee1d480164a3fa4100509108cbb42c9016548fe8c86c248a924a50cd2493c46ef03a1892728471047301259900a87004380a38190854084f03760376c0de00e6603948393e440412210e040e678f1d040142a021bf00dfc0e5b039803a18090a8b360214121a98fa848054a89814f0106f21a20802c8285faf2121008500dde2402a1bf01cb60730041b9200d90d48b361e2d8fdd9193405a1643421704a2cc100509108ba6465da1254915e84840214012b012ae4805441b923cc7ebc8dde039803a186208bc5b1fbb219b10e8a8e8e46ed81bc00e520e4f02bc123d4196e8bf705fd0b1785d3217fa3f3c32ed918486ec072f01ce80e8248ce246ea18f08fa8b104465b22cd91bbc067c072d239380e540ddb02bc0391c0adc2c5e174c8cbb4312017950c1407364737232dd1bb60dde033e0391c0e520e4e02b7292d85d3219280c420cb7467fa2fe81d2e8e9a46ed81bc00e4c0e56525b0e46039281ca00e580735074b015e0166c0ba6465db1fa80bca856e031e02c5d168c867c072fb024065b41501174cc8962059237e91bf686fe46ffa1bb01bb60dde037901cb00e6a0e96072f8fd791d0e0b36029f0522d8fa80b1602f2a192867fc10050a808cbb44730239c900a842902150213c90f6853e0257238391c1e870943760376c0de00e6603a081c981cac05d142bc02cfc162e867c196d0cbb5faf237780e2a071a03a003a18140c42f22436a31d8167e066c496885d19403996b85cd01732430c1005085023fe174c86fc07430c4113d8a88ff5cea0cb78200a32ed907848482059210a0900a88372401a31d80cd8874443a2a1d191d1e86ec06ed837780de40e5e06fb8396c1c0e08ff459b47b4865da37e91bf686ec06ed81cb00e880e5f059b019b10ba00c760b45048845d3211c411cc0496438021c091c0e86ec06ef01bc80e420e5e03a08396c1d1e3f72459b0e4310bdc2b1a09108cbb6407812590e008e07437601bc81ccc0e8f2f3f04014244231180b98480f024b21c010dd806f406fd102c911cc043c42150213e405c170408e205d14cb504858380a38191bb606f003948393d496c100580fc10f20802848842a0232ed083208371882237780e04070603a30fd79092c866c42e84094a3f891eb47ef4181a20351fb10c0c3d9e63b391efe3c7c3c5c8f7e1dda174c8621067fa2ff858bc1221174c8cbb63e8a12108fa805e545630a01d8f683c5b02d0ae5544fde866c42e8032dd09584df2174c863c153f0b468244302c908e204964cd6a15010b8005d011df21530257418301e1e0f3b07cf81fc80ff8059223d90fdaa3c2256e51b4c86d4436b21a201a2e0d1b0693034e81a351ec2091084848f1b0c0f23c223628902c17282ca8eda89ce4040830302d7e20342cbc3a74125911fe0471090b44020902c3ed968c07fe853fb19ed121c854687e32d171ff5090f449301d801d8cefe20a808532063b04e010e90874a4376037780e58073009b1a2cd9fb745cc83bb451802e8c11f028c01686862f1e2616bf04d22e5516020802848846eb81c017c7d0ef5782848160800890f63a0211a408d408d6046b8124009220f0e03c48201c101c048a048d03bfd5ed4288842c8110280a80848023b52291a3b3cc360160d1d9a08e291a216be3c5e256485d25e0491d7c353a05de4ffdb9dd865d23ffc833247510315236e90d1006cc036883738159c39dd432f017245abc174917de0bee026e22b9d1a9e86a84354a15640d10068a068b836981b9c0d7b036f0efa462b4243d0ba48cba626511a75124e05240292814981f3c07d1048b812380cc00cc603e5310288d7446c20a11216408e52c5f78e510b5f1f4f05d2638321a201a4c0d4f035d035e81afe06d806dd013711374c6df462b218a917de05e906d3a1a280da40db72384a100116bc05640573a20bc1034855e4212015f0231464040c40c3418bbd0d87036401b441b4c0db6236fa1aa10d528d5643450345c1a3606d006bb81b781b0c0c56431531bc986830e3a0b4805d247ff82d780b340b7e23710640415de062061c7317d017de0bee07b7318fcb33c1749187405642d4b0540465daac6c829204dc44dd2589c1edc87be4266013000f5c8a76081aa37780e0407461844812191bf48dfb43760376c0e300e2e0517a325c0cd888e781670a7f47ff85ca910de0d0f434401a800d74520a0a808a46051f814841f4e87be47b731ab92e54886f0687a1a21e3a501f08290b93d06a7a1aa90d10068c035a0b1890b20062a6350110950c6d01920ba4c19905f78a1f82e9232e98c56862c062d018b8198e066402ea81760197c066107e7b10288d18468b42c82c068437ac068200215018cf68a46051f814840ffc87c547bd232b91b8e86e6434401a301a1e06aa81fb463a560321180160c46694687a1a251a2c868803450345c1b740db7069d018a9290206204278441ca31e2345c0d520d67035b01b0409b889ba42d20100114fe859207edb19158ca20f67620e24e99247404b2020a01189685e89e73159048842a0227f857a0411b46ef01c08824c049643e2b047480b03dea1eaebb0e5d2c816941ef48ae74473831ec0ab116361a741481854f07fe46572371d0dca86e643440345c0d180d0f069b81a500d5404dc44dd31859603417491974c4d6630a219980ba80baf0a33310941b748dbf43440346c1a1e0d37034b05ca809b889ba630a8727d290309ca0b20727e121e8cba62ee216e40b740b7605bb832fc0cc4460942c8142382a022d7c0fec8d0e05230e6a97c14054042e9313000f52859503b830d040f6289fe15e8117d51a1eaf3a80ad43f5420021749727a0c5643152309c885cc19b46a7a1aa517dc419905f781a201a2e1667436601a500af80ab605aba5130231430bd09c0ec3a88140b5f8baf41448823086f02c8406b82c6115e9899e3c27220105ca889ae45800b2a916dc378a854045230efed57a045a6459781ec18b820b3722c601590573c36e90dbcb93d03440345c32ca0da603548ca4882921f020ba4c08346dd21b790d100d170352836980d524149026e226e9886e04d442ef215980ab42b9e0a80876a43b4b165d81068dba436f2e4f40d100d17076b236980d520a5e20a4bf03859b816900ac80ae742ac11631727a0ed64473831ec61f6243a080085d2462b218a9835885e8061d01a20884a0d7a04dd220bc2af41749197484e0209f0e5fc7626ec3a8adac56c22bb016562b9d0c5c8a42886f2cab172a22b78595589806fa6863443bd6eb7456449cc849bc24d6172a20a2110440b2a059228dd059522b025ca910df07667f68452102a031565148c077642c944189dfdaaf408aaa45280ed50592229403b7d8980076942d2012210a80c53a46fd21bf90dd80dde03800385c0e220e9620930125969268a7a045f0684d173408f70623065c467fc1749197484864487211d811ce0ed65c9e831590c54b4d9030a914a80cd08dce62139a9d833b0cdc5c40d0c68877a401d0a408ff00118e88a68a41442a0ba544dc450d0dd351a9e86a943440345c1aee06de0315230dc0b48059203d421ec189d4048644872239811ce07b86284237780e8d13d208028a7f42a0232e90ddc06fc0cbb0f191103ca3ac0380a20fc1bb643d54389014d813ee9038053d8e3c433441c080e100e26071f81d3081d03c61606ea37691bb61c320910854046fd2d24d0dd805cc053d81c001c1c0e17038883a58092c975257df059203d421f01824c8dde46b7414427970fc703f30165626941148467c3b790b1843a287dd058e21c0110082e0e431b87d5441d2263210d808709fc2898605b002d887e98653912f90b601f2a185c413e18ad058c02002243d14fe8cba42d803f1c0fcc3fb422369015888eeb97f07a7b125d1a9e86a9435521a201a2e068c069b837381aee06de069b04f200c54909202ca819a11dbc867a02322231d152e8936178f2fdf8b79410010a8085d244dd2137171f014030260017a409880f7f440d23159741c0f6f44cd810981b7486de452f03d7d0d100d1704ff029d81a6e069a0a2204f200902846c063d850c82e9310940bbc89ba426e21b511a2e0d3a09e4109c93f841749174e445903152e4d0386a0dba46dda1b79827a413e034401a281a2e06a506d30351c0d5209ba5f8027f08487a29fd0ba48cba45f7830ec0c3804dc46a7a1aa50d548688068b81a301a1e0d37035c836981aee06de069b04f2073988c56430a8337c41ec0a97476f21191118e84a8029d25b1178f410010ba48bef02fd01340386a1bbb0573a20bc40d4174909b8992b05f7c19b8687a70d52d42868805f7927082e92353d0d528688068b836980dbc14660bbd05b01f9f0f674892848e821b44d521fbcabfa1e0a05c1e1dec26e9881a13722e0f05ca18ac908f0613818554c5410015e50174a62fa29fe820a1502248211663e78c27213750595024010ba40b191006837a174a14fe8cba61fca1998199c0ee6427f10c3526b44e84873e1ece0a14c3f283dca239c874e243a87510fc208d8283e28c241ba61dec1cca1e890e00836c040042e930534118e845504570fe2487aa868806dd018a9330e8c3a06e7a1ba50bbc868a068d8f0a80d220d3b877d0400468781a401a6f0efa08008a7f434102a582946a74620a6837391b9e86e9434401a281a360d260348834ec118e84550457105c440d429fd782843b2454b0528d1b9c86e943440346c1a4c0d3b7e210cba60e5a52051a6e8d3b5c7a81a201a360dba0374996c8a30c3a28244237e90dd80700208e8496a0e62f0502e0ea29215bc438544379024c835212b2053fb0e4883a6438e1e0da2a3c0a350de614fe8548054b10d5a1c6c16487cb429fd152c14a346e721ba10d100d17068b437b83b601d980ee041ba60ec972a869321a590d100d1b06dfc1ac8693035fe1aec10010ba4c0051e20aef8486ba8d7f436021b051b0c9bbb434401a281a2e0d1b0352836981a8e06de06ab0315986be8ba702f4826dd084813520ba496d64299057561550574865d2fed0808c06685fd93fc082002243d122e41ab43e5215e472d0432d2199a1a201a1e4279619221aa51aac8d17068d81a501b0c0464420a8575a19f236e927d301ca18ac862a4613845611b4cc0a243440221c1a4c0d4f08d78462868f034981a9e0d7f023228374224c59ac86488d0f43440353c1afe09ba42ba2261a0cfc100184f2881a4354a35591a2e0d1b034a03618b9bd0074a40d0c5c2e0e401d808f0d0f468b2346938808688068b8346c1b7406e8036b400682e9232e91836060e078703b990c508dba436f236fd2ef68688068b8346c10cc0d37036081a58393c15d62738086f200e852047836bfb41fd90ff00a51c150108f80a770a290dce437421a201a2e0d4f068b4173853fa17491974862c062d0316c0c5c0cc70332019940f1205d502ec032f80cc20774427f10acd151e054802c6029fd85640a37209aa1001249abe9620ea10b04854e8d17035201b040aea8574455b020690992084e136f0d0f4344a34590d10068a068b834981afe0dba06db834e808c888c761588575a14aa21be09ac243d7e14044502be012510c5088ae0c4104004232305e4463c10010d240694069d01b680db806de02322231d22a23f101fcb030bc0c509f3703102206956d505c684a6426f214722c7c0b200fdb42cb0fcf853fb09f1152c1481469ba1a711a74868803450345c1a9e0d7f06dd036dc0c54c1356098103f0310504d584f2c214249b040044dd2137184e48694468b81b05cafc100108c8c01f118f04004487a343d0d128d16434401a281a2e0d2606a30353c0d4c06b5069d026e909b8948102c601191118e84140212013252d643f7f426a2129809501442080085041d2c908ad1a1e8689468b21a200d140d17068f034981a5c0d4f0359035fc1b740db7069d026e909b8948104c38163008c888c74212108d4141ec22f826b0a7f42a30295c0c54a81504f386208487a126408dcc1310893090f453fa163084228546054b104d5842a8d4f435421aa50d10068a068b835980d280a0e4507a1191118e8987024c96f2a109287b86a7b0558354d07a4200429fd83f285450a40a12c81a6e86880693034b81a9e06b206cb01b601b7409ba5fcc8283d18ac89870231211b9185e8afa02be0b3aa09aae5a083da2883435421aa57d2c068a068b81b640dbc0c2f18ad04004201107957d2c04dc5fcc821382724231e0800881a4bbd818a918ac8c2f436c21b650d10068a06db0349d5ffcf050df4c29fd0a383f691fadbc63a0a914998687a34690d100d1b06bf836e80dac9686164e57121974bc1420e021a201a4c0dba1f88231591a76b8f5030a93cf869b8373a0b2c2c9c3cb43469386abc2a815d0b2702c903b7981263b7e29028d37469d234ed0d100d17068d836e80da806e935e540420c5507ca5f670f9682c9419582442150114bc0554453d029d8092c8a07023a8a1782e9217797a7c85fa24e305d25ccf05de82e9217d80bf22da20c5540b91f8f0d7f4361236190d10068c068d8343e058410050835037e0800890f42c80f10527403be11811057fd08c88489086b8126481561e3044238206908b2a8890d13041578ad0d37469d21a201a2e0d4f036a41498a40bf108487a1251088410d74230a163822cc1001121e8426040d210507d2e11861974bf105df195b082002243d1a4c069902322231d120e8906424c8209c108e04a624790688068b834dc0d28fc421b748dbf43440346c0d2cfdf60b1c08af09cc88c782cc0eff9c7d05d2826e226e9133c099f4fbb0dba436f21a201a2e0da6035496279cbfba4786dd21b790d100d170687836980d522f232c4f0b271f9f0fff2084216543fcc2c79e24410011a6e8d3a43440345c1a9e0d7f068b083748100206a09108540438101259823a0a77023e0634d192e8d320a808a5e57c50a7f42a021bf8121c84864236011d8821807c54288214d00a820a0f07bd22979aa6c40d465248f7a42950a0f87ff903ed0b2a3fbe0aa2100e43a221d191d1e86ec06ef01bc9ed0503a44dd483749d343ffc0b2a0ebe07cd83f7e072c3e191eec85b604738c05918f61e3b4487215841936c3ee0bdcc3ee0c440bfb13ef3f0209b9048842432af4204143ffc164c0fd76040a2c79f6542c987ebc20d82864fdb42aa412210a808cbb5fb6815510a620532024b219b1173c0c460257233fd13ee97fd051399718244215011bae8dda437721bb01bb60dde037c81c780e2407020467a225c092c8a7a0c69a1551188c04ea13ed0eba03f522c79f18c100508500429145f40970a81054045230485869b03559f834346c1874587232fe3ffa080085d2458d8f09c811e3c2b1dfd05749dfc22c7875bc10011b4c86d643440346c1a9e0d1a27470b6f1e2f054044ff8628c78d414c140f4100532ce122214cc128a0af302060a808a760a2b0ddb0e850b1b1e13c080853fa2a5829468dce437421a201a2e069906a783459f8342c69c9bc12b024b42c79f61c2c6c0acc15d2103c903d0de905d24687a34690d100d1b06a781b58137484dc4262198186dd21b790d100d1706d301aa42c4c7cf2808d01020d100d1706d3037380dbc3bff0c5505d260269015880b08d4f435421a200d140da606b3017790988283a09b8899e50f705d24687a34690d100d1b06a7836e80dac16941375170742170343d4fba068803590a0e8a40bfa589cc849ac80143f912ebf0da606e71987853fa34180a3c3fb4200e8520408c888c75ff7900c11b7486de43440345c1a1e06a9804505d2431523159764816a120112353d0d5486880346036981b6c06e61deb85de8200240ed427684140212081a869ba34e91a768688068b8346c1a9e0dba068b01b500dd30046183659b22946062a462b217492da696d73e790bde13bf1707468d25c10937c31597ff832ea27324002118f3fd37ff7090f486d011507f12161f0935bf8b9fe99450865d234992b608688030b18b085d3239b81d0c1f4f5792032682c621972080085d25fd90fed07f2404644463aff00115c04551fc48587c7fb48c3a0cc3a17792d4206de440d2345c0d52500e0800862a4e1a81b7910348d17020a143982e9218a918ac861c2c4106e84374a345c1a360d16069dbf968487a29fd1974862a462b2271809ca04e40c5a8a9786e72373d0dd0868803450345c1a8c0d4f0353034580da8161f7e0f0d265de6bb839fd2a528d1b9c86e84374a1a201a2e0d1b0693034581a7604645fcb08c79dc181191118ebf9f0b0f8e5fdce941b510dac8d17068d834e81a34fe5a080084dc4212287b82002243d088808862ddd08c74487a436808a83f890b0f858b4286c90d7092904004487a1b510dac8d17068d834e81a340494486b881a844316cb825316c582322231d088808862de53f77460707a1978c961f85d3232ed0c780c762a1f0cbb432e232dd18ec52620ac216820a808cbb43428341c33641001120e89065e2fa211c314e34de0b243f5f1f5d048843813bf99fa8a887865da399c0e8c5e7e121e8d37434e21a200d140d26034c81a44118ebe97120d0b2703eaa21bc14febf3842a402c9c0faa8c0f0b6a2e3701afe86c04360a36190d10068a068b8346c1a6e06a506a381a501aac3f0a7d593f34469ba1a201afefcbe160c3f2e434a2345c0d8216d42869090f465d2231d08c8bf0a022301114092884a8059381f552e3e8c0f0573a35fd377686880352836d81b9c04d443102528c0cbce4c21ccc8e674376037780e0006fe78c904004487a231d08c88887022296ee8487a4368262c11927e0026ea5e4604dc5f7c09ba99490ed784c3af2982cc0ee782002174908c8abfe157c8ca5908280ba70993040044832241d084c041610350400453fa17497d86bee342a40152829468dce43440353c1afe3ee50cb13e3182002c7f02e94fb807c62886f2f7b0400453fa17491974855502ab02abc15cc89fb06bfa1b0537768688068b81b301b9c06de1f580c5687ff81e441f1e3e311f370a7f47ff81e141e6e0fb70b95227ede0a4100114fe85d25f54215540aac0aaf07c781f600aea8d7f434401b301b9c14a304fd832e928bc9bbb430a819a10cf20cee169f0a7f428d028dc09a8f736080085d247ff8f9bd12ec0977077701e440f300f3742ed029fd0b2a0ecf427f0fa207d2c26de094c11661a9e86a946ab21a201a2e0d1b069b81a500dbc0d860a408119118ac857c0aeb090f453fa1a04152c14a346e72373d0dd2868803450346c1a4c0d7f06dd036dc1a7604644463a15d5088a057c024a218a1115c10da0c410a7f47ff8f8c40f0a0f9b07ef8f9850ab4057546bfa1a201b9c14a304fdbc799f2b829fd13f63e465e0481a200aeabe5306dd09199f20429fd0d02068202a53cf382e9215d50ae8bc1a1f21a2bd815de86880362236e81a2e0c4e436a15d386e70528c7812057542ba22ad9e9f4100114fe89fb1f0e2f0500a900a371e04815d50ae88ab61e9f220690d10084e78ab090f453fa32e97b3c85b902dd02dd816ee0ccf03af03c180f080f9a03ed01230123c3e0542a4015287c123e0a02002174972d005de5e7da35fd0d808d86434401a281a360d0f03630355809b889ba42680e60840d421bca11c1568283a90494dbd86c5853fabca813f63dfb461381568283a8c564b9524fa46dd417497bd2885b1cbe85ca91a1e8689468d28e900d10068a068d836e81b3406d603152177917dc2d3e14febda71ed9a2a3c146e3dbb42700508d0800bdcc46bfa1b010d828d865ee401a200d140d17068d81a401a8e069406ab0c691118e8887022ca1090099226de3634057542ba21565ed2435fd0d8086c1434401a281a2e0d0f069b836980db20694036f043c4861c1ea5509e8c2e04470315928bc8dba43443d3e853fa174913f6396802ef2f3ed0d828d86468b8346c0dbc0d565e6f05d25cb606d81e0d4f4f90d100dba0d910c5686fd0381de3244e840800890f453fa15017ad084680234811a811ac08d7024803a7c1dde077c03bf03c1c1e1e078a040381228123404b81eb92216c7afe86800683015201e2e8a46789f3c791e048ee4819748c5643152185438f01b25484b2369d0cf20cee2c110a7f42a02f1c90a300a46029083c5d0ef48d06179d9e189eb22f59510de508a78285caa0800bd171e3c8f1e07ab43c141e04815d50ae88ab62c1304004487a174919748525052701238198c3d3a02baa15d1156c3d3e4344036e818ac862a4d92a2fb81b4e86d643450346c1abc0db7068d018812804206a080085d2468783699e2c4100114fe85d247ff835fd0d8086c146c321a200d140d17068d81a600d9806d106d30351c0dbc0d5602e48177918ac862a461702fb80bec0bef026e226dd1476051a051b81325080408f616ad0400453fa17490d020682068301520152c3cb21e79ae5a00bbcbcfb46bfa1b051b0c8688068b8346c1a1e069406ab01371137484d0040d2105008c8f39a080085d242baa15d1156c056802fd05b1c40d410010ba48cba43342f0501b9c86e843440345c1afe06d402baaf1642ba415010ba48a47075703be81e4c07c803e603e7c0fa40fa743b62e5a009720b6f052301779799c89ff0b8c21eb9185c39a808ac06288de1215010ba48d7f4360a36190d100d17068d8343c0dbc0d56158d813711edc962605f78267c0f5c862843df230b80f488a5e080f237780ddc3a90206b040042e922e9c184e055a1e45815d51afe86c04360a36190d10068a068b8346c1a1e06a50366036981b6c06e2068f81b180dbc0d5603142137171f009ba4a01858980c9204d444c30f11d0c408426042702c1c5ab4100114febc7942baa2a581afe86c143440345c1a1e0db6034a01b7808c888c743142221c3e6e206a0ab450860ba4bc1a46bfa6518360c1a800d74642e0b6ac1d20df286fa4376037780e0006fe67110e5e472fa1bb01bb60dd70380037ede30c16d59c44241978be241e0802a389091104004487a236811b64f960b800c76168f0ab602ef215a040d4109440d435181a9e0dba04dba3159185c13260800890f4234811a811ac08d7048d3c3882ac85758487a309c20929359449b844882c907829e16252051a6e8d3a43440345c1afe0dba036a25a19e1803c5d16de301918080ed3538f0061573bb0a7f46830ed8876b07b3277c2231e7850a74646131c4089e03c1f86bfa1b0537768688068b836981b9c06de330f040042baa15d11574527676c4f04a080085d242baa15d10ab40ab677f91c40430abc0f82e92ed6072d0177a19748d16544ba70d51a2e061c397105d2465d235fd0d829bbb43440345c1b4c0dce036f03159184e0615362b056677f52bd05e310565209b2403092d04004487a29fd1ffe04090205010f810fc087f0220012481d7c88060203027edde8c1749197485de45f70187028962b9e0c2a337a0cd10d26434a21a592b608688068b8346c1b4c06c106df9c7182e9232e9174e0bcf0310233b86574ef2d0b2a0e9b4437a816834403738a51c29fd0ba4bb8b42a401468146e3bac45d38eee026b00e9b4e9e031591b76868a036302cbc284c93591d6f05d2469321a512b608688068b817a4184c06a50354826dd324e13520ba48cba42ca83a6d26b08d264693a1a510d2c95b0434401a281a2e0d1b06d3037381a8e06a906df817790c54861c05f7819a1136e8616099305d246dd21b790d100d1706d301b04e0f4ee1529468dce43440349826b050ce76ee3b7a469321a510d2c8688068b8346c1b4c06a906df96dd89ac0509874dc165875bc174915bc3b425db5217a4184e09ba475ba1aa51a2e0694105d02cbc74dc31592b600dbb505d01a281d3686c609ac9d3b82e92ed7018ac941f436f22f5ca21417490bd005e909fb857582e92ed5117dc0bef26d905d2431526eec0dbc8574468b817e89bf4174918ac945e46dd21b790d100d1706d301aa40bbc85fa09b93b295d9f8ec583154174919748bee05f78187009b88d4f435421aa51aac868803450345c1a360dce06bd81b781b0c0668462b22b9d0c2ae6a60ba485de46d321a201a4cce0e0ba48cba45f7818700bec04dc46a7a1aa90d10068c06e701b980cd08cdb195d0dbf468d81a599c1c31590c54b9db030b019e4bb84e6edd86416487eb41001121e8a7f42e9232e91ffe3ac04204010f808800492076302018080c0916048d8eb6018ac862a5ced81858283005de46d32369d0da886d5434401a281a2e068c069301a801a9e06ba035301ad40dd006b1105d0137113748668426a21304138e0cee033d01404152e8510423c0967853fa17491ffe0dba46dda1b790d10068a068b836981af606d0035481b040bbc84dc42fd02b9d73528579132e21564729e8a5b16fd0fff1d038ea7c0ff23a47062b218a90c2c0c2e1d4f810010ba48fff07cdbab182c9075c9ced850602d4205de46d32369d72d0868803450353c1af40d7f0353013711374ba5402610e84426a417491974ba071d282316818b6066502ec0198474bc04dc44dd21308751c3a841fb70401421cba5a8200230b818ac8dba43440343c0d98081a4213021385abc15e4165e07745d39a36e90dbc8dbf43440345c1a360d0f069b81a94274c06961d2a0520594b4100118ac862a42720e99c10348d0f468b21a201a2e0d26069d27d782002109008c48d2643440361c1b1c0db6057739868354a345c0dbc25df18ad0876103d0a7f4260829581374abe3141d0400426e226e9133c58460ba4ba47062b218a97488396802ef26c9517de4dae0ba48dba5cd413908487a174919748c564315230b87440b9db45f782fb80a480a4e048b8123809b88d4f435421aa51aac868803450345c1a360da606ad835ec0d420d861ce922b9d1ffe05b004b3a2d780abc84c23e55040042e9217791b4c86d643440346c1a9e0d7a06bf8346809b889ba426102069109c0ae745af055e82a02e8281f1c8a3e1ef705404290014883db41001121e8cba42350235811ae049003c48203873d28da646d3a1b512c34068803450345c1a9e0dba035301ad40dd004dc462b218a973b60616026a2425919dcc4fe0ba485de5ceda36e90dbc8688068b81b300d5204dc42fc817e85abc42590cecc6520ba48cba462b218a90c2c0bef030e151b85fd831ecc67417490bbcb9a8062b218a90c2c090f453fa1749197485de430e02fbc09b88d4f4354a1a201a2e0dce06bb819a10a480525152f090f42e9232e91ffe05b905bb83ae81e0c0fdf47f3832fc0cc4399e02ef2e6a018ac8c2e02c907ea859b855e8200236e90dbc8688068b8343c0d5204dc44dd21340b08c10010ba48da646d3a1b590d10068a068d8353c0d8a06d806dd0363c1b6e0d1a026e226e918ac862a45f78e618103484c21cc10c2f820021090109c099b31dd04004417810502bf41850130c4dce0a80886f0b9521dc11a1e8d1a4280027fc0d100d1b03d4a1ec51b7406d6062b218a90c2845620aca297d42ba2517c6c7410011b4c86d643440346c1a9e0d7f068d013710ae8a0dd2c750cb75cac865c865bae55432e42e9919768c9603262f2085d3232ed0c780c7602f2a192833641001121e840a021f021fc0ec00ec6075323add185c04e846ad2356d0d10068a06d3036ec2b72315a1b7486de43440345c1b4c06a956370c5643152185522f429fd0a9213c84a8b062a8487a29fd1974886f0573a35fd0d8086c146c326eed0d10068a068b8346c19dc0d37035a01ae00d280d7706ab01251290208c7454ba26e9094c052e4282b13f86d321b590d100d1b06930353c1a34dd3609108cbb424b2381d0de40e8f0336231d80b8016820e828e87437601bc81bae070006ffa0b082e92bc8c09b899814200213712806bca61a6eb1b943440309cc40c100114fe854042e92e2050aaa0556055703abc1df605d607bf229b871300f5e59c88e3692c8489fe03d32c84d088c0c2e4a0b048845d32af405e308b2702ca81f551db6b8c20a408e30d128c04964380a1c096a4e8ddb06ef02ef81cfe1ec54653217298b2ce2b9c60ce2ac69bc243d14fe8a97435d235d90d788688034501a300d200d37036c81a541b7c31a4424a23159088a0444185f0a7f42a28e2a10d100d7f04378ae78487a29fd19748d3706af81ad06e98049443152295c19dc0501189fa11d8090c85a46927090f453fa423d1b748dbe46dfa1a200d180d1b069b8355c0d78069602ca83b6d29020a975bb1a115809288a5a04dd82668c59c1001121e8a7f42a0217496700339119ce8d5d9153c378044970df1c7058908f461f014e024d60dba46dda36f909288688034501a301aae0d5f035a036981a5e0d66035e0e1080bbcb84d054ba129066d8991844dda13800c2837fc04cd064100f6c99161840a283918de144f4413846e9c1ca323c121e8a7f54c3212a4129e336c589fa26ed14ac1406121e8a7f5c1902a5d70728c8e02690a6190952646214fe8540476ba14001e8eb7fc052b07b68487a1749094a04a411d5217e4c8c4243d14fe85405be005955092884e0029c8df9c65e037fc1be52295831f60a974252813046cf4840042e92e0010d100d4f06ad01b601b7409ba4c76a18a918ac842204cf830b80bbc8da7436a21b590d140d17068d836dc0d580d1a0dd91b5482e9236980bbc8c8e51450401465da11c0121c8dfa46fda1bb01bb60e2703a201bd80e0a0e2e0503819b1142c8b860251216540b24083a08a10cbb430a031591b748dbb434401a281aae0d5b026f0c1e06f9484700487237e91bf686ec06ed8389c0e88070507170281c0cd88a1645c30130009448441139f0540476b227fc7ad4243d14feb7921be005204092885396f790d3758dca1a201b74dd7a6f4031b91b862de85191e04004487ade910c38062a4e1a8a6191b748dbf42548253c0d100d1b035a01a580a2488c744632269cdd9417490bbcb71d1b4d05926e2705d245d38dd7418ac8dba436f236fd0d100d17068d8343c0d4a06a9034b34308487a29fd211e85380935836e91b7c8dbf4a40812510d10068c068d811581aae06bc034b0dd8c54bc1001121e8a7f5b55816546de2b73c5b9e8dd81211e926b0937836e91b7c8dbf4a4081a200d180d1b06ab81af00d2c0a975bb1a115808a80494440d210c886bccdb1118c84e21377374a5bab831590c280c2702c9015010f5089fe0f610dba436f236fd0d100d17068d8343c1a6e06a9034b052055ff4243d68c212520a808f8e47ada27f81e8e861404c303159388006de4b838345c0d5240ee6b8629fe121e8a7f58dc8cbc029023734429c8d76824a412210ba48cba465dadc286e188946024b21c011c0e8592037601bc81ccc0e8f03362dc4d6e2e062a433c8187052f685de434401b591a4c0d4f068d834695ff436e90d10297b45c7179e82a023d6d0f8089fe07a3a30b84782537a121eb5dd0929090f42e9232e9211e939c06dd21a200d680da614bda1779171c0cef1b7ca251809288b276bd1310246ef01bf8090c8476059383dfd09a4144a6dae090f453fa17491dae87764537032186db6908f461f036e9530c8688034801ad01b4c0daf02ef213480a24894f63fb165542700cc4568e4a29208008a7f42e922e9c0b2a0ed745370daf02caa8614062b27100130c0dba46dda1b790d10068a068b8355c1ab606a9026f0273d137498ed420818f88847a30f81b7486de43440345c1abe06e5076ba1dd9190c0cae51da2a6190c6c050102d318f6853fa2c9c6c2e368542f30cec0090c84761ac5a25186d34908f429c036e90d1006b402cab3b38487a29fd6b101655430a031591b748dbb46df21a200d14068c069b8355c1ab606bc024a2137814b40a97449784e88487a29fd0a80b1b919780d8e9128c04945b3c0d9b114dc0ed744ff8f5b82e92423d187c0dba434401a401b4c0daf02ef216541dae8c8f6823090f453fa595514b40a9744978d9591b748dbb436f21a200d140d1706878355c1ab606a9026f040916c800f5b5a390f5f82e9218a918ac861c0617017791b4c8da7436a21b590d10068a068b8346c1a9e0d5a036c036dc0d580d1a0daa2cbc50a8089ff076ba3b792e5404c22dbd048842a022e99092c87004380a1c091c0c859203760376c1bbc06f006fd01be00e520e7b073f8393c090c85781ac5a2ef83d8a8ca642d60172808fc0595076ba3b796bd2b47204ff08fa462b4243d09108a7f45d3211806b9e31b91978052046bd0049444a3014e4092c87004380a1c091c0c859203760376c1bbc06f006fd01be00e520e7b073f8393c090c85781ac5a2ef83d8a86400653216b00b94047e1af4a13c0687e861c0315270d46888a61a0c48564a121e8a7f42448d768152e8a57052d0d77527380f7f44cd170f82e92c78068c2662614fe8540465d229b80a70067a07ada18a913fc31bf42220f47853fa17986760090e4243211b008ec358b44a30d6bd096435c2429c35889a2d8d6dd211e939c06dd23dfd0d100c8f06af81ad00a02c4fe0a80b461062b2309c0c2835b044ff33f282c907a88487a29fd0a8085d2465d212511a6e869c469d249ac0d10068a068b8d6201a9e06b206b781ae81b7406b5068b01ac00da8062a462b233b80bd20bcf030a0d0e50a8a050902808c4fc1eb689fe1e8f0488465dad49824b429fd0a808cba42a0829b80cf40f5b4315227f81b748dbb47a3a1a200d14061404c30355c1ab6653a121e8a7f465d2af405e308ca705938d0ac0b2a35135a90217986760090e4243211b008ec35604543019e80a72344e688d090f4244229fd0a80b54c4244812c868c2345b062b2d025184e06141a938125914f4059203dc265943196afd6121e8488453fa17491974b527024b2251809288d37434e234e90b24068803450345c1a9e06b206b781ae81b7406b5068b01ac00da8062a462b233b8184e05e905e781850687287c042a28c4fd0a121406197687024703a37780de413634747a3eb8487a29fd637214811a8c812510a72d45e121e848963e9090f424a217206364d0fe0802890f4244229fd19768ed7476f2169014dc0c8f1a4982439090c846c023b0d36069ca31b9024a225180b90049654c321c010e028e064703a1648186e06ec06ed81bc00de4074106fb81ca41cfe0e4f0747823fd0af0066c442b010b018ec197d162f34d9062b271001b7486de43440345c1abe06b403548c4fd32561406184e6fa6121e8a7f42e92d2390a8a092f024c0d311699086880359036e818ac85e905e781425a314361c15de059219c28edf820021749695e062a4e1a836e91b768688034501ad01b0e0da603630144915de05de44d3820690b240edf455b057e8200217490c3805de46d32369d0da886d5436b21a200d140d1703460346c0d8a0d9a036201b281a340aef02c903b7d0afc8559055b0166810348acf65750ba646fd2cec10dd80bbe6705090f453fa174968ce32f0054ba24d814ae0a5a024e0d1c80c548c56430e017791b4c86d443440345c1a8c06c5036c01b10185e8aef02bf29fd9156c13260ba48dba436f21a201a2e0d0f06d301aa42e5405de44cf84dc82f30cec0121c846c1a2d8239c76b4243d14fe8dbe58dfa1a30126c62da14fe85d2452b82a5d1aec86bc434501a301acc0dbe062b217a4179e142614fe8cba4537019e80c54859218dfa11143e0418a92a2c12521b7e84a9068d81a582e0e231e0ba485de46d321a201a4c0d4f686d0a7f454baabe42974369d0dac868a068d81a981a342bfe652d0d0f069b848142902ada614fe84f00847a30f80a70126b02ca836e91b7c8688034601a401aae0da606d781af0121e85d25a04817790c8c31b242e40125168200ed7426931fd853fa520427380a9747bfa296809a464a214fe85d245d3817986760090e4243211d80b2a33d503b523d6d14dc0c8f059b8239c1eb4b3e219f8a1a201b740c564613816483d84243d1a6e0d3f035f01b200d981481024a216680b90095645aba229c0b24329715af090f453fa122409640a5718f002a5d0d748d7743440345c1a1e06a955f30a7f47ff8423d187c05380935849201b7486de46df21a201a2e068c069f8355c0d5c06b4036401b300da20d9f035e02cdc0b3433b349ce0520463608b67054bac8485e6c8a5a0c860ad7876ba323c1334144a09108ba6465da37e90dfc8dff4376037780de40700039a81d101cce0e87024b217950cd88b9a0f64a80782002243d08d2046a046b0235c100e080e0245024686328b0d860e3100e43a221d191d1e86ec06ef01bc81bf40e0704872122132ec8196184e055a4a0b20ba28672039473f0ca68593816540b240e9b475ba82e90d2c9682468d818701b7e18aa0d1006b406d306604289410011434335c4204810299b54423d2828649e0ba48595074dacd880bbc8da64344034999aec18700c548dbf468d81a58164e82ea08008b0619268cba466462bd0178c2329c0b2a0ecf076d82c9c0b240ede476faccfd0c3806460567018a9386a1bbb06dd25ca80d100ae746d782ad857ec2fda080085d2465d217794056289706d32369d0daa972a034401a280d180d4f06bf836e80d4c0d9a0365013710c5484d44427019e416ae8b564573a16702cd415012c84165542700cc711d9e89ff1e35054042e92c6e465e032f144ff8cc3c0bbc8da64344036e818ac859247d3061c0315236e91b76868803450355c1b0e0d5b026f02bbc121e8a7f597da15040a72049442c908fa4374e3b7e121e8a7f58d92172009288a5a054ba24bc0930265c37d305950ed505d2435d21af10d10068c06d3036f8cc4c10010ba4b2aa42ab02abc1776080f02ec83d79659032dd0a40b2d6869ba1a710d10068a06dd03668657418aa14fe8540596101e9913fc2bd01949214a8164e0a974b8fa1ae909a886880d4b0cba433c019e819ec062a482a0b57995b8cae80c548dba434401a9409a80b272e3f0cba4677019e45abc29fd0d988d9b434401a301a9e06ba06dd03538152e8c56426a0271c4db417491974b267433d01870651831b902ef252041b4c8da7436b21a200d140d1b06930353c0d4c0d1a652d28990f6104004f9e25c1c2ecc13520a808a7615fa01551090c937d1c7f040042a02174912ec0977078d229d8650698b729030a7f59380af40164e059203caa3cb931da886f0354a58e11a2e18d346bb83778152e86fe02950afd02434150113fc078c4c76a1aa51a2e06de062b230b8991410010ba4862a46dd21b791b7e8688068b8346c1a6e0da6035481a58290231fc0487a17490bbc864619280a6190b9031f609290a7f429c8c7d98ce429fd211e8c3e029c036e91b768dbe46dfa70d40d10068a03460346c0d200d37069f8355c0d5c0da606d78c7e80d8c06bc034b0c84129020a97590e81001121e8a7f42a02c74963608b8e052d024d8137608c64a34022981034881f0821237780e103102453b975382002243d0ba4855505570c8480928849c049b015f80b243eba0b90045612ad288702e9217790800854058e921918171c05c818fea26981034881f0821237780e103102453b811f0d204c698200425d812ee26da080085d244bb812f0c59c17496398040042e92c7800bbc861c0323018a9386a0dba46dfac6fd0d100d1b0221036bc0d2c081a456b02fd908445d9a121e8a7f465d236991b4e86880345034980d740dba0348818a96348867a2d4d0a7f4a0c014e0636423aa55fc202b93a302e3c0c3c062a46dd236fd0d100d1b06c7036980d2c05de58d0238586dd236fd0d100d1b034801a598d2417491a6e8d3a43440345c1b7406d43313061c032323aa8487a29fd24d6108f429c0125129020dba42e401158a4e42fd927fc64620800846444632108022cc10010884081a42b51fa182002243d14fe8a86029c81251087c087e118d04004487a32e9102c08170234811a811ac08d7048f83bbc0efc08070407012281234317c433c033b819de2bf8064781919015c2598240c17491974b15b03152423c0c3c0679030e017791b4c8da7434401a281a9e06a6035a835f81b34313f026a0c59910b6137262bcc1c61976a9850f9c0b3e50cd886fe42e01e2d85aba2b5d0ae213720ba48dba46dda1b791b7e868803450345c1a360690035a01b301b4c0daf06b301b840d5206c106cf81b940d2c05de42fa01870627e0480189e8bdb5838c29fd14dc14421decb12803bd2c349194e0b37053fa3ffc0c700b6742842283d159c054505aba2fd9171e04ce026c81164118ea2220a808cbb42820c3681e2eb114081aac0591bbc070203a301d286112066c4243214c01bfe86f2074381701414c216c61da30f4077fa2b3811ce0c7b05aba2b9d171c0558187d8121508f8310246ef0396c0e60c3d609108cbb43810399c0e8c04964a4285d186fd237ed0dd80ddb03960397c166c2d1a6014af2d463d018241bae865c437607418200a12210a8088fe064d880e440641ec54242a377808e00472038101c20092c881e453b82e5c109e12ba195c8b370c730a7f42e922e9c0bcc09fb186803c5d16be7b3a19748ca7184c0c29c0ef484c417e321a200d4a06b406e70c2b8212cb0bb0284235990d140dbb1859218a9615259920ba48fff05e7831bc18ac86de468b8bf841b3e2d9e0d500dbb0c76a423c26a429fd2124852c06dda5ff9840c29fd60fe32ea174c8cbb4f1da239c121c8dfa46ffa1bb00de4073503a203a1c0bca864a157d2807853fa2a1c0a8c14a346e72373d0d10068a035901ad46102077a4f1e01440602c3bda09108540423e023ec092cabd0452f82a68ad54174960e4141a0a820a6e03342424918dc0dbb4bff0a0f853fa1850131c0a5631550a7f44fdb07185eb0a0f853fac0ec60323010182121478146e051a078ba1de91dec903546ef01d1860c2b04d3d9d05d2465d232ed0bbca02b06d32369d0da8868803450345c1b740d9a0374018a93ce20668466d019b1192e78ee080285f417ca21a200d980ace17c8080e4406404864b18180297cd2be510d1006cc181e0c00078bcbcc4f67429fd0a8085d2434003438201c9eda478ba1d110e8c8e8f45d3814780dd80dde0379072e53d960dfa0703862f40cb0a31a06e3a64fc77b41a650d348d3643440345c0d180da6036f01b092d0c1630602030113d9d0ba64473878ed121c8c9a51352f6a601d0a7f42a42f8d980121b791a2e06c160090ba65796a1bc53f1c86f2064d166882baa156895943159184e4aca5f2c2f9a42f30bfe8166e2f575fe10cba435a21ad51adc868803450346c1b740dcf03672fe58593832e91dfeafc117e1078ec0ef4afc64344037385fc2062a48490bf2519dc425a14fe85d246dda1b790d140d17068f835980d8c06d00354814210a0c89ba45e7817a818dc0a560dbb821bc0ecc84480597816003c0c18a921241e71212d05d24359036e82c0c14220c80bef60d98868806a78bda84dd429fd1ffe2fa9464d03bd90a2085aa42d4a159014dc05c942c9016540da2878143b321a200ab4086f06bf857585d3218900bca87354376037e81ccc073a03a0816a5121c860a05c701971167e17460ba485de46d321a217ca41749174e7b3e1b74062a4f5e07a5c77fc19002d54125911ee207a14fe85d247ff81a040d040d0605438151829468f1746e72373d0dd0868803450345c1a9e06b206bf81b800d6a0d9a036901b505ed605de57b682cdc0c702b394f1da1900f644174910b6bcc20bccbda610dea2225e982f57028301de911ce1e3b4487219001bf48dff428801bb00de40ef6439a83a1c2a26a6f62a4d0540426001310130c077a43bca239c18f60a5e0487252f0286415010ba4885b04dd2130017ae04c404c3015d40ef48779477fa239c18f60a5e1796a523c28641310c77c1a201a9e0dba0b5184dc865d23ffc0b5485a8467785c986439e22826e217e40bf416aa0802843a043b881e825c054084cf081a84c381310103484d00bbd1633174d0400442f8219c40d417950c7419b2121e87ca077f83f1c0eb41252181c1f86164e058c172d83c5c1f4e07fe07fd01e840eca07e103fb01fa55c660488453fabba90a90054a0a51a37390dd08688068b8353c1a2c06d4177dabbc52f6a12225de4997646ef038981c9c072a073381d180e98ba4e09108496438021bb01bf4090e44738ac6c7bdc12210a80ae841767012590e0087014381238191c0e86ec06ed837780de006f206fd01c780e2406ee038703a3c121c848642aa2239827421a6702ca93b48200a243d14fe8540465d2251832ec8dde037d01c201c4c0e3f072701ca81cce074603a6015510a542e93427e027e809fc054903daa1eb10eec8b9a045b85d4831a68b2f02e8a233d0cec0fde45bd81104112c04ea040f227d91bae8c370376037e8121c846c174d031390c2a2e3d0cd1090f46dd236ed0d10068a069b834f8a4bc1654197693b445cd068c50ba288e605bf81700121c85780336237e90dd80e7e337b048842a0215302f6a0401424421501174c8cbb424b21c010e048e074376037780de40dfa03a401bb81cdc0e8f048722398103c883f172e816540eec93b449ce029ec0cd88b0602c9017001fbc9a96144ca17d02f2c29fd09fc6d2214fe8d06059b8b8d85ca88791171a07ca8200229fd0ba4ae4244bb025dc0978097a03a803bb81e740f3e020202eb80f2a8b5f0c4022a38c44429fd59ceae371708213f96d1c37390dd28688068d81a781a76525e16be1f560f300fc745aface78244215011976a93a14c287ce059f28dfa46fda1bf91bfc86ec06ed837780de00700070701cc41d2c06f6071b01ce01c7e0e67073b0125911f40b970bd5817450aa884ae45bf817005b2e19b20802848856960b684092c87004380a1c091c0c8e0743760376c1bbc06f0037901bd40df20dfa070f01c781ccc073a073b81d201bee0712071d01ce41cfe06ee073701c381d1e090e42432b3e411ce08e6168b8b4602084081e51d6020fc10ac042c02c90100114fe854045af83bfc0eb40fc647b7a3dfd0c8a2db742a60b71c1e9e8452052b030b8119e0c564e2003b791b76881a422301a28098c997a0a808ba6465da18900b2a2dba453d819b10ca205c002e8a6a580b126a7e137e0a7e55e92a76853fa15010aa8852a02ca83b7934ce0f5f4935814d429022470054ba32b90d788634031b01a3028300dbe0c5505952e65137f0dbd054044a3065d91bbc0e37073388e5457c4852a02a62d8b967c0299d11ce0595058b022ec0b100451067fa2d690c9c059e3677054042e9232e95a2e2d1816ac2634d14bc0532033b0900d16f60b5f077f83f191edead61062b218a9184e06150a0c019a148bc0f5f46e72373d0dd09f960d4ea1a200d140d1705f7062190d740d9a036901b2408ec190102cd0b57865d236e91b7686880345037380dd40668430aa98785af81001121e85d2477f81d681f8c8f4f4617031591b748dbb434401a281a6e0d5706e70356c1af606c6024a2223c09d084e9426f2b4e5585c8b7b02c0220bc17ae2aee14fe8cba4533a3dbd19b405c004c7019a10ba29418029c01908171c8eaa09108a7f42a2028e8146c0655168b0125932ec8dde168fa2dfc585cb46e0a80abe2568d2297816be3dbe5a2e2d0d45af8fcf85af87e6838021c090dd80dde06fd0243911ce08e6082107b682a0232e91976997655f1237780e8c0b5f07b7a3f191e9eac2e4298030b816f6066c462b219d81b7494491b77105b08030ba6431206901162c08bb02c40239831c48b5a432702cf80b3c05e54d9da4ea009d80c1617cf090f453fa32e95842178604fd8b22459b48524052701d541dee0f9e58eb090f4244215011974aca742dd02dd81d740f0603f883f1d5972acc1024b2af8914bc07b95239a371d0dcc868803460343c1b4c06aa56370700438121bb01bbc0dfa04872121911ceb176091087a9565422cbc16fe07705630021bc092c87004376037e8121c88e703dca1304270e91ce0b2aa63a59488f0e0ebe07e68244215011976ac8c4473824391bf486fe4376037780e000744024b2b0b916f60b7f02e00af890cd88a5e033b0a0e458a60eff58852c4f077f8b1307b7c10010ba48cba42aa815581f1e07d807dd01f5515cc9bbb46bfa1b050d848688068b81a301b9c06de0373187282c9012211f2cac66024b21c010e0486ec06ef037e8121c88e6082101ef949905cd60a80abe242a6093215eec1a880d78642e32ec8dde073399ad83dca239808ec247348210371d0f8286880366019142d4c174942729cb945d39eda8200284e5100ea9d248e686e5468b81b780c548c5642c903f1948ca061532790488453fa150111ce090e46fd21bf90dd80dde038001259128c2c2e45bf8af8914bc0f4f44fd0165458563b7a0a80a403429823d882a02af891f8c8a5e029802c181e9ea421461701900f66c1749197485dc031603168198e0664033283b180f1205d8033083f3d0cac8dc74372a1b990d100d1703460343c1a6e0db6034a01b780d842c0502ca8774853fa13f822a21782431527c6c31047cdc463c10013e78970704cf166d87ef22c7c3bb418a9282892be09a0206a474e122209108540423e029d89fe470d50fac2e9913ee8cff45ff89af82002174912ec097704bd01e3931da85064bff06a891e0217011ec432ed19cc06740b450540432c25cd40cb28640064381ef932c0047c03d2229791a6498312e5c227e09108a7f465d21254125c2af2434081a081a0c0a8702a4015280b182b2f55c983c5c1f4e07fe07fd01e840eca07e103fb019a11b9c86e843440345c1a9e0d16036a0aebc164e1fa615bc0540552faa61453262b9702aa2ac6c1ef684700487237e91bf686ec06ed8389c1c5c172a04dd2137109801626050b2a6003dac1221093c04a1049fab7295b3011c4121c8dfa46fda1bf91bfe86ec06ed837780de4074403a48399c1d0e23ee56f70a0f4359235990d10068a0687836980d50ac6e174c8cbb5403832d90bcaab3509260a3c8327c19b2121c8dfb437f2376c1bbc07050733861b425144814acec1191118e88872de5040142442150119768735439b239b91cdea93a03760376c1bbc06f206fd01c281c3c071e073301d040e240e3a073f8386c0de2090e42432237c08e0093e024f024ec103ca7a502e8a83d50aa888fb042b033f832fa867102c488f9d137c899713bf0f0e03bd264813156425a09108540465da128414cc14980ba30fff07f781fe41d7c0785079b83e6c1f6e0fdf07fb2528d1b9c86e843440345c1a9e0d16036a0ac3056323dda0800ab120ba5040042e923ffc55f2077242ca01f953256172a02ef21371137484d03253054042380297c121c8dfa46fda1bf91bfe86ec06ed837780de40e2703a2038b81c7e0e8713480554863b866c82e92a1ed3e7897070268026e90988177a09108540465daa9910a98049e02508297c0a620a66049f89174121c8dfa46fda1bf91bfc8dff43760376c1bbc06f003790375c0e22072c039a81d101d2c0de6072f81cf80df40e67039203a1c0cd88676155d21005174caabf4fd7a19280bca8609032e217c817cc0576441f1ebd82d202cd80b4285a2455f8c7f82d2029fd1ffe0b36153b03fbc0ff20ebe03c283cdc1f360fb707ef81ea91eec87e544fd01630174c8fff154aa2d7c16bc0ff642d1218f00bca864a065ba2fec26f88bf7027c81ec954ce077242c508cf87ff8a9f41fec85d245d323ffc0b4285a2431e015600bca85f4032501884196e8bfb027c81ec924de161a0b95017790c28507e0bdc197214fe85d2451d072e5174e1d85430b23ff82e605d189c0851282002243d08d40f0e078ba1001121e8a7f42348235c1dfe877a451d1dec87ff8a65427382d9e50dea96d02d20a949164e047102e0824391bf48dfb43760376c0e58070503910397c0e7c0b36332d04014487a122114fe854045d3232ed1ffe0fef03fc83af80f0a0f3707cd83edc1fbe0ff645af81f9508e2090e46fd237ed0dfc86ec06ed837781bae0e1a071381c700e4a0728039601cc80e6a074406f30387c1cbe073c039f01d240df40e3f059b015510a68299707eba16305408081e440f81580274205a145a3212800b8a0632041f219b117cc0a7b029e031fd0f648f864282049ac286c8a3603228125109a21f3b49c18cae853fa3ffc107e29f8427e027e809fc07b243d521dc9116c0897119f090f42a022e9919748cbb47ff8a76d0a7808fb053b019b10f648cda02e28a5fc24d605a242f2a125118fc05f404d702818353a21ac433421900187c05c8530d090f4244229fd0a808cba465da3ffc1f0c8a3603228a6890cec0669053d81ec9137e126b0a1b2125108f429ad45bd812804c1807aa46170223818aca65c46dd236ed0d10068a06af81ad01b0e0dce06ad814490a208aef4334240a509a40501461f991682d0a1689157e0632063fa32b90a080dc743440357c0d6863de174c8cbb433622e7c14fc85c514bf817950ad80622022f292e855f017102d0c36794d2a367e1c7ea97046ef0237c0dfc243a509e87a943f5211183b8432e90cd09418315b06340ce12461197507444fa621bb008fc0dfa090d0a76140f13b8031f0b47861d015942c2c174919748da606e7037580bbc8668430e033dd495e0c8f1f1d0401438f2412071fc10050a808ba6465da3ffc50da0fef03fc83af80f0a0f3707cd83edc1fbe13a114660a3905262a93a14a28a531192c0cb7465b22f6c0bcaa39205fd0155119fc1f38040f211f8f1ac2e99500ca93e065ba32d917b628950bcb040143a0a3a1d0dd806f206eb837fc82242e990c98273f147c85e5839aa39b91cde86ec06ef01bc81bf407020378a0b0947a8a019512ca4b20b220578162f04014244229fd174c8cbb47ff8a3dc51f205e5439aa1cd91cde86ec06ed81bc80df20dfa0385038781cfe06f1048721219103c846c0238024ec107e0856047d83dd9119e0ca607c3214640ee48cb64319019c4132e09df03d52130414ac05094359235990d10068a068781aa143dc18e84f1232da4e7e2039301b28f342c628ec8c06a1501197686fe501ca377819f64db60a808fff032508e480aa884710f1d8a334487412210a808fff049f024391bf48dfb437f237fd0dd80ddb06ef01bc81c4e07440717038fc1d0e0554429a0a2dd0b18269013540f7682a02237c121c8dfa46fda1bf91bfe86ec06ed837780de40e27039a81d101bcc0e2e03a4838fc1d0e0554429a28b5865da171433641221174c8cbb47ff816304d200f765354019b1514a05e5431d0a0a50cb884a005ef14a4863b280785938ede8b318dcf82e9232e90d680dce06eb014490cd08bef19ef1ebf1bf528970902a8948b4605d294430a05d403c100110348a7f4b410221c2d24846242580520508b2869c4345069182ca876682ca8edb8743a1bc81bfe6036080085d24b838206950f6140307bd03ddc2ef410012e0e081a44c389ba8487a32e90928852607c783e781edca7dd0a0d267753b1a10050a80a81d440d8237c121c8dfa46fda1bf91bfe86ec06ed837780de40def070b838680e22071c039281ca00e6a0744038281d241c7e0e670743815515092a0ce121e8cba42dc82ddc0fd4a65c0f53054045d3232ed0cd227734325033f80cfc0a7b107aa32dd0b840bfa02bc01654117e2c5e0800890f421f011001d6ea65c1d4d0ba6465da19b1170c05d142512226c137c2829141385e5831d0493033ac16280b122823464d23f985d3229f909f48bff0ca48cb7863b850c865da9e945032866947bb27be540727d6863b28068593875a853fa34981a9e09ba44c3848f1096056760802a801447d820791bae86ec06fd180d89af8ba6865da19b108e207444f19090e8200a9fdd08fc23dd440f22e182a2a375e14fe851a051b87b693f6180d82e92353c1b7409ba462b29f64b954165476f41005103c940611ff0cbb46fd21bf91bfe86ec06ef01bc81cfc0744073383a1c0cd88b8602e8a31d8cbec10010ba484c404c3904d86138587468d45204232410050a808cbb4243237e90dfc86ec06ef0375c1bce071c03a2038fc1cce081e433621551170c05d1456d8162810b4948d026b0a7e8200a2e990c4805e5439aa1cd91cdc8e6f43760376c1bbc06f206fd01ce80e820e7f038101bc4121c8486459387fe4103c88fb065323fa82a022e99177c27731399a18e8170c277a02aa29e24196ca0390f62a1d05090c8dde037601c081c360e26071d8399c0e9405d14c9f216240c3009be47c7273f0926019d529d4074843a4a1d290dd80ddb06ef01c001cfc0dfb118d09d04487438f91c7e8ddb06ef01d241d0c124c327d048842a0232ed0cd223ba467d833e80aa88e3f4390237780de406fe039a02439127c17460a808fff07f781fe41d7c0785079b83e6c1f6e0fdf09d089d540aa8a7251c7f05340238a722853fa3ffc132e09df03d5226f814ac04c111f3a1425186e0d664827062a865d23459386a8d17030f1cb8824327fe4653410050e828e87437601bc81bae0e7e06ff82079090c847e047d8ca68200a32ed0cd8874443a2a1d190dd80ddb06ef037e81cfe06ee082109c90f62c37791ed412193d8c329a121c8dfa46fda1bf91bfe86ec06ed837780de40dd7071381c700e6a074406f301c141c3e0e2e037d0395c1d0e058c065da3ffc4d200f765354019b114fe854047ff828dc4dd08a7603d92451c0b8a04a2537b01f95273c26f303b9211307ebc2e993f5ea6c42c430fff09cf05ca80ee488970a4aa1ea9107e0c2e0a1b22ad8a0fc100509108ba6465da3ffc1f0c8a7e427809b35094005c603390339c1fae8cb6432e217f00bca85ee05ef020f813be081e43d521178478608cf0ee50ba64251211044d849faf5362017950bf80c760cb9063a0304865c87ff81f954d6c889e022601ea90ee484c1043785b4c290216e608c90a7f47ff818901fae8599444b81ea914ac04c10617062b909d284de49fe8d5a853fa150119768fff033b014f014f60cfb07c321ec93f5e051908a381f952e54099a026e2353d0d528688068b836981b9c06de22cb090f453fa150119768fff0282099e518ee066c429e029ec19f60f8643d927ebc24d6114703f2a12510a34172a04cd011e8b23c285d293e281e0a8084710487237e91bf686fe43760376c1bbc0dd7070d01cd40e880705070f838b81cbe073c03a481be81c7e0554429a099652f0c99761ab613a60f4294a6185c0c5652818aff8200217494c9e897604bb81e440f300f3a079f062003d0c3ffc4a52a60607f781fe41d7c078507cd83edc1fbe13a102c60243d0ba48cbb5254898580cd88cda11ffa631c174e140e024a272e50b8a04004200a3ffc094498dc422081a201a1e0d5706c3894e41fae844c044f011380ee487aa440f252040c28083f062b256c010348dbb44632263c0d14045606ad813784e7c15011ffe0676029e029ec39728f8643d92191009a45c96174c8cbb4312013b913b48ce72e5b0a7f42c6027ec080085d252fca15540aac0aae07c781f601f740fbe4a2105d2465d297550c58062e0332019941d8c0789065f065650cb2861206e3a1b910dca868803450345c1a1e0d37035c01a504bb204a252ef230b8926c3d5d112e24f303ba214b92384170849c80fdb46170f578487a32e94b40256042dc816e816ec0b77075d03c180fe205c10251283d5088225b403f5296fc0cb0a3a44a070309d282c371d0dc886e5434401a281a2e0da6036301b7815fea4dc0c5505960597816081f8e8770433aa18c80cb28dc74372a1b990d100d1703460343c1b4c06de03610481438e2315a121e8cba4292029380eaa0ef707cf095c00944a0f54220895e81f2c8596059781608113c07ca43b6219d50f488632032ca371d0dc886e5437321a200d140d1703460343c1b4c0d5b036f01b08240a1c7109d124c8032ca18c849aa067547b721431098009d70c5707a482a0232ed170c05c2033623e590a780a7b126401ef9137e0659432c219104a4019600f4924d802a0217491976a54a45c3019b10cec0a7b067d872e5174e1eda11d208ffd427206584c5f21b9535f20688068ba4b682e92128941ea8441066d08ffd174e140e0e5ca63710d100d87129c816480f02213905938fc682002243d1ffe0c27062b294151b7684400577a1a2835f206c60368019650b00863516fd0fff078b83e9c0ffc0ff643f0816304a320b2742e3048845d321890170c04a0127225cb44ed429fd0a808cbb427e027e809fc07b543d6292c43bb493f81f5c85c10251283d5088225054309019d50c6425020cb30c56457f250646ddc1b990d1806c20573143482cb017080faa84a2507aa2b990b040cda0c9f26eed0c646d7a080084015272012890882089b044b820790ee8883f0a408206908c884110209180182442150119768b860250019b109dc8a7b137f05d246138177917dc51761e1c2139059387e682e922e990c640636033aa1848168e8c5649dc036e90bca868802fa139f86e3a1b950dcc8688068b81a301a1e0da60350835dc0dbc06c205938642d18ac862a43e524814d92c91551b4c0dce036f045fc753c29ec112e52a60ba48cba46d3037381bac13e80bbd0a7f42a0232ed1ffe0fef03fc81e141f360fb707ef8924509f809fa027f01ec90f548772453d8225c119e866c4251227bc19ce13ba0ba48cbb47ff891cd1b8e86e543440345c1b4c06de062b218a948f48ba706138185039728fd743d5219d8113c066c42e304a282a0232ed1ffe23ff48ac0336826d01eca0cb28658431b23a4853fa371d0dca8688068b834dc1aee1481152f089e02e204a2857b8c5687b7a3f190c6c0c272817062a51d5050c46dd46d1c65d412210a80849e029882439137c8dfa43760e1a853fa32ed488e8b271221285c51bbc0e6703a3091200cd88cda028f23ff82e623ea8244290d0092c870246ef02c9c0b24217147e3290e40cb0a3ff4372a1854b7dc29fd146c0a3a10b7a40d47b7c29fd0a8089460593816480b2a2171476f23f1948428cda11ffa28d81474216f47b7a8f2114ee053026dd054051e021530477e090f465d232ed0e8c074c1201a19b116f605d0033b033fd186e062a46dd236ed0d10068a069b8361c1b9c06c6024a22bbc0cd08445030a8aff865da399c0e8c13640ba31b8a3d990dfa073301d0440fa243a0c1432de301a8dfa437f237fd0dd80dde037901d101cce0e87065b28fa9197685cc063b066c82e085d183b4a30b876fc100511f60857027d0a7e8200a375c1bec081e447d88ecc53f48f691bbc05c141eb06fe301b18080803048842a028f391bbc06fe0243212b012b405544b9885d18244215011c7e0e6702aa2256c2e8c1bb80dfc04864bdc811f03db430b82e069c402e0f23be46ef197682a0232ed1c7e0746319304884f62a80e41bbc090e449f20f58ce80a7f8200a2439090c9ff9103da8eb010ac13ea0802885711ff062a467ba52806dd4375c0e0017b9092d0ba6465da3ffc0c801f150fcb08cc90bc40bc7066b81d840fe407f851c208e503e242dfccd6c80040b243f6a08028488438f238fd0dd80dde06eb81c000dfc090e42432239840cc207a2e0e11920910854042e922868466a2336465383438405685f602fc017e40c548dba4344034dc0d5c06c8036608d6d1bbc0702071f88d840aa88534053b829d8092c8f664497027b92208845602ca8ee782a021530468e234c423b011f11acc1bf82e5e410a09108702073381259094205d145c7016a1164e059502cd23f392eca3b9e090c8dfa43760389c0e3050ca09108540481aa297c1bbc0702024b211f0090c8dfa46ffa1bb00de407180743814590a1432da434a3fee14fe8b6f10d68ffb82a023ffc450a854e02a808a2c463085b803cd03f7d20448d0e03a221d191d1e87f64376037780de4064506fd0381c0f8285b5048728b18243415011ffe20201188a1fc11a1c21a51fdd040142a022e991ffe2301425f025fc0f388d0e080721e890e8a864506ed81e410e3214560910854042e9232e9451c22c54687040390e8887464747a1bb01bbc06f206fd038780ddc0e0704872121908d822c610d283e390eca0c8f1000819200cd08fde42ef236990da88688068b81ac80d740dba069d031590c240cdb066f818580f58a2d007bda5ee408e0125a14fe85190284a283d09800a1b04efa2a5d113414810eed22aa09110a7f47ff83af8457e0ff646439d3982442150119768fff065381a141a0e066c43a221d191d1e86ec06ef01bc81bf40e070487212194552864807c328008821429fd0ba48cba47ff8177940568da6436a2323c40020688068b819a11fae8d4f035d035fc1b740d3a062b218a919be051a107101f95165c21db0ee50fff10d2816d511f415011ffe07f403fd23438434a3ffa0ba48ba6465d232ed1ffe224642f2019a81d8e07f403fd280804492225e5136017791b4c868806dd031590c548cee0334218540b2c1fba44d2197f06438ffe8200a12210e828e87437601bc81bae070006ff82439449c121a0802848843f4274c9194e197f43a0a3a1d0dd806f206eb81c001bfe090e4243289310c90216d0f8d05d242ef283a5015c2db816de21390fd12233511c889051ffe05b51fbf0fff111e886940b6c3fda14fe8b6e05b7886b50b8c29fd1ffe05b803f822dbc435a3fba09108cbb47ff888090b7005bc05bd03aec1e6c07f05010017451ccc8e674376037781bae06fe0487288580f84903503dd288601fdca02b42fa1ec5853fa28e8f65c100108028a7f42e9219141fdc9ec54fa7817d00fc885de447303699103c851a0344020fc1a9e0d7f106e881a8200a2e991974a1aa425f025fc0ea2079a1010087640f208c8f10f98668831524dc4f9e4174943de079650d220ea8324029fd0ba48cba42ef236990da8a00103440345c1e5e8d4f035d036e81a740c56466f81468165c07684a4086600f9e4243d14fe854042e9232e9143421ac50d7080ad0bec05f90323018a90cd08dba46df233680d10068c069b81ab80d7821b4028aa14d00a980a760a2ca52fc1e36892e078f227b90928852c0252028dc54bc1c610e3486ec06ef037e842a8243a14fe851e3d9704864a350a2e87ff884dc43400fdf07fb2321ce9d417490bec05f80ddd9c338487a17491974a16b02ef236990d100d7f0362836e818ac862a467702c9c42e2864510b7a86090b7205ba05bb02ddc1d740fc74841216480b2a07ea43b822ad8f95c29fd0a808cba465da84e40cd09ecc466d0185814740f4f47b7a2978206a8dde071f81d18a43c1fd842721fa61efe87c13b8f047c047d9ff682e9217d80bf2062a46dd236ed0dbc8dbf434401a281a2e0d1b0687834dc1a8e06a9034b08561190e1d964270213906438853c3f4c32ed0e040e3f03a308504336416600eec94810200229fd3e789707051b81191136e88c7420a05bc90888132609108540423e014f0092c849e0aa90a7f428f1f3c856f1dc7864387f68487a174919748fff06538806c420e85b902dd02dd816ee0eba07efa32fc1f8ea11d42fa017d80bf020390315212191b748476034401b302d4417490bbc8da6436a21a201a2e0d5a06bf81b140db00dba0356078ec21048c5643dca7ca509bc89bb42ca8138420f41dc219748fff10100819114340c8f03342336841b220fa475f23a6d400274ee41dca0ec076f28004165e3f1a0a808cbb471f8399c0e8c055449b385d187ff81f950c9005d242ef236994002068806a7835fc1b74062a453fa14682e5420dd0b029b138200210d40aea882f13750400453fa17494172870143812381d1bb60dde037903a5c3d8a8e8f02fa017791b4c86d443440345c1a4c0d4f069d082e8290220be040d21468fbb4100114fe9707028d10f79058875a82e9282b90eb4864802ef236990d100d2604379358848727fe4243417491ffe209903f2a4e80414a85f602fc06eed023c17490bbc8da646d3a1a200d140d7f06dd036dc408e862a42b20620853fa174940e820941037890e8200a8238090c8dfa43760375c82c41920091085d242ef236990b48068806dd018a9186e207b42560256831c486ec073301d040ba28b3f196d040142442125911fe88df06fba651c40f481c4121ca067090d0a7f42e9237e9407286ec02fa01d101d2c05de428d1fa08244223dc08e2125a080285d25015a17d00bec05f80f62a18a937760dde037d01c08406420390487212194086a04e040f223ec1efe875440890488440f8237c092c847c07bfa1d50bbdc3ffc1d7c07e5490285748200a601908028488442b023dc11f60496476ba24ec467c2e991bf48dff437601bc80e6a0e873d850ba646eba1bc50dd806f203a0839bcf6141749197485de46d32369d0d10068a06dd037180c548cee0c9305d2468d270d51a3605f62c390401424423ffc3e9e9f8e06ef01c081c7e0e6703a301d303f5e090e424322c9c1d7c0fdf0ffa81dc9165c0fd7500087f981f0c881e423e1f3d82e9232e9191e06480334217790c2a14831b4d04014244211f8f9fc7cf440f41001080284884fdb87ee43fc61fe6040f2207c11be081a424b270d50958095a3f6b0fff047d82c9c7c34174919748cbb4647819a119b4066c4fed019202ef410010802890f4244229fd0a808cbb47ff836990da886d643440345c1a3606ba069d034682902081a440f8207911ee04964497011c0127c049e024a215510a6c0cfe081c017447bb43ffc164e3f7e0802883f300d0cba465da30dc19dc0cff093d866886ffa7ea90de4060807438cb785d3237e91bfe86ec037901cd41d0e05e543048cb7822a8b0f86d321b510d100d17035d036e81a740c564315230dcfc3417491b9c86e843440345c1b7406d40bc1862a85d32375d0de286ec037901d041cde1633196f090f4244229fd19748cbb43342520419b40cdf033622a5d0a680536067fa125117365a8a08008a7f42e9232e9197685de46d32369d0da8868803450345c1a4c06ba06dd0363c1b6e0d3a036201ba018ac862a4a40819a119be0615061b87cdc152e8cda05770231d0a68053503362211819fe862045c70586874307b150c1032de0802848843a221d191d1e86ec06ef01bc81bf406ee070382439090c881e447d0237c24b45c1c26e429fd08f205362c8b1f3509110455022a062086eba1bb90dd80dde06fd01c08121c84864238823e824b4221c2bf422182734100114fe9f2202baa10400824057e3e3b0400453fa1054105e0ab60617a29582734100110cc057442baa1610082a118a0a8085d2465d21460148c0a3f029087ba80bbc8da6436a21b590d100d17068d8353c1af40d7f06dd01ba01a340c564315233b83df49ecc432287c1865d23ffc0fec076507fb23ded0cd0861507ef27bbc0b2c1fa62e54057544dd25814130e157a0ba485f60315236e90dbc8688068b837380dca1c32465d219100c82065943e084fe43db41001121e8fff0234811a811ac08d7024883c1c0f0a88070f4b82c9c77fc502832c477e065d4321c0c8472e60ce417463cea85690b55047e103d0ba6473703a180bca8cb745ed8cb682f2a1bb039ac2b6840f417493d680c5646dd21a200d980da60f2e85de82e927a883d521eaa46e7a1ba10d140d1706cd01b50f51c7a6865d417491974861c033c817792c10369e3c24177a0ba48cba42fb033b80bbc86d4468b81ba00cd0861502cb0781853fa15010ba48cba4f0c03c5d1a1c1e6802ef236991b4e86d4434401a281a2e06b206dd036681b8c06e8062b218a932d205b40f3a2190019dc064943342337c19b61e3b03bd21464507c17242d4c32e9256486153bf51df919750cba47ff81854185c066845bf011200c3c47c20a808a460f16031591b748dbb434401a280d980dce06b31e5c85f71b3c853fa32e916de0ace02d42788c0b549e3105c7019a10c800ef64f1d81de90a581e49065b218c8146e283e09108741474323a1d0dd80dde037901c001cce0dff02e8a12190b8252120c800c7b0473832d9121c8e8743790dff85ada12190e6286ec1bf506480b550a7f44370259824144d942e8c32e93bfc1e210315236e90d1006cc06e7019a10c8c0ace0b5505d2465d2187017dc05f603342373d0d140d9a0b5505d2465d277d93c2297860eed1b8a85f705aa82e9232e90bbc8da646d3a1b510d10068a068b836e81b8e0d9a0374018a93a509dfd032b233b80cd0861525650cba466d819500cd086790b531cb9432f1d9f82e9231591b7486de43440345c1b4c06e502ef25e189e4c777c39729437465d2371d0dca8688068b81b300dbc062a433c833b82d4c174919748ba70dc5277210c2a0cdb066f019650dc886e5437321a281a2e068c06bd8365c0dbc06c2059d818a90abc0bee15cd1b8d18ad0488453fa15010ba48cbb4ebe2293c0a50052903ab01f400fa885544683038f91bb60e1f0bc3076cd174e767a19749cb9432f0767d3b500c564e0521b79374c8d17031a98af830906fa1184e061407cba1e9509dc9d1f044d0eda8dc185d2865d25e1827e21b8a432f062f90d100d370ec2a18480c2a0cdb030b03e5d0cb287a54373213b90d18089a036103b69290212050d8d1b0282e92315932a206de468b81b940cb085f80dd3145e82002243d14fe85d24e99210f810fc044003b0020180eca8d060ea8a2e9c3ab40c5646dda1b790d140d1706bd81b180d8206e5028f0174919749b8a432c219650cdc05f8063382bfc9fa4755510de1c780e4186c1023143a6d2f0c1b8a430a9d3b853fa17493a8e1d384df4056c0283e935802ad074ec74dc29fd3a7e0c56436f2345c0dca051e0a1b9cb9843783a6d3a748c2705978eb7853fa17490bbc8da64344036e80c54851e3a510a7f4e5921f780fc48d060e70873d83a289ce34e93972a8c5f193c82e92343d1a2c8d1a43440345c1a360dc73a2f05d24902a21981a2c8d1a4bc10345c1a3606e8036b06d382ef4174919749c0a4e3c06fa00bbc8da646d3a1b510d10068a068b834981af40d7f06dd01b801b8e0db7069d015d50c549c700df1216540cbc061503b7218812276157a0ba48ba70e780702938f01c7039191ce34b952174919748d0f468b270d50d100d1702fb018701b8e06e836ab1c3b02ca876e8200229fd19749af90e5e230e80aca1bbb0e1a818a90ae88ae646dd236ed392e1c9a441301a200d14081a46c3836381b4c0daf06e7036b80dd404220e2b82bb937620bf64dd3215e80cd0865402a206708e5ba15902ebc5caa36d46dd20dd019a20ac805d24a2f215d137d06d820ba48cba4e18a306c0c1c062846dd21b791b7e8688068b8346c1a1e0d37036081a582e5405754e4f01654773410012902177b420a8464820022b99104c6d1608008565061d06eec0c548ae646dd220980d101b4546c391a182e9232e939061bbb0315215d11b7686de42fc1bc182e9232e917dc05f6030e015d10cd086c2466d81a300dcc195a1b9c86e843440345c1afe0dba036a06c943154174919749c6402ba235fd0d849bbb434401a301b4c06e60e2605de82002174938b8856805f706eec386a15c70aeb05d242ef236990d100d7f2c0b040042e9232e938900ae642ae02adc103485de421106cf50c3805f603342319c32b410010ba48570042302069082415ba431a85ec8687a34590d100d1706dd1c368902a21981a2c977b068b85ac062b4343d37b6345a2e5415d20c903e3a0ba48b370d9386ed037f81c1d0e128528c18ac945e46dd22b389c8417491b9c86e843440345c1afe06d40add057482002704929468dce437421a201a2e0d7f068b015d537fa15d208008c564a2f2507d1b748aba03440343cb04c100114fe85d246830315928bc941f46dd21a201a1e0da60567017791574582614fe85d24deb86d211a0c1be802ef216541b4c86d443440345c1b7406e006e381ba00c549be2430a8164876fc1749184c05e805e7815d536bc6eee14fe8cba4334264f119dc0a3a031c865683440345c1b7406e8376b05d2465d26f0d0c4a061c02fb02fb80ae88d7f436121a200d180dce0373019a119b60615032b03f79165e1dda37760ace0ae9068a068b81b840dca06564c8d1b4f86bfa1b050d100d1706e701b78294618aa36c21ba63691041010350400465d2159415cc8826040d2108008440b0f46778bf6844784e88200229fd0ba48d060dc4a2e9c37149b8e45f7017d80cb086e44372a1b990d140d170346035ec0dbc06c2062b22b990c2a08260abd062a436f2345c0dca4f2627b4656a0ba48cba4db506dd10cbc1b8002ef264f03158369a0ba49b7945e7819651b8e86880687972a862b25e1436f4243d1ffe049c16fd05d2465d219a1317c868806d3063cc0bbc865949c7109282e9237390dd08688068b836e81b8e06d409e68c568bc31b4882ef24e3c6bfc32e91afe86c2434401a301b9c06e60334233b832b44f0432b432e909bc0620427301978617c336c31cc174919748c2605e7819a10c84195a0b2a1dda1874061e365104004315236e90d100d0f06c70206908402c3a190e2fda0bec16aa0802854045d3224391bf48dfb437f21bb01bb60dde06eb81cd41bcc0e36071f820790bca855449d4083e8d4e8668823004e80d78c17490aea95d40ae905d24693035e81afe046442baa17a00af8157a080085754d86a10542a30369a0bbc861c0cd105d242baa15d10abc8bee09c80d7a8200217490aea8574482b810540bbc846445f701a59285418aa0ba48cba4bc105dec0cb28c5643152336c179e64f21b8e86e543440345c1b4c0dce036f0661c3154122114fe854045d3216d433581ad842f203ff90f688d060d708125914f41a13423e1ad9838021c090dd80dde06fd0243911cc10420d0a07c68200a12210a808ba6465da684111ce08e60d42a153033e00496438021c050e048e0743760376c1bbc06f206fd039980e740748038901ca40e720e7f0377039b81d1e04864d2da29ec14ec1a94040f211f810ae0856021601944355005d142e0019b1183e0610162f0ba6465da18900ba00589027d218440cd89a9602f2a305c300c17491b9c86e843440345c1b7406d426eb063e09dc14308200229fd0f448f1e43c8234181474086f0c75826e909b8898704cf826782d42206a0802848842a022e9934ac0496438021c050e048e064703a1bb01bb60dde037801bc81bf4071e038901bb80e1c0e8f02432155134b69a67425f025f809f28b1609f1040142a022e991976881e4bfea215c10ac0c1f027c226f90a64629614fe93b4478d834182084690614fe9a3b09da23c6c1a0c197646ef01c203484048646fd21bb01c4e0718073f0281834808b9b05cb85d3cd20c11f034283d6e080284864257237e91176459e3434197646ef038981c9c072a073381d180e9819b30200a1221174c8cbb45cd0174516fe05c00d09a15e00cd8847c047b8255c11f40c46040f22c5d19fe8dda45ff019491bb639fe14fe87a246830684d08f807904ba51735824321bf91bbc621a0802848845d3224391bf48dfb437f21bb01bb60dde06eb81c001c1c0711039281ca00e580731039a839f80e880e96072f838fc1cce04964cf8067ad097c097e078da22f827c412210a80895b0bd5a29e87b34100514fe8540465da1551335a867405bf817403366066c42bc066f427688d060ce7a23e825a48588045d82d6d103c8640064f8207c1eb69782051b06588200a2e99166c174a0b9a83d6d08f8148b458b022ec19fe881e4320032780cac85e54319015885a342e99117c1886462304b60162e89f7423e033fd0c00194a174c8cbb460f818441ecc88be13ed0b9a0ba305c10238824391bf48dfb437f21bb01bb60dde039601c140e440e5f039f0399c33308ba6465da31780c60168a332c94e0166d040145d3216890b4285f20cc68128910760581158d0540465da339814be31fe0bbc861c0c5505d2465d2187818740668484905de84cf85de82870a9785d3265cc65dc2e991976865c465b217f018be0cfa194d0401437701bf8bde4317818be32da1976864a033e026bc4fbc528c32d019a2194c32da26ca1bfa148c15020c2a315a1bae0700204d054043d4229783dc415540aac2b9a0ba48c2e0c552315917ac13901b75193c0c550a7f42e9232e90c580c5a03ff232bd1a0c502a14fe8d060bb70c5682002243d09d289ce421f04de85d322fec4d7c376c6ed41a201a2e0da6036f031590c548c272d8d13810a210540453318dd82e9232e93262066846e721ba10d100d1706e381b502f0619620ba48cba430e033b80bbc99170cb1172a026209ba84c3881a84dd98b3853fa32e90d5c0dce0334230f80a7013da0800890f423482358507c1cd50dd81cea14fe8a3a0cb114bb197513831b4d040042e92343c1aae06ae06d3017790990098e040d226eca344243d19748fff02928245c091c09672e2b090f465d214982814243d14fe8fff02e4a129409542a5e121e8a7f44a393e68211081a82808510835a063cd190c14420ba48cba46d303738c6f418d8c00c1618310429fd13f626da19748d4f435521a200d180dce03730196531be196219768744074b18a4831a186e89de85de85c30675865d236e81b8e0659432c218c819dc067543090c4f82a0232ed1c7e07460c448554838a81c68140c14560dd8071e0aa9066c429f0554865d234dd1a768688068d836e81b8e06e909e8862a8c428cba865d219e00cf4065849c7062a829a0a9789f98d37835e0a978254019e8bcec32e90d5c0dce2fe70dce0cd106e50cb30c2e31550dce4a0a062a8bfc0dce862b251344e7414e854bc1a201a4c231e188c19b219fe19b214fe8cba4b94226d91a9e86a8434401a280d5c0dce06ad85fb00cd08a5b2d990540465da37e90dfc86ec06ef038380e880e3f025721551173605320cd917fa42da9867845f148b86dd0371c18ac8cdb0cb30dba18ad13a102c6026d919748d4f4354a1aa90d100d170346037380dbc06e60315231590cb28658467713c186430668824421501197684a10533052682e8c12210a8097860c1c81e39300a18450243237e90dd80700071381c601cfc04964503029e8197485a40c2703c7d0a2c974f4320019d89ef429fd197486450b9aa371d0d1006b406e705b5450fc1005091084760c0785ec0092c8700438121bb01bbc0dfa037718068200a1221305684760c0785ec0092c8700438121bb01bbc0dfa0377040bc487412210a808cbb4243237e90dfc86ec06ef01c001c1c0744071f81259128c0a7a02aa229780a60078c4336219d8173604ae445b83b3d2f68179d18ad0dde0e050a7f447d980c8238890e878fa28d808ec08fb2f5f06ee037f05cbc40f418d02fee97ff0cb308fb103d0659428421b910d14359a08028857042b09f7878d21630bf941a20359429fd1474063402960a0e8bf606688bec85ef52fd486de468b81aa4be0c29fd187c492619748c56484785e742f808688069304c8c0cd093200374a346c1a761481023222c9c10de1e56121e8a7f4244829bc2f7a8a7f465d21158096004f44357235790d10068a068f034981b740dcf046323159211e0668430b01854224c5e184db432e91b9c13230cd105951d9f04864487223dc82c41005090c890e447b902f84ad97ab82a0214a814bc178f0f19047c078fa5cd50c8a13820a23048842a0232ed0958053e0243237e90dfc86ec06ef01d101cce066c42e005d18487a29fd197486160334237390dd28688068d835681a7604944222029682734243d1b748dbb434401a281a6e0d5b024a211108124147853fc345c0c84525a0bec177a08008dc74372a1b990d100d170346173e8200236e90dbc8dbf43440345c1a360d0f069b81b040d2c5cea0cd092da0bbd0cba46dd21b790d100d1706e701b94271a19a20848231e1b7486de43440345c1a1e06c12ea11481118f05d24687a34690d100d1b06bf836e80dac0ae6462b217a02ef411f0257423dc117412ba240a5816174c847c028b2145117fe19421b8e86e5437321a201a2e068c0687836981b9c06de036104814b084343c1a6e0694036102069240a148102ba21094463c29fd146c06450cb10b5f1dbd0734437907208473090e8b96040182f8861a820e010784ed41001086a598a0a808ecf4280078c832c2371d0d100d5f035a0140450fc10010ba4855502ab01f5510de599e2c9c287a0a80876c428007a48487a29fd1974852407d3a341854bc49bc24d614810b8385af909b8868809de06a98200210b80864206a2c36587e14fe8446061705be90984166b44dd22a589b944dc062b4100114fe96ed023222a5818ac8dba4b7506de82002243d1a1e0d370ad8881a8200234990d288688068b8343c0d5258fa1a4c869443440345c1b4c06a90b0f859ac2cc213720ba4961f04dd256c10c5484dc42f482fbc2ef429b83344303c573c34dd1a748688068b8353c0da8161f13750616139d0400440d248f12c78343e24e2343e1874177a104e12060800890f486b81264103488ef0903040042e9234981a9e0464426d2137108280bce06a30353c0992136a08c884442b8706e829470d26434aa1a200d180dce035e0528c54bc1880184c313e126c2a5e0bbc85e815cf0bef0c55092e092d05d24687a34591a348688068b8346c1a9e0dba037401b58137494a302ef217a462b410010ba4968202322221c10348d0f468b234690d100d17068d836e80dd006d60a51937582e9234992b6086880613939f82002174919748bb6060d818380c508dba436f236fd0d100d17068d8343c0d520696087b881a830706288261022182b2026ea1cde1796181e059009b58ae786770510834506b58218881a820021749133c099f040d2343d1a348688068d8353c0dac161f2c7f05404b2881da513fc1daa0a8089ff02800f46835a21ad50d10068a06a78369c2c3e137209b8940406af81ad00a02287a0a808edb44ff8f5e8b1709ba840d2267826e41a200888545e109c206a19344e8a080085d244bb012f02b6c1e320c1006090bcb0c7a0bcb0b6f0239090e84c305de869ba34e90d100d1706a78345809b8840042e92133822d214620bbd0c9a0bcb06140bbd05d2460394cf868d81b582ef4346c36b432e91b4c86d443440345c1b7406e808478514099d4130840d417492b7214a302baa15d118ac85e82b750acf1035068a06cd05a985e78c568200215d50ae895be42ae02b3c82641001121e8a7f44b30579d0d100d26069701a641afe138c4232215d50ae88425020a8206924788d1a42530346c090486d60adf08de8487a17491a1e0d3706d303738092894a30ae921a510d2c95b0468b8346c0d820dbf02baa15d10c5485e805f705de82002243d27188464445381298103484150413815d5276c120a0ab8206a2738959c2b7305921f8d08c742322436808a80886247905d242baa15d1156e0ace0bbd05d24302030182ef430b8088c046444e7a5470693c229c24a434990d2c8688068d837381b7e53360b1813a10200a2e992a7e87c803ed01f780fc0040e05df81784ac7416487d7c22b8463c36990da886d643440345c1a360d26069d034688a8c2c9c3eb422fc188e2c5e0d52938408c90540465da189008e0090e46fd237ed0dfc8dfe46ffa1bb01bb60dde037801bc80e880e96037b01c141c5c073c03a4838fc1cec0e8702aa255a92adc066c464b832dd164e182a18ee0b86033aa2758286432ed0c480f4e4aafa325c0cd88c7705c3019d509448582186d0cbb4312032d9196e8632063b818080cd886760aa88128908cc045042cb060a853fa32e916f605c202e803ebd19fe8c2e061b818a11b748dbb434401a281b9c06ea0a5184d683344542c0b8254f226f832de297e0401465da54a50e828742474321bb01bb60dde06eb81d100e0a0e2e0733820790ba284740a7184a285938549818f632da174c8624064d0544d0bca8c77039aa19710dd8073a0c15068a1ab704dc433424f6c6a7c1a201a4c1192282834de0dd80e6629c10ba6465da325c1934066c42f2a1d191bbc39ba174c8bbe02f0031e82a060cb6464b85330a7d410050e82874243760376c1bae0e2e040f211d0a6741005174c8cbb432e2493017bc14ea040f211d00a1887164717a1bb01bbc074403a51438865da375d0ddc86ec06ef01d200e8c50e21074050c463b936f82e505d182c90f2f82e9230b8088c0464469321a590d100d1b06d3037381b7e14a30314a31590bea06050bbd09960a1914a318ad0ba6465da2e180cd8874443a321bb01bbc071603a0839b80bca8c7a297104700487252a122d037ee0d5c0dce081606688200a1221174c8cbb45c3024f80a18899605ef020790cb486ee464b837780e8c19b2290a128a08028ba644bd825fc50b417b841f429fd1974868122b306881bad0cb645130a1782b3081a84ab21a2069fc2e58336430b862b433e8336424e824a41b9432c4100509108dd70380020790894125a1bae86ec0e2d09ae056d885a824421c080e101376092d0554429e066c85c3066c823e04968a0a0c5684b38a978487a51c053fc10050910874443a323a3d0dd80dde0379037e80ddc0e07040f2125908e4047c090b04b20258049487cb03f191dbe859022a30dfa43760718820024ffc27b4174919748c1b03070c4f8a01881a859387ca82e0849683440d7f89bc8c56864381961169e90531b8f048842a0232ed14ee053c024b219b11c0e86f21d1f06160cd104e94627a41386adc211c40d419a10c2a157a0d10068a06e701ba80ce019a2288215022812241e1a2e50e60e2c8e2e43760376c0e000744071f043d49fc41aa44dd419d43364190832c4100124de206a164e1f560b2a3a6e140c145a27b619a20e0087024376037781cbc0e5b273b0d1b1b7f0fff07efa2c9c7e3c3ffc0eb485981d7d05950ee105950ed90b1e0613815d526f0315a163c05754824a1b010d141b1a19748c3e08ac24b6833441a206dd41001105c04150483a4e20232417490bd405e8032ca4e3862b434d90d1806aa13750dda46ed8df783440d4f826289ba820021094109c13d2084813d6084a11620d10355e092c855449b30700831a06688807055486c32346c1aac26ea0abc2b9a0d100d4f136d0cba4687a34590d100d1706e384f8d0dd04f120d10343e0cd0864119ef094e152f081a4477049482e9236e81b8e0c4f42fb0658832c219a11b8e86881b9d0cba46dd21b790d100d1706e701b940cd086410cb106584677066883342346c374c1965179e177a187e0b1b0c550c870cb1090f453fa12c412be12520cb0865943208336c334410010860043410350c660cd10d1706d3037380dbc4906174c85f027530d36434606c283f081fd80eca07fe03d083e9c1ff40f1703f4a1dd927401ed60be419d6132c04ca14cf0400468b01aa422d2206a09aa28be13f629fe0b204e721b4c177a181e4e72166c1682226e114708a8a34990d2c8688068d836981b9c0dbf2483069449bb857482ef21a206d344dc0372c319c32cc29fd12cc086e02c808c789c2069a84dd21aa90d181b9a1a2e1a520d10371e1b8e86880d6906190ceb0d17035484dc86ef06fe85d3217f017ee33fe0ae886de468b86c185cd04ae82ef2309c62b426e918ac86a9468b86de82e6066c86ef038fc2aa415d109b88d86468d8d56853d866c867f066c8376071e86ef0e6785cd866c85d3239b81d0c05e5465b217f032e413e51c3c86ec0e230a5b0ce1055a15fd04004487a10f810fc118a080085d247ff81191118e887b022081150115e0b5e098aa25d812ee0eee079ba3ce81e7c0bae099b04c850d100dce099d21b791a2e06a9136f0a7f465d2423c22b2315a121e8cba4994a11100c2c0494469ba34ed0d100d1b06dd01ba4211e19a2264a86de468b81aa48624423c2640861502c90f2e86a789b78487a32e90cd08dce4374a1a201a3606d8069d830bd088a12520800890f42e923ffc24c8126b09378454508d408d7074f83bbc0ef80785478703c3c100e048a097184b3d25e00ae7456704be808928c27030a92f782e9218500c2c05de46d321b510d100d1706dd01ba0972417490bd0057c02af211251af48d7b430b01a200d140dce06dd8423c84b434791a3e86880345036981b9c06a806dd8423c8c141b511a2e1ba209108540465da1c001c1c07442481123e0a81074443760e6682a022d7c1e2e8a46093d236e91b7686de434401a281a2e0d5703570361c0d9806d106d3036bc1b9c0d1f036301b401b5c06a9057784a7515be12b14223016483c0c1749089289bb02ad045600bbc92a7084b21918099c2fda14fe85d2465d23ffc0cbc05c905aba17e409ea854209b9054042e9232e91ffe06240573a2b380bbc85e602c901e05088c0afb43bca2df90cdc0cda02f6213000988077a44738297818f6050c438b238bd0dd80dde070d01c401cf409bf030d09de866d066c853fa423c18ac862843410152013ce109646e721a201a9e13720ba48cba4687a499c8a3c174919748d37489ba1a201836060e2079040042e9232e91ffe0cc703c481754197c07f94927a221c110c0414089da34dd0d100d4f036c036e8185e11000c51123c4222816487edc2e9917b40bdf0cb9053809eb06be46bf21a200d140dba06d38373c211e4596092c866c447d014f825741001200a243e121e8a7f42e9232e91a4c8d27434a21a550d2c868803450345c0d180d1b0687834dc1a7e0d5703570361c1b4c0dce0347034f81ab606c6036801b640d5206bc06df8423c22fe118245dd0331c0ec8078903d003e980ff805d5065f046800928892e02590480d0a840a8703152279809b88400442f105582002468c1034881f04330110816bc090f453fa46dd0c2411ef452d0151809380c2f431522ad8187e0aef0afd090f42a0246b8238685790617026ec1eae91ce445782bbc0afc8b5f024d01ff908308a4602600261c1ef48a5e0473831ec0a1887164717a1bb01bbc0e1a06f701c40137e089f13bd090f453fa40b909ec8c3f031282bbc152e857e424d0136020c410011ffe05be0617a24e9082c102448dc818a909e226de14fe854813750a7f462b218a10a8c0548061f82bbc235c46a613ce137208008fff055b020b80b7c24ea08008fff057f016f81274841613750454042f1171857b0aee82002243d14fe84b00244829bc08ac11964201021788be41001103488660200229fd23080ae7420a820bc156c09ba44dba15200a880c564315230bd09e24092169c05a512ad040042e9243188b2c100108120ec622cb04004487a29fd1974849445378115822aa081a48b2a331c22d60c5644cd826dd09e884e113770a7f42a40266c26e4376c71741bb01bae207a0ba48cba48afa183822b090920cd10a7f42e9232e90c50862a460d81a08334417491974860e224d040042e9225dc097813d20800890f453fa44ec10348454042f0231d21b404b209290a7f42e9232e91a1e8d16468d21a201a2e0d1b06dd01ba00dac44ae121e8866086b8436824a429fd0ba48cba469ba34e91a768688068b8346c1b7406d403748423c0cd086820849018a91876177a080085d246bfa1b010d828d86434401a281a2e0d1b0687834dc1b4c0dce068f81b640d2806de06ab0423c21a8880604038101010cc10d7086d0437021e290fb062b218a90bd24402121e8f9f03f9049485af87f6853fa26e9136e8a8f04f388c78200229fd0a900a960232210504dd412210a8084b504b704968487a29fd0ba48cba4874812510fe20cbf21c90a7f42e9232e91f3c066002ef230ec0c50862a454b01191110c0887185f090f48588cba853fa12c008ac231e14fe84b2022104648200229fd0ba490a30864a20581e1c0789084b217790d044292080085d24861a25d812ee086f136f04004487a29fd0ba48cba48578206908a8085e0463a12c009640a96062b218a918340c3b02ef219900cca12520800890f453fa1749087c087e03b003b18118c85de454b030ec3154243d0ba48cba42ea01754175c1092084b04261092409260cd104004846081a8487a32e9092004910cd10a7f43410309862b429fd0d020c3e0c550a7f422a0217808c488c7425902a5818ac86140613844982002369d0dac868a068d836681a34105210350a7f42e922198110c1068082b817791b4c86880693035681b740462423222a580a8a062a42791024853fa17491afe86c143440345c1b4c0694036f0177908c88614054b0c5682432243908fc08e6103d0866055d05758433081a86dd21a2036641001159e05a84210857483450dbb82ef220690dac8d1b1a350c2715f706ec06ef0375c0dfc081e423f04868200a1bb80dfc081e447d848683760dd786dd0628853fa1478181c26ea14fe852c028c8a978200a1bb80dfc04864487223ec08e4207a14fe84fc09e90a7f429c030f84f7429fd0c2c0a5b09d30496422d081e853fa27e8273416e01f3407f203fa100e824421501197687020383038fc0e8c100e02aa229e814f6049643362225c08e00b860945054048008cbb8200a1bb80e2a0e2f040f2281c08e4285a10348494468b2345c69d41a100d0c19b2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17182 21277 == neg 20 ||| neg 43 ||| neg 56 ||| neg 76 ||| pos 84 ||| neg 103 ||| neg 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 43 ||| neg 56 ||| neg 76 ||| pos 84 ||| neg 103 ||| neg 104 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17182 21277 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 43 ||| neg 56 ||| neg 76 ||| pos 84 ||| neg 103 ||| neg 104 ||| neg 106)) (b20 : f 20 = true) (b43 : f 43 = true) (b56 : f 56 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b103 : f 103 = true) (b104 : f 104 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 87, 113, 153, 168, 207, 209, 213] := by
    by_contra hno
    have : (neg 20 ||| neg 43 ||| neg 56 ||| neg 76 ||| pos 84 ||| neg 103 ||| neg 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 209/2=104 by decide, show 209%2=1 by decide] at ek; simp [b104] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (39, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 39 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b43 b56 b76 b84 b103 b104 b106
