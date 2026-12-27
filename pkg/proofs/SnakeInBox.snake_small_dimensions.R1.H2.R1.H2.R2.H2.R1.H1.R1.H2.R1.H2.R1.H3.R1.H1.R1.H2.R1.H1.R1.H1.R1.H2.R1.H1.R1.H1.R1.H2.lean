import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738254851) (leaf 2348900355)) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 10939883651) (leaf 13087367299))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 40134926016521) (leaf 110512261111943))) (.fork (.fork (leaf 110512261111941) (leaf 118480929112868742923075716)) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (leaf 111610833232003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 122108149311589196837830788) (leaf 84022336846697872777953286)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 2080595979) (leaf 3959644179)) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 12550643867))) (.fork (.fork (leaf 14698127515) (leaf 12550660251)) (.fork (leaf 10403078283) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 86322065875085)) (.fork (leaf 103914386186381) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 122608365592731))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749201)) (.fork (leaf 35736342732817) (leaf 123708011454623)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 1384489))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128105521160357) (leaf 128154696997159993552978084))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317))) (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743823) (leaf 34637770711055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 1450033)) (.fork (leaf 35737416622097) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 132504104607919))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 93091568025198314593337380) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 134702322458773) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 1515577)) (.fork (leaf 35737953558569) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 106115288703145)) (.fork (leaf 136902151184553) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953559225))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55530236715013))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 137221566992417901034094726))) (.fork (.fork (leaf 1646665) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668906181))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 130306960629957))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 100948774286038799349235726))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 122609439695047) (leaf 131406606491851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 44535523123217) (leaf 101553901350691461298487368))) (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 123709085556937) (leaf 132506252353741)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 140848787191138354948751506) (leaf 64327135158341))) (.fork (.fork (leaf 64327672045637) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 134704738771141))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426882121) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136904298930377) (leaf 1794139)) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 105785658228184424664186910))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 123710025212121) (leaf 123710025212065))) (.fork (.fork (leaf 123710025179297) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969867424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (.fork (leaf 226) (leaf 7718363235)) (.fork (leaf 7181459523) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 134705544192165) (leaf 125909316706469)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 65427854876711) (leaf 131407277777123))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 147498100659037338361987240) (leaf 67627280851043))) (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 1941613) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 130307497500845) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107185) (leaf 149916247450677025093320880)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 140204444672231)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 2039929))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 16980598971) (leaf 16846315739))) (.fork (.fork (leaf 16846315707) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 139105067245789))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 69827243729007) (leaf 69827243728959))) (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358772929))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4210967))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4227365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4227397) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4211023))) (.fork (.fork (leaf 4292945) (leaf 4227413)) (.fork (leaf 4243797) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227433) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4211067) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424073)) (.fork (leaf 4473225) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4440469)) (.fork (leaf 4407707) (leaf 4489627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4407723) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4555181))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4456887) (leaf 4440509))) (.fork (.fork (leaf 4424129) (leaf 4522433)) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4407763))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (.fork (leaf 4473321) (leaf 4456943)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4473333))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4522493) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (leaf 1335443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033589856))) (.fork (.fork (leaf 876563) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (leaf 10201489432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 14362632278) (leaf 745507))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 11275165736)))) (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 12550766636)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (.fork (leaf 113261241024556) (leaf 117659287601196)) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 98967723868206) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 113261375242286) (leaf 117659421818926)) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 12080341044) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 109963377180726))) (.fork (.fork (leaf 548923) (leaf 1597627)) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825957966) (leaf 14362828886))) (.fork (.fork (leaf 1531995) (leaf 1532011)) (.fork (leaf 1925307) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 15033983072) (leaf 1597547))) (.fork (.fork (leaf 1925315) (leaf 16107724912)) (.fork (leaf 1990723) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 136352864600136) (leaf 13690953804)) (.fork (leaf 14698512460) (leaf 15772254284)))) (.fork (.fork (leaf 131955086458956) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (.fork (leaf 117661569302606) (leaf 14698528846)) (.fork (leaf 13825302606) (leaf 13825368142)))))) (.fork (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 14698594390) (leaf 14362173526))) (.fork (.fork (leaf 14362239062) (leaf 136353804124246)) (.fork (leaf 15034179680) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 16107921520))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16309420144)) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (.fork (leaf 16644989048) (leaf 113)) (.fork (leaf 97) (leaf 77)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163986c1868e61bfe1239859a870e61d7e14398787860e6141a103984cc87f66133a17d986d586f661fba13d985b982baa3bb3090d0aecc360c33b3093d08ecc3a0c13fd1ed9849683e322db30e310d6cc2fac25b30e1b0e6cc29cc29b308f30c6cc2aac21b30a0b0e4c47d661b6a09708bacc36841e011b59850084d66121a1d5985c2855661f0a195985ed845661a5e1e59848f859661e3e1a59888c84966134a1c598ce483d2a28b30ef10c2cc3c8c20b319210fccc2ed416851799871886e661b06139987e1876661ee2159985a18666619ea192088ccc28c43d3309890b4cc2da4353304e9094cc74641f511c9984b8852661b6a0a0c8c4cc2e2c21330e7307b547c661d6a171986a286c66141a131988c8835923a3304790b884546616ee191985368367a223304770f0cc29b41edd1619873983c2a34330eb50a0c4486613561c198a74810322833090d0c0cc360c20330a0d0ff4c2aac2fd30eab0df4c29cc27d30e730ef4c2eac2bd30beb0cf4c3f2c23d30b430f74c41241ec916e985a186ba6141612e984798386a39d30eb50506453a61b0618e98275843a608361a688fb4c360c2ed30a8b0db4c3a2c26d30a730eb4c35cc2ad30beb0cb4c26ac22d304eb0f34c10342cd30a0d0d34c3f7424d30dc30e34c348c16851469875a861a61a8a1069822a87ea6141a17a9869586ea61ce60eaa89d4c24343b530d1d06c1456a61d220e188cd4c3834235309ad0f54c3eb41e1916a9870686aa61d5a12a985d683c3239530a310a54c260c31530df90854c24e43e530d390b94c2ac436530f830994c36443a530a230a94c294432530e69050c444a62fa209828f14c29cc17d516298539868a617560f8c8914c100438530e0d0a14c3ab430530bad0814c2e843f9304610be4c3c3437930f0109e4c34cc3b930f6305b1457263692090c8ce4c2b2c23930a730f64c35cc2d930bf30d64c2fac259309ab0c40473261e9614c985558632616d610c987d287d26141a1749873283f723693114109a4c51043a93049d0aa4c2cb41f19194984868452615161e4987458592636121a498539849261ae61c4985d58512609d6184987ee84126093a1f89872e83e322f130fdd0dc4c3a7427130b5d05a14762612ba0f8c8ac4c2d0c33130f8d08c4c106c3d130d73023545a2614021a89848684a261b061c898784852261f2e1889871b84226096e1f098cd885c261a461b0986c184c2615161d0987458542614e6190986b98442617d61e0982758582616861a09874e83f7224130fdd0e04c5ec412c914098486860261b06100984b987fc61ee617f18c8086fc61ae613f18479877c6093a15f1874e86ec233e3040108f8c28c43de30a150b78c6f4435e30d510978c2d4439e30b910a78c3c0431e30a110558443c614021f71848685dc61e121b7187fd84dc63c6219b08eb8c10042ae30a310cb8c138422e30ae10528479c61c62167185bc869c61b06127187ec871c608720a848a38c3a7430e309b50838c3f743f630f650bd8c44441ed51bb1820d84ec614d61db187c6856c61cba0b428cd8c280423630b790f58c24342d6304890d58c245c25630d990754472c61afa04228a58c28043163090d0858c3ffc3e630b850b98c111436630d65027744cc616f21d31848b854c61b321ca08c98c36cc22630d6307a9478c61c6216318545868c61d1612318539870c61ae6143185f9860c613561ce08818c2e241e511fd18724825022fa304a309d046f46142a13d184c8835423ba304010ae8c383433a30e6308e8c384c3da309330b68c3c0435a30f290968c3e241e191cd1849182d0a29a30a150c68c3b1421a319510fa8c26442ea30d510da8c129426a30ae30ea8c258c16a515518b508104a32a3040108a8c28c43ca30a150b28c3b1434a304a50928c354c38a30b530a28c118c30a309630828c3e8c3f2309e30bc8c2b8c37230f0109c8c2ac43b230a1105a84564612c60ae28cc8c259423231111075547a4614da0b288b48c29cc15551a91820684a4615061c9184d5852461ae60dea8c48c28c421230ae30f88c2f8c36211711848882ac236230ab10988c244414a11d118250825022a230da90c88c3b041d511111873983f2a3c230b790b08c360c34230bf30908c282c38230a730a08c23cc30230aab0808c246c3fc30e1b0bf0c3fd437c30b4309f0c281425c11de1871885786175619e182358478614e61ee186b985b8615561ae187f98738225c31f6104864738624c209708a70c2fcc31c30a730870c2aac38c11f6187a685d86099a04228db0c35c41aa9136185008758612c21ea08ab0c2fcc32c30ff308b0c29cc3cc30d730b30c2a2c34c309730ed0449862f420b788e30c3ad41be9146184a483e3230c30ff50830c2bac3f430b7306d545e8608121ba186da83fd227430aa307c147686140215a18754866861b5211a1876087a861cc209408b50c118c1f251aa1874e82d0a2543097d021147286140214a184868628608a210a1878487c8609121721874086c861b02132185b0826a23a4309b505a1454861d6a0ff48c90c38c422430fff0f10c28ec2c430e4704b84688627820e308910c38c438431ac10a10c56043043046b0810c35cc3f830ff30be0c106c378319c109e0c2abc3b83093b0ae0c251c12e119c186c18470616ba1ec1826e85b061f1e0b428d60c125c258304dd026b473061dde14c1826e8293a31831b410860c11dc3e8309170ba0c690414ed1b41848684d061fda1d4187768550612ae194187b783e32228311810f20c51042c83158107ee46906121a12418576871061ada0f8c8a20c2eac3083046b0820c29cc3f030d730bc0c2aac37030ff309c0c106c31011d8184fe83c322b03090d0cc0c2db42001118185b587a0615d61681853986a0616e6128185f98720617d6148186d5862061c62108186c187c06081a1701850686c06136a130186da8740616861501867a825c23203090d0880c11cc3c030f730b00c29cc340308f30900c2dac38030a6b0a00c3f7430030e2d0800c3bb41f19) (ReplayFast.packedGroup 6 0x169d0acec3c34333b1dd108cec2d343d3b0d21059245a7608021a9d84e284a7617921c9d85928527609820f008c4ec6e341c19109d851987c761266171d869986c7608c6131d84b1874761ec6151d82718647617c6111d85b1867c23c3b0b4d07864587608021a1d87068487613921c1d8764850761e1a181d87c483c02203b0ab30ff6c4934136517ed856183da237db0e35076f44fb61eba0b428ef6c44a41a0515ed8706867b6156611ed86d987bb608c616ed86b186bb6146612ed848985b5239db0e0d0a76c260c31db04130876c244c3edb04630bb6c358c36db0a3309b6c2ecc3adb0db30ab6c3c3432db112908b6c3e0c3cdb04bd0581459b612c61a6d8581849b61f6611288e36c28542199146d87fa861b62a5a12e08836c24343f5b04ed0bd6c25b41f191bad85bc84eb62b021dad86cc856b6175619ad8235846b614e61ead86b985ab612961aad855584ab61fe61cad820d852b6305a18ad8206842b6141a1f2d8bcc85cb6385a0a848d96c3c7409d1132d8506874b60846152d8755864b61ce60d1a8896c24343c5b041d0b16c3e34345b0e6b0916c29cc17551c2d8718850b628b20d828c16c2de4205b0ff10fe6c1024324117cd853986f3615560a0c89e6c28043b9b090d0ae6c4d84339b0fa508e6c2e943d9b04ad0b66c1094359b09a90966c288412811ccd821282502299b0a730c66c2fac2b6110cd876287d3617aa174d8a6886d361722134d853a87e323a9b16750aa6c42d4329b096308a6c2c4c3c9b0a930f2245936376a1a4d8bc6859d2249b04630e26c258c289b0fa30c26c278c209b0ae30cf847e361ffe1d8c8bc6c564425191b8d86d684e3608da0f0c8ec6c35442b1b04e30cc6c118c231b0ad30f46c3b4c2d1b0465077246a3608c60fa28946c28c4391b0a150a46c3544311b0b510846c2e442e211f0d82318354a2e1b0ab30d86c36cc261b04630e86c358c2a1b0a330c86c244c25e9110d87ff8359a3c1b1491027545836121a1a0d86c18483615061c0d8741850360806180d823e840361cfa15888ffac2de42feb1de50dfac256c27eb09990efac7ae42beb099d0cfac55d423eb0f6b0f7ac3d242deb0e730d7ac2e2c1dd112f58706873d61e5214f58594863d6171210f584e483c323eeb0b790bbac243436eb0e9909bac55d43aeb0d5d07c6455d6093a197585a2845d61fba1e758bd882d922ceb04010d3ac398c24eb0e130e3ac24cc28eb15d50c3ac66a420eb0f290fdac2ca42f6b0d890c5a46ed6080213b584f1876d617c615b58d6a866d626aa11b5823187ad612c616b584d686ad61b1212b58209872d61cc614b58594862d617920f00885ac4cd43e6b09630b9ac2f8c366b1f550f1a44cd61c261d358499854d62baa19358cd4844d613920b288f1ac2b8c2c6b0be30d1ac274c246b1a550e1ac3644286b0ae30c1ac364c206b0e530feac274c2fab0fb30deac624427ab11290eeac11e43a2915d58706867561c2611d5849987b56335216d5881883c3235ab0e0d096ac2f8c39ab13550a6ac258c31ab0b89086ac24cc1e191f55851885d561be21b5585f882ac226ab09e30eaac2f8c2aab04630caac258c22ab04130f2ac24cc2cab19a90794469561462125586ff8715617fe145587ff8615631221055855887e561f221795848885912372b0d8309cac10343b2b0a0d0acac7254332b0d2308cac39943d2b0b430b4ac2694352b16d9094ac2dd41c491c958fa28360a292b0b5d0c4ac2d0c212b0beb0f8ac5b642e2b0a730d8ac23d4262b0aab0206474561462151584c1864561bfe111585ff878561ffe161586fc868561a721215849c870561f0614158558860561b221015852887f961aa217e5873486f961c2a13e5852e828623bcb0b790af2c256c33cb0b390b5c4479608021ee587d085d622dcb0b23054246b9616f212e58486873961b0614e5888286396288210e589c287d961d3217658bd286d96091a13658c32875961686156585f5865961fd611658b6c8799614e616658739869961556126586b587196081a1465847a8277230cb0d830832c348c3f4b09230d4845e96121a1ba586c184e961f1a1da58fc28569614e619a585f98469617d61ea58c4085a9616861aa584d584a961ffa1ca586b9852961bd60a828c52c2804214b090d0f92c26d42e4b0e9d0d92c3f74264b0b6b0e92c3dac2a4b0a730c92c39cc224b0bab0f12c27cc2c4b0fcb0d12c346c244b17c50e12c3e34284b0a290c12c2504204b0bc10fe2c288409c917c585bc86f16121a13c5822887716169215c585e6867161f9a11c584a487b16084616c5827286b1613720f108962c35cc398b0b730a62c2bac318b0fdd0862c12742ef11f45820685d16141a1b45847a84d161eea1d4584da855162db20b428ca2c35cc228b09ab0e74479161f520b688b22c385416a11a4586b9849161fe61c4584d584e02288b0b430c22c2fac208b0a730fc2c2aac39d1178585318284a370b0fbd0bbc44e16121a1d85887c856161ae6198586f5846161d061e85894285a161fba1a8584e685de2250b0e310e42c360c290b0f6b0c42c2bac210b19790f82c39cc2e0b0b730d82c270c260b0e4b0e82c36ac2a0b0db90c82c3dc41419110587188781616f2160586c18681613321205887c870161ae6140586f5860161d0610058a7c87fe616d617f9857586fe632f213f98539877e616e615f9855c867e6138611f985f987be617d616f986d586be612e212f985a1873e619ea040c8a7cc3f7431f30a9d0bbc443e613561f79890c828322ef3090d0dbcc11ac26f30deb0ebcc3e342af3092d0541465e616f2117986c1879e616d616798275869e615d612798539871e61ae6147985b9861e617d6107986f587ee61a9617b986d586ee61d0613b98542876e6081a15b98506866e61e4611b9876182d0a3d73153905bc45ae614021ab9871884ae616f21cb986ff852e61bc218b985f0842e61cf61f3984ad85ce613321b3984ce84ce61fba1d398c4c827a22a7309990c9cc26741fb911398718878e616f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2307c1443ae142e1f6b849a8259a2ed7120b0db5c702c26d714d30eb5c3e9c22d5156b871a825ba32d70d4d0794445ae14ce1e6b8200859ae14621a6b857d849ae33561c6b8680851ae09c2186b8570841ae12f61fab871d85eae142a1bab84a884eae22a61dab8762856ae1faa0d3a8cd5c462c23570d5d0f55c792c2d570ad90d55c29b425571acb0e55c50ac29570fdf0c55c243c2157094f0f95c6ed42e5715d50d95c7d54265709630e95c394c2a570fb30c95c44a422570df90f15c11e42c570a790d15c624424571ced0e15c3fa41651142b8706860ae1306102b850a87f2e307a17cb8f6e86f2e154a13cb8f658772e087a15cb851e8672e120611cb8e45840723d970e0d0b65c78742c851acb820084b2e1c1a1ccb87048532e121218cb87ab8432e1a2e1f4b849485d2e08261b4b870984d2e08c61d4b84b18552e13c6194b85718452e3eaa128c8f25c3c9c2c970fd50a254692e1c1a124b850a8518a38970b4d07924512e1fce184b87068412e33161f8b850a85e2e307a1b8b8f6e84e2e1e1a1d8b8d318562e1c6a0d3e8cc5c38d4087d118b871887a2e16f2168b86c186a2e1572128b8b8587ae2391709f90a45c7d5431170d030845c278c3e170463055945c2e16d61b0b857584c2e14e61d0b85b98542e17e6190b85f58442e1b561e0b84b88582e16861a0b867a8548224171ff30e05c2c64281704990c05c35741b6d100b8a6682daa3fe714d30bf9c28d42be51bf3867a82d0a27e709a70ef9c650c1d4d15f385b7867ce14be11f3872b87bce165e16f387ed86bce088e14f28979c393c39e719430707453ce3ae618f386ae843ce3d721f73872785dce1c1e1b738ca184dce1c6a095e8eb9c360c2ae70b6b0cb9c3dac22e70aeb0f39c29cc2ce70e730d39c2dcc24e70bf30e39c3b2c28e70beb0c39c3f2c20e70dab0fd9c29942f670b430dd9c38d42767095f0ed9c2b642b670e310cd9c2de42367095f0f59c3ad42d670ff50d59c33d4256709710e59c2ae429670b710c59c3ce421670e0f0f99c3d942e670dcf0d99c262426670b1d0ea6474ce1402153385bc864ce1b0611338228878ce1d3a1633875c868ce1f86123384dc870ce1fba143385b5860ce1ed61033857587f4e14e617d3873986f4e16e613d385f98774e1d9615d384f98674e1f9611d386d587b4e2c4616d3853286b4e28e212d384b28734e1f820f108a69c754c31a71f530869c28d414ed1f538a0485d4e26a609668da9c2dd412e113538cc1824323aa70a670aa9c3c9c32a70fa70fc94454e1c1a1e5382718594e15c61a5382318494e12c61c5385198514e16a6185387868414e37460d248fc9c28042f2713a30dc9c2b9427270aa70ec9c50242b271a930cc9c3a7423271dbd0f49c62942d2711830ed146a4e1402129387188724e16f2149384868624e1b061093822887c4e1cba1713849686c4e165a131385a18744e1d52151386d48644e17d6111387f58784e14361613870d8684e1d82121385398704e1ce6141385b98604e11e6101384a087f8e1de617e3858586f8e179613e385b58778e1a1615e386e58678e141611e3859087b8e1e4216e38f5c86b8e14ca12e382648738e1e7214e387cc8638e1e2210e384b887d8e0906176384f886d8e15ea136385ba8758e1aca156385228658e15361163857d8798e2a7a1663849f845f234c70e0d0931c3b1438c71ba30a9e4518e307a18638f6e8418e2a7a1fa3876285e8e1e1a1ba38726812922747095d05b34768e16f215a3874e8668e1d7211a3825c87a8e1fba16a3826486a8e2c320f6a8951c285439470bff0a51c3e4431470d510851c138c3e4704630b91c3a4c36470ed30991c10cc3a470a190a91c279432470de50891c11e43c470ec5073a4588e1c621a2385bc8488e1b061c2387e18508e1372182387fa8408e11ea09708fe1c28542f871edd0de1c770c27870e3507bf4770e14da15c382528670e1d8a11c387ea838fa3d871b43091e45b0e216a0b5a8d61c2dac25870aeb0e61c29cc29870b730c61c2fac21870dab0fa1c2d0c2e870f75020646d0e221a134386c18750e1e2a15438f1e875f232870ad9085a4450e1cba1e43820d82d0a2c870ad90d21c4d542487145d0e21c3ca428871f550c21c258c208704130fc1c6a3424b917838faa8593237070a0109c1c3e943b070ba50ac1c3d143999198389b08597223070ec106d447a0e165a090c8b41c2434350713fd0941c6c0c39070f8d0a41c2eac3107046b0841c29cc3e070d730b81c106c28051b03848684c0e2af21d0386c18540e13d6190386f58440e14e61e0386b98580e17d61a0382758480e1fba1c0385e1856c228070d830c01c2dac200709eb0ffec3f742ffb0a830dfec2f0c39a113fd8486877f61b9a15fd85e6867f61fba11fd8f0683a0a3dfb13610b7ec49f43b411afd86ae82d6a25fb090d0e7ec252429fb0dcd0c7ec352421fb0db90fbec3f742efb1099072546df61a8a137d875a829523afb0e5d0a22455f61632197d878c837da22fb0a170f3ec2d9c2cfb0f670d3ec28543879127d8500871f6174a147d87d2861f61d42107d87a2825023f7b090d0bdec106c377b0d7309dec11ac2a911dbd8500856f6320219bd8ca4846f61fba1ebd875485af617521abd85b584af61ed61cbd8250852f614e618bd8739842f612821f3d876585cf61f961b3d856084cf613821d3d853282d922a7b1edd0c9ec2854227b0ec50692478f6136a163d874e868f62fb20a0c891ec2ffc1dcd1c3d89ae850f62d52183d8499840f6213a1fdd84b185f7617c61f548deec3e4427bb0d510eeec10642bbb04e30ceec118c1d2511dd84a4875d23dbb0d530b6ec2d4c35bb0463096ec258c39bb0fa30a6ec278c31bb1f55092e4437614fa0e828faec2a0c2ebb0a030b0646d7615fa0f8289aec2f543abb1c6d0aaec3b1432bb1f5508aec12943cbb1f0d04f145976165a0da88d2ec39141e01125d85718717617c619f08a2ec100430bb0e0d082ec398c3f3b0e130bcec2d4c373b0b2909cec3ca43b3b) (ReplayFast.packedGroup 6 0x48108d7c10ec3d5f15750b57c2e94355f0f8d0957c12b4395f0da90a57c26a4315f0ff90857c37643e5f16b90b97c29a409911b2f8ebd84cbe279a09668e97c28042a5f090d0c97c3c24225f048904d4478be0802162f8530868be08c2122f85d0870be1e02142f87d1860be1cc6102f85b187f3e08c617cf84b186f3e1ec613cf87898773e156615cf85f18673e1f6611cf869987b3e1fce16cf87d386b3e09ce12cf8d278733e16f214cf82538633e1d3610cf855387d3e1cce174f86ec86d3e3292134f8a048753e1752154f86d48653e1d12114f85248793e30ce164f878c83a9a349f158f0927c48a4389f11290a27c2c0c309f0d030827c369c3f1f0e0d0bc7c260c371f163b09c7c3af43b1f1b5d07864563e16f2198f850b8463e094e1e8f874d85a3e154e1a8f873384a3e17b21c8f8ca48523e1752188f86d48423e2d061f0f8af3857222e1f0b790d87c3754261f15770e87c35642a1f13770c87c3764221f0bd90f07c27642c1f04e70d07c3e9c241f04010e07c3834281f16070c07c1184201f0ba10ffbc285c2fef0da70dfbc3f9c27ef0ba70efbc3c042bef12290cfbc3e8c23ef0e630f7bc2d8c2def04630d7bc258c25ef0f630e7bc2acc29ef0fb30c7bc34cc21ef163b0fbbc44a42eef0f0d0dbbc37f41a0513778553875de14c216068abbc3e9c3ced19778539845de17e617468f3bc139c2cef11e70d3bc2c6424ef0f190e3bc126428ef0e670c3bc280420ef0e310fdbc360c2f6f14170ddbc5d5c276f04430edbc3a742b6f09b50cdbc6c24236f0fdd0f5bc2dac2d6f0f6b0d5bc2bac256f0a730e5bc39cc296f0b730c5bc11cc216f0bf30f9bc382c2e6f0f0b0d9bc2e2c266f0fcb0e9bc346c2a6f0d4b0c9bc50dc226f19170f1bc2ea42c6f0da90d1bc6294246f0de10e1bc3f8428e114378500860de1c62103785bc87f5e121a17d7852d86f5e1b6e13d784db8775e122e15d78e998675e150a11d7821187b5e1cf216d784b886b5e162212d782788735e1bd214d782728635e084210d785e687d5e08b20f488babc38c436af0b7909abc360c3aaf19970aabc296c32af0db708abc26dc3caf1eb90b2bc2dac34af0aeb092bc29cc38af0b730a2bc2fcc30af0beb082bc352c3f2f0dab0bcbc2d0c372f097909cbc2a143b2f0ab90acbc682c12e1199784868465e322e1e978ca485a5e28121a9785d484a5e1b521c97898b8525e12b6189785ad8425e3d721f1784a485c5e08521b178b1482daa262f0a010e8bc269c2a2f1c1707534645e1402111784868785e1e1216178cd88685e092e121787ae86c22382f0fc90fe84505e16f2181787f88405e140a1fe784fa85f9e2d721be78ef084f9e2e8e1de782538551a2bcf17470cf3c7e1c2a8d11e7873387b9e094e12e68b73c3a7435cf09b5090444b9e08021ce78ca48539e2c0e18e785308439e08c21f6785d085d9e1e021b6787d184d9e1cc61d6782318559e12c6196787898459e17c61e6785538599e28121a6786d48499e17521c6787448519e1d36186784868419e314a1fa78f5385e9e3f0e1ba78aa384e9e2e8e1da788e38569e1fba19a785968469e093a1f068f53c2de42d4f090d0d53c38e4254f0a050e53c2fe4294f18bb0c53c449c214f0b6b0f93c3dac2e4f0a730d93c39cc264f0bab0e93c3f2c2a4f0f8d0c93c1274340d112785188789e121a162786c18689e1fba12278f5c8709e163a1427824e8609e1f1a10278fde87f1e168617c7869186f1e3bc213c785788771e156215c787538671e122204e888e3c2de43d8f0d830b63c2dac358f0aeb0963c29cc398f0b730a63c2fac318f0d4b0863c5b9416851f4785f2829922e8f0e310da3c2de4268f0ff10ea3c102412e1154784868651e1b06114785f98791e1416164785398691e11e6124785b58711e1c36144787ee8611e093a1047874e876c23f0f0b790bc3c360c370f0bab09c3c11ac3b0f0a730ac3c35cc330f094b08c3c2dac3d0f041b0b43c3f74350f0e9d0943c2d0c390f0b230a43c348c310f0a850843c3fc43bc11f0785bc85c1e121a1b0786c184c1e3f7a1d0787c68541e1686190785d58441e14e61e0784a585b922c0f0a3504b34681e1c62120784868701e17521407897e8601e1f9a100787b887fee16e204e48bfdc38d4164d1bfb877d84fee1d361dfb820b857ee35f619fb8886847ee094e1efb8733873ea2df70b4504d246bee1e2a110c897dc52541b051cfb89d4875ea29f70ad90c7dc6ed42f0510fb84b187dee24da0d028bbdc285436f71edd09bdc271409491d7b8486855ee2302197b8a20872ea22f70e310f3dc24342cf70d830d3dc2ffc24f70fff0e3dc2cd428f70f350c3dc2f5c20f7041f0fddc2cfc2f770abf0dddc2efc27770b5f0eddc3c542b770ff50cddc2aac23770dab0f5dc29cc2d770b730d5dc2eac25770aeb0e5dc3e342977049d07ee462ee121a10bb874687cee131a173b86c686cee171a133b8216874ee091a153b8573864ee3d86113b86ea878ee2876123c8b1dc5aa434771129091dc36f4387704d90581450ee1d36183b877d840ee09ce1fdb888685f6e14021bdb871884f6e16f21ddb86c18576e1e2a19db8ca48476e3a061edb84f385b6e3a661adb8bcd84b6e3b361cdb87148536e1aba18db8f418436e1d521f5b86d485d6e13421b5b876084d6e29a61d5b84a08556e2afa195b85908456e1e421e5b855c8596e3d721a5b85b58496e14e61c5b85f98516e1216185b85f58416e12e21f9b8df9827c22f370d830dcdc25cc27370d7308a14766e12ba159b8bb58666e14ce119b894d87a6e080e169b8a4d86a6e1632180a894dc126439370afb0a4dc2a9c31370a61084dc3e843e370da10b8dc3e9c363710eb098dc2b643a370fe70a8dc2a6c32370f27088dc10043c370f010b0dc3e8c34370e63090dc2d8c383704630a0dc258c30370f63080dc294c3fd70ab30bf5c2f8c37d70fb309f5c34cc3bd71f550af5c383433d7098308f5c66a43dd711290b75c3c3435d70b030975c340c39d70df90a75c12f431d7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f9187f2829926f23090d13c8c3e347723299115c8c8e4467231d33095048e4614023d9187188b6461da2359186e88964612fa399182628255253230b7918c8c28142541219187188fa4616f22e919e608da4641222691874e8ea463c7a2a9187ee8ca461fe2229182048f24616d62c9185398d24617e6249194488e2461df609709448c28046123123707184824616f23f1197088bc46120a33109b88c24344e230d831d88c34b456230e5d19f04cc461d362311877d8f4461cce31109688c245c6a2304d71288c2c5c72230eb71488c126429f531119f0888446094e1d7a9f08c75f41b052e1187338d846094e261184868e8461b062a1199008c8467f42221194608f0464ac22c1184928d04646c224119a708e04621f2281186b98c0460916201185658ff8608d62fe19af08df86230227e186968ef861cba2be187ee8cf86134a23e185a18f7861cca2de18be682faa6bc30a0112f0c38c473c30de114f0c2f8463c30fe110f0c2b6c7dc30ddb1770c2aec6dc30b7b1370c120475c30a5b1570c33ec65c31f751170c7fd479c304991670c2b642d8534e185bc89386140a38e18acf8a38615b630e186ed8838615763f6185bd8bd8614b63761867d89d862d723b61824c8ad8615b23361885a86bf246c30a011eb0c38c45ac30ed11ab0c37445681256186c18e5861cba296185a18c58617d6216185398f98616d62e618f5c8d9861aba266184ae8e9862afa2a6190308c9861d0e226185c38f186098e2c6187138d186140e246185938e186148e286184838c18629f609469030c6ffc36853fa184868be861b0637a1999089e866e423ba186b98ae8608d633a186f588e862a8e3da187c68b686093a35a187ee8968616d639a185398a68617d631a185a18868637f63ea1886e8ba8616f236a187f889a8608123aa185028aa861df632a18acf88a8615b63ca186ed8b286157634a185bd8928614b638a1867d8a2862d7230a1821d8828609323f218a7d8bc8616ba1a209b90c3fcc4e4310f91d90c3a6c56430efb0ba34cc861402232184868f4861b062d2182288d4866042252186b98e4861fe6292184d58c48609d62121820d8f88621f22e2187ee8d8861686262186918e886093a2a2186fa8c8861f1a222187328f08617562c2185398d0861e96242184d28e0861f4a282185508ab0260430a011010c24347f830d8317e0c11446f830b4b13e0c2b2c7783046b15e0c551c67830f8d11e0c12747b830b4516e0c5bec6b830fdd12e0c3e9473830aa114e0c2dac63830aeb10e0c29cc7d830b731760c2fac6d830dab1360c2d0c758334c11560c3584658304811160c2a042e8d3cc187148b3061df63e409a60cf5044983040d1c60c35d41c4928c186c18c3061cba20c185a18fd0617d62f41820d8dd0614e6274186b98ed0616d618c495a0c360c668315b111a0c72fc17d53d4184868b5061b063541887c895061ae6394182358a5061f1a3141824e8850635860fdc9f20c28045c830e311b20c2de44c833f011d20c241454830bd91920c376444831f691e20c78f4588310f91a20c35cc48830af31c20c2d2c50830acb1820c2cac40830eeb1fc0c9e045f030b811bc0c3e0439fd278188c08ee0625f62b8187ee8ce063d722381824e8f60611fa2d8187338d6064102258185008e6061c62298184868c60608a2218187408fa061b022e8185c68da06394226818dca8ea0615562a8187558ca0614e6228187398f2061d962c8184f98d20614ca2481875a8e2063e32288186a28c20636c20f109040c54fc1b053f019e808bc061cce29009b80c3d2c4e030acb1d80c29cc56030d731980c2fcc46031747087c4f40614022d0184868d4061e12250187cd8e406327e19b09480c6524620314090fff4840616863e0185f58b80614e6360187a58a8024c030d731d00c2b2c54030d4504d24c806121a220186c18f00619e62c0185798d00614e6240186b98e0061756280185f58c00609d620018c2482d0a3fff0fe70bffc4ffc37ff0e9b0acf44ffe14021dff8718857fe3c7a19ff887c847fe1ae61eff856585bfe09561aff853384bfe31fe1cff86f0853fe1fc21a188c7fc280421ff090d0fbfc360c2eff11810dbfc75ec26ff13cd0ebfc57242aff12fb0cbfc7ae422ff18c50f3fc35742cff0d2d0d3fc24b424ff0e5d0e3fc259c28ff0fa70c3fc139c20ff0da90fdfc3aa42f7f157d0ddfc2d0c277f0ec10edfc45f42b7f16d90cdfc2504237f0b750f5fc10c413a916bf84d086afe14ce12bf877d862fa397f0a730a5fc24ac36f918bf8b87842fe1cce1f3f86c185cfe1d361b3f825384cfe2b3e1d3f8f1e854fe3afa1d7a8c9fc2a2c227f19770fb4478fe1402163f8718868fe3c5e123f88cf870fe21de143f8253860fe1462103f870687f7e1b0617df8ccf86f7e2b3e13df8f1e8777e230215df8ebd8677e243e11df86ae87b7e1fba16df8f5c86b7e085a12df872e8737e165e14df852f8637e133e10df853b87d7e1c1e175f858e86d7e2afa135f85a18757e23ca155f8b6c8657e1f46115f87318797e16c6165f85788697e08c6125f84b18717e1ec6145f87898617e17c6105f869987e7e1562179f878686e7e1272139f84888767e171204e88acfc587c16f1199f871484c7a233f0a010f4fc24342d3f0b850d4fc2f6c253f0f6f0e4fc3e94293f0f4b0c4fc2b2c213f0a730f8fc35cc2e3f0bf30d8fc5d1c2489131f85bc8747e2fde151f852d8647e122e111f853b8787e243e161f85028687e120a15e6890fc78f4383f10f90a0fc75ec303f0d73080fc5e6c3fdf0acb0dc145fbe16f21bef88b784fbe1fe21def8204857be140a19ef8482847be35de1eef87cd85bbe2d1210f08d77c38c425df14ef0e77c679c12e114ef8500863be1c6210ef86f087dbe1fc2176f821d86dbe1d6a136f86a2875be1f4a156f86b2865be222204ca88b7c28043cdf0e310b37c2de434df090d0937c43e438df1f690a37c35cc30df09730837c122c3f5f0acb0bd7c11ac375f1d2f09d7c6cbc3b5f0de10ad7c3f84335f) (ReplayFast.packedGroup 6 0xbb69f8cccc645e3325191b8cc2ddc4e330f0f1d8cc7ae456330a35168c4cc6617ae27d0918cc4ea47a330a6714b44b46616d635199eb4813aa4a330a3510c84e46614022919875a8c4661a8a21199df48f86616d62e1987b58d86609d6261985758e86614e62a1987398c8661ae6221985b98f06608e62c1987658d0661f96241985658e0661b56281987d28c066134a201986fa8ffa615422fe984a08dfa6158227e98fa38359277d30a0115f4c243467d31eb911f4c3f747bd30ff716f4c12746bd310b512f4c3e3c73d30d5d14f4c137463d30f8d10f4c2eac7dd3046b1774c29ac6dd30a731374c35cc75d308f31574c3d2c65d30bcb1174c272c79d30f731674c3e9469d309a51274c299471d30aa11474c359461d30ac104a0483a617e63f6987f98bda614e6376986b989da615163b6987a58ada612e61efc99b4c2aac46d309ab1eb4c29cc5ad30d731ab4c11cc4ad30e8b1cb4c2b2c3df92969820b8c5a608ce216987d38f9a616f22e6986ff8d9a61ffe266982738e9a617ce2a6984b38c9a615ce226986b38f1a61df62c6987338d1a6094e2469874d8e1a660d2286985828567a60d30a351bd4481a616f23fa9825c8bea6136a1cb09bd4c2de44f53090d1dd4c86445753144119d4c491447530e051ed4c36645b530e991ad4c26644b530d731cd4c2a9c535313f318d4c37ac43530a171f54c2a0c5d530e831b54c6e144d531ae51d54c39f43db12aa985a283e3265530b791154cc2a479530dd51654cf12469530e991254c266471530e4f1454c42d41c1d30a985bc882a623023f2990c88bca63d723729874c84bca4e530b791d94c3a645653099909f94cca61c1a23299d148f4a645922d2988948d4a60946252985d98e4a61f6629298e768c4a608c6212984b18f8a61e522e2986e98d8a6126626298f0e83652745304011514c3834645309831114c26f478530bbd1614c2af468530f0d1214c28cc705309331414c34cc605304631014c258c7f930f6317e4c138c6f930fe313e4c104c77930a5315e4c374c67930ab311e4c2f8c7b930fb316e4c2d8c6b930b2912e4c3ca473931f5514e4c44a463930f8310e4cad247d930d031764c388c6d930e011364c388475930df91564c112465930969052848b261c1a3cc985818b326156634c98759893261b6638c982318a32614c630c986b18832614663f4985e98bd2612263749878689d261b2a3b4985a683ca25693040119a4cb52446930f011ea4c3d0417292d4982008d5261c1a254982608e526169a17c894a4c864462931a4110a4c11ac7c9314411724c35cc6c930ff30ba349926789221909d24c383454930a4d0cb54c92622522249823182eca7893090d1624cfb4468930efb1224cc82470930d8d1424c10b4609336891024c25747f13096717c4c3e9c6f130d8313c4c8e247713100b15c4c7ae467130d5d0abe48e2609ce3d8987f38b62616ce35898d25896266312398987b38a626086a0a1698c4c380c4961218987ea8fa261a7e2e898d25810fa6d1304011344c3834751309851544c361465130ddb1144c24bc79130def1644c2dbc6913095d1244c2bbc71130a151444c349461130d531044c2d4c7e1304631784c258c6e1309e31384c2b8c76131f551584ce82466130b511184c4a347a1304111684c103c6a13099d1284c7ae472130b6b1484c3dac62130a731084c39cc7c130eb51704c3b2c6c130fcb1304c29941ec93a09858c8a8261aba044e9904c360c441320091e04c3a1458130ddb1a04c295c48133dd11c04c567c50130b431804c2d7457612009873389fc27fe30ae512584bfc61faa09ee9bf8c3ad412c927f187d38efc614022bf185bc8cfc6121a23f186c18f7c61c6a2df19c388d7c6361225f185a18e7c617d629f187f58c7c67ba221f185398fbc61ce62ef182448dbc6151226f186eb8ebc61e6e2af184ab8cbc61d6e22f186798f3c616d62cf185258d3c6266224f18e508e3c61fba28f18f5c8c3c6093220f1856c8fdc614da2f71858e8ddc65a222771858b8edc615ca2b718dda8cdc62cea23718d608f5c63eaa2d7184b18d5c62e1a257185718e5c61626297185498c5c61b26217187298f9c61f662e7188948d9c61a062671867e8e9c639522a7185dc8c9c61ef2227187dc8f1c623322c7184cb8d1c6152e2471876c8256270e30b5d1438c139c40e130718588825c240e326b11fd8c255c5f63043b1bd8c567c576127b18b3a8eec612c6189095d8c243467630eb511d8cfac47b630a7316d8c3b2c6b630bab12d8c299473630f8d14d8c127463630fdd10d8c5ec46fa13eb186c18bac6155636b1869183fd24d633cb11d58c3cdc556324b11958c2c6445630f5d024b4f2c61d362cb192988d2c61fce24b187ea845f271630e0d1458c9cc461630d0d1058c3bfc7e630af71798c2b646e630a6d0a1549cc646623b3184fb8acc657a2333187ea834fa466316a91e98c5dec5a630aa51a98c7b2c154d253184868e4c616322931878c8c4c67fa2213187ee8f8c616d62e3187b58d8c614e6263187398e8c61d962a3185d58c8c61f96223185328f0c66fa20f8c9618c2acc68630db31218c118c70630d631418c28cc60630f531018c5aa409493fd184ce8bf461eba0df69be8c3ad443a127d1858c8ef460932191695e8c60f467a31a4b11e8c62742ef53dd184868b74617d635d1820d8974614e639d186b98a74616d631d18235872ea43a304c504b24fb4616f22ed184868db461d3a26d184da8eb4651222ad187ee8cb4616d622d187b58f34615d62cd185398d3461ce624d185b98e34617e628d187658c346175620d186958fd461a362f5186d58dd4654a2275196288ed46171a2b5182168cd46091a235194a88f546140a2d5182118d5461f2a25518b738e54612ba0a6494a8c2de462a30ff510a8cb9447ca30ff918284b94616f236519828899461c723a5185fc864ea54a30a011928c243444a30b851e28c11142dcd2c519bc88d1461ff624518ba38e1461fea28518e998c1460846205187ca8fe462dce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8316f2c9d946bcb099d12f2c9b9473cb2ee514f2c3d7463cb0b4310f2c26d47dcb2ae516724bb961a9e36e595b28253a4dcb0d471d72cad94128d2ae585008cb961c6222e586f08f3961fc20f649672c2de469cb0d831272c299471cb17471472c259461cb0ff51072c3e547ecb0d2317b2c2d0c6ecb0eb9021149d96121e3b6586878ad96142a3365870688d9613063d6587628b596094a35659618895961aa6396586818a5961606316582318859613fa3e65877e8b9961466366585d98af124ccb04bd07c14e99621a62a6587f68259a64cb0b791132cd19478cb0d991632c28d44c91346584bb8919621a6386584928a196142a3065934c881961a323fa58f6e8be96307a23309bd2c8524674927a58ba3873a2774b0bdd15d2c3774432133a585bc88e966b4a3da590c88b6961b320aa69ad2c129c534925a586b883c42734b0eb909964a6962b020aa698d2c2dac434b197708c04fa961b822ea59c1282f426d4b090d1352cd294754b17471552c102c654b0b731152c372c794b0a651652c38b4786134a5848689296141a38a585558a2961c5a30a58539882961f1a3f2587658bc9614ca37d09b92c2f2c4e4b0fcb1d92c29cc564b0e731992c2fcc464b0eab1e92c5d1c31012d2586f18d49614c609929292c118c724b096312124a4960826312584898849608c63e2586b18b8961466362585d9898961b663a25889489b12544b09651912c108c444b0a451e12c3cf4584b0aa51a12c64c4160524258559869b2704b0b791412c3a746f89302586c18809609ca3fc587da84e225f8b099d16fc4df161f6a27c585be8ef160972042295e2c3e0c678b04bd078648f167f0a0fdc9ee2c24345b8b0f4b1ae2c2b2c4b8b0a731ce2c35cc538b0bab18e2c13ac438b0fdd1f62c12745d8b0e9d1b62ca9e41f1926c585818eb163f1e0d029562cec14658b16751162c6ed4798b04131662c258c698b1f551262c118c718b0ae31462c2a4c618b0e531062c12cc7e8b0fb317a2c28cc6e8b0e0d13a2c260c768b208515a2c3c34668b394511a2c27247a8b0f7916a2c34e46a8b318512a2c11741f05394582008a516760a31458b3a88516376a3e4582098b91612c636458faa8991608c63a4585718a9161526324587298891609663c4587d98b116410a344587d1891162252384587808a1161bf2304587488811608f227b09fc2c35745f0b3dd117024de160802278582308ee1617420f0095c2c1004670b04a511c2c2a947b0b092116c2c2d041e013585820089616094a398585528a6161b8a1a5c98c2c1004430b0fa31f42c3a4c5d0b15a907804da160802268585188ea1631222a8585588ca161d22228584888f2161e022c8586c4813a2690b0b6b1242c76f4710b0a7318424a2161d720ae89842c2eac28c1208585188fc1613062f0586ff8dc161ffe33049382c5e241b053b0596028ac161b120f289982c3624460b0e111e82c29445a0b0d911a82c2ac44a0b09391c82c13a4520b0d691882c3c74420b04c31f02c2fa41bf12e0586c18d8161d3a13ec9302c37fc740b04131502c2ccc640b09291102c2ca4780b0b8907364b01608023405897a890161652380586998a0161d9239789802c1004400b09e31ffcc2f8c5ff32f791bfcc118c4ff309631dfcc104c57f3093319fcc627447f31dd11efcc348416512df985bc8d7e6157225f98588837a273f3040114fcc383463f30fff10fcc2e247df30d89177cc3c346df30a33137cc34cc75f30463157cc3d8c65f30413117cc254c79f30d53167cc2d8c69f30b29127cc3c0471f30d21147cc3c9461f30945107cc3a547ef3099519944bde61c1a377984f189de617c63b7982318ade612c63379820988de61aa63d7984998b5e61e1a35798c4e895e638960f289cbcc77241e01297984f18c5e617c6217982318f9e612c62e7982098d9e6126626798c4e84bd274f3189d05944a9e61b0632798a6683d2a44f325b906b74f1e64b72047e963cc5e6c68f31949123cc4d4c70f31e83143cc36a460f309a1103cc2a6c7f730f2717dcc2bec6f73123d13dcc279c4d313bb98a8882802577304dd07a74cee608c623b986b18f6e617662db986d9877b26b7312a107c6496e67d7239b985378a6e61b7e31b985bf886e64a3226989f5cc86645d7309251b5cc4ea4657126b987188eae61b6a2ab985b883d9265730467181c48ae6121a3cb9858c8b2e61e3234b9824c892e61f1e38b987fb8a2e6176e30b984ce882e63d723f3985b58bce61ed63739853989ce61ce63b3985d58ace61716333988ee82ba246730a011e9cc12745a7304c51a9cc3f744a730b6b1c9cc3dac52730aeb189cc29cc42730e731f1cc2dcc5c730e2b1b1cc37cc4c730fcb1d1cc34ac54730dab191cc139444730df51e1cc25d458730a951a1cc115448730a551c1cc3df450730dc105e84c0e61c62203984868ff661b062fd9934c8df661a6a27d9859a8ef661e6a2bd9825a8cf6617ae23d985f78f766083e2dd9986c8d7661bea25d985558e7661b5629d985398c76616e621d987958fb6617562ed985758db663d7226d987ee8eb661e1e2ad9824e8cb661e3222d987c68f36612ba2cd986968d366125a24d986ef8e36609aa28d98d3e828fa61b30dd5106cc2b9c78913f5985368bd66376a37598b3a89d6612c63b5985718ad661526335986c988d661ca63d5987d98b56622523559851889566130639598b868a5661a06315985818856639523e5987bc8b96608f23659853c8996615623a598c488a9661f06325984888896617d217ec9e2cc2de458b3090d1a2cc267448b31eb91c2cc2dac50b30f6b182cc2bac40b30a731fccc39cc5f330b731bccc262c4f330bab1dccc2e2c57330fcb19ccc36ac473309651eccc3fd45b330a051accc13744b3304691cccc2ba45333095d18ccc3f341f192199954c8fa661b3e2e9987cf8da661e5e269993248ea661baa2190954cc8c6465330f19114cc1264793313a9164cce26469330d2f124cc107c4a3138999f8c8a2661f2e309987fb882667632) (ReplayFast.packedGroup 6 0x3d6d90348b5b609ca356d92da895b61c72396d84dc8a5b60822316d8788885b612e23e6d86a08b9b615e2366d87d3899b664da3a6d86bb8a9b6675a18c09936c91b444db33ad1e36c383c58db0e4f1a36c650c12bd246d86ff8e1b61ffe286d85878c1b61f7e206d85e78feb613122fad856c8deb62cea27ad84b18eeb615262bad825986cb2675b3e2d11d6cd6b47b5b0f5916d6c2b64145d35ad86ff896b61ffe39ad9c568a6b61d9e31ad86c7886b652f23ead96028bab63eaa36ad820989ab614263aad87098aab608c632ad853188ab612c63cad87d18b2b6092634ad8799892b61e3a36849c56c82b4515b0b8f1856ca9341bed20ad9ca28fcb617ee2f2d94928dcb61652272d84e48ecb61d92111a9596c2434665b0bf31196c3fcc7a5b0a731696c35cc6a5b0bcb1296c11ac725b0f8d1496c2b34625b1e111096c3f9412c93e2d8ba38b8b6645a362d87fa898b615563a2d85398a8b6175629a49916c38c4445b0b791e16c2434585b08f51a16c3f94485b09711c16c26e4505b3bcd1816c3e34405b0bab1fe6c29cc5f9b0ef31be6c2f2c4f9b091b1e9a4ef36121a2bcd85668cf3625c223cd84b28f73616362dcd85b9810aa6b9b0b1912e6c1264739b37d506db4a736080231cd85188873612023ecd84988bb3611f636cd86ad89b361632274c9d66c2434559b0beb1966c106c459b0e1b1e66cf744599b0a731a66c35cc499b08f31c66c2aac519b091b1866c11ac419b0a0b1fa6c3e345e9b17471ba6c588c25c1274d85bc8ed36121a2b4d97468cd36155a234d91c68f53608b62d4d88968d53615b2254d85668e5361d9a294d91268c5363c22214d8ba38f93628da2e4d875c8d9360972264d872d8e9361eb62a4d84c48c936524a0f289126c38c4789b04751626c23d4689b09751226c3f94709b0d3b1426c2594609b240d1026c2f2c7f1b0a2b17c6cbbd46f1b0a7313c6c23cc771b0e5b15c6c2fcc671b0f8b13ba48e362b023d8d85d58b63608d6358d8539896361ae6398d87798a6361796318d85558863612363e8d87f98fcd25d1b27051b46c3dac4d1b39b51d46c39cc551b0fe51eda4ca360836228d9ee88f2361ae62c8d8235841b2691b390d070d492361c62388d822889692511b0d831846c2eac411b046b1f86c85245e1b0a731b86c35cc4e1b0f031d86c2aac561b091b1986c3fcc461b041b1e86c5d1c5a1b0b431a86c26d44a1b162302114e43611e6290d850585d1a621b0a9b1086c2bec7ae93e0d87b08b8360936360d867d8983614b63a0d85f68f5d2541b08fb1906c349c7ae9220d84c18f0361a062c0d85818d0361dfa26649206c27f4701b0bc51406c97d4601b1d711006c27e47feb0d0317fac2acc6feb0db313fac118c77eb0d6315fac3b8c67eb0fd311fac244c7beb0f5516fac7a446beb0dc907e8497d609c639f585718a7d608c631f584b1887d617663ef584d9877b25deb04011b7ac28c44deb09831d7acedd455eb15d5197accdd445eb0efd1e7ac258c59eb1ced1a7ac2a4c49eb0fb31c7ac3ca451eb0f83187ace7e441eb0d391fbac2b0c5eeb04e11bbac3b841ed1277597e2825c276eb15ed15bac43ec2ba933758af688dd62cda15d49ebac5afc4c912d7584868d5d6151a257585c68107272eb0e2914bacb9d46f49317586c1885d612ca3e7584da84e225ceb0b791b3ac36644ceb2f951d3ac399c4f692a7582288c9d640ea227585398f1d61de62c7585e58d1d61556247584b28e1d62962287589308c1d6133a0f10903ac2fcc7f6b174717dac3fd46f6b0ddd0cc849ed615ce33b49ddac5604576b122d05554ced66c6a23b5825389ad27b6b09f316dac3f2c6b6b0d1b1e9a496d6510a0b789cdac2dac536b0aeb18dac29cc436b0b731f5ac2fcc5d6b0dab1b5ac5d1c1fe926b582338ead678922ab58ac08cad6175622b582358f2d614e62cb586b98d2d61de624b585e58e2d6155628b5848d8c2d61fe620b5820d8fcd61b062f3586ee8dcd616ba273585a18ecd6136a2b359e9a8ccd61fca2335959083fd27a6b0a01169ac2de46a6b0451129ac3d94726b0965149ac3f04626b0f95109ac108c7c6b0eb9171ac9ae41e2136358500898d61c623a3586c18a8d6170232358538888d678923c3585ae8b0d62b02343586ee890d61756383582358a0d614e6303586b9880d617963fd5820d8bf563a422ae49beac38c44fab0d831deac2c6457ab0f1919eacdd5447ab0f351eeac23d45bab0af51aeac73044bab2b551ceac6b0453ab0e3118eac360c43ab26d51f6ac3f645dab0a391b6ac3ac462a926d587188eb5678922ad58ac08cb56175622d582358f35614e62cd586b98d356179624d587f98e3561bba28d5826e8c3561fca20d587b28fd56160e2f559838837da6eab1cc113aacfe5476ab335515aac137416b53355871888d561b063d559f2a8b5561fb23555851c895561f2e395587588a5561b623155852188556244222b89f2acf1245cab1ac11b2ace9544cab04dd05834e95616f22a558ac08c9561756225582358f1563bc22c5585398d1561ae6245587f88e15615562855820d8c1561fea205584da867027f2b04dd05a74be561c62379586c189e56592a3b959e8a8ae56166a3395879a88e561d763d9585638b6561bbe3595850a89656532a399587ea828fa532b0b7918cac69f4432b0f191f4ac3be45d2b08f91b4ac3c3c4d2b33651d4ac2674552b0aad194acfae4452b0fdd1e4ac241430c12c9587188d2561b06249587ec8e2561472289587cb8c2561a5e209585578fc56142a2f1587ea8dc561d5e27158d3e8ec561df22b15847c8cc564572231585568cd927a2b3c49168ac2ab46a2b2e15128ac3bbc722b3ff1148ac2854622b0ef9108ac23e47c2b336517f84b8564c2a24b09b0ac3ce415092615858c8e8561e322a15877c8c85611f222159c0a8f05609ae2c15850a8d05666ca241587ea82b5a702b1581140ac2eac602b046b100ac29cc7fcb0d7317f2c2f2c6fcb0aab13f2c246c77cb0ff315f2c272c67cb041b11f2c3f547bcb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x206385038fe8e1fda12be97d1c24346f470dff13d1c3ffc77472ca315d1c2d7c67470f5f11d1c137c7b470adf16d1c28ec6b470b5712d1c12bc734704ef14d1c39dc6347182d10d1c6eb47d470ff31751c55846d4737011351c64fc75470d731551c7a0c65470fa51151c2ea47947046b18cc4b28e1bfe34a39b918928e1a5e38a3820f8a28e123e30a3868f8828e1e3e3f23823b8bc8e1fda119e9b91c37fc4e4704671d91c8c8c56470a7b1991c3afc6445232387188f48e4a462d2387b08d48e1ce22dc29291c38c472470d831491ce88c62470b351091c3cd47c470bd71711c2ddc6c470df51311c3fb466d13a2393e18a88e1b3629c29911c243444470dff1e11c9f0c58470cff1a11c39ec48470d371c11c25fc50470cf71811c5d1c404721491fe1c83a45f8709ed1be1c3db41f1927c396e18ef0e53862bc3871b8cf0e096e23c3848b8f70e1fda3d0096e1c11ec6b870f7b12e1c296c73870fed0c5f4a70e2e8e31c387f98870e1ae63ec382358bb0e275236c3956189b0e1dee3ac387f6883a255871a410acf4cb0e16f222c386ff8f30e1ffe2cc387148d30e14c224c3854d8e30e4c8628c394a18c30e090a20c385828fd0e1bce2f43877d8dd0e66ba274385f38ed0e082e2b4386b38cd0e08ce234387338f50e15ce2d4382538d50e1d362543913e8e50e629210be94a1c2de462870dff10a1cb90c7c870ba305f34b90e12ce3643913e8e90a4c870dd512c14e90e121a2a4386ff8c90e1ffe224386f38f10e1df62c4385f38d10e082e244386b38e10e08ce284387338c10e15ce204382538fe0e1d362f8390a48de0e248a27838d2089bf27707093d123e4ae0e1c62338387f988e0e13563d8385068b60e081a358386da86d4a4b070dff1cc1c3ffc53072ffd18c1c356443070ad91f41c2d645d070f591b41c43ac4d0736031d41cb40c550729031941c397c4507045f1e41c257c59070a471a41c3e7c49070f2f1c41c3dbc51070e9f1841c10ec41070d9f1f81c255c5e070e2f1b81c373c4e070f151d81c5104560712451981c41b446070d731e81c37ac3eb92d0385bc8d40e1bfe250386d18e40e17460afe9481c2de462070dff1081c2f9c7c070a171701c2e8c6ff9360385bc8980e1bfe3a0387ff8a80e090a320385828880e1bce3c0399ae8b00e17ce3403820b8900e1ace380382338a00e15ce3003850b8800e44fa3ffd86f684afa5ffb1d771e7e4dff6121a27fd86ff8eff61ffe2bfd913e8cff61bce23fd877d8f7f617ce2dfd820b8d7f61ace25fd82338e7f61cce29fd85738c7f6094e21fd874d8fbf61bda2efd89228dbf6288226fd86b98ebf612e62afd85658cbf61f4a22fd8dc18aaa279fb0b79167ec37fc69fb0fff127ec379c71fb0efb147eccd7461fb0be7107ec105c7efb0d6717bec119c6efb0e6713bec2b9c76fb04a715bec3a6c66fb227d11bec2e8c7afb0d4516bec85246afb1a4112bec3e9472fb1e3f14bec2b2c62fb0b050d22485f614023e7d87188b9f616f2367d86ff899f61bc23a7d87f08a9f61cf6327d85d187c6244fb0dff1e3ec3ffc58fb04951a3ec2c5409bd247d85bc8e1f6121a287d86c18c1f61bfe207d87ff8fef6167a2fbd867f8def615be27bd85d1851a2777b0e0d15dec88343b0133bd85bc88ef6567a3dbd868c8b6f61b3235bd874c896f6133239bd851a8a6f666ba31bd84f3886f61e4e3ebd87d38baf61fce36bd857d89af609ce3abd854d88af2557b0d53195eccee41ea522bd85538f2f614ce2cbd9f9e8d2f615b224bd84d38e2f61d4e28bd8dda8c2f6328620bd8faa8fd627e7b0e35050b4bcf615b2373d85368caa24e7b04631d9ec3a4c14312b3d86c18ccf616ba233d84ae8f4f609ba2d3d9f1e8d4f6651a253d85a18e4f61d3a293d84da8c4f65d1a213d9446841b27c7b090d171ec360c6c7b3bdd131ec2d0c747b0beb151ec106c647b0e1b111ecf744787b0a73161ec35cc687b08f3121ec3774707b0bcb141ec2aac607b046b101ec282c7fbb0f8d17eec5d1c6fbb0acd13eec3ad463d93bdd84868af761e8633dd874e88f76136a3ddd9d668b7765d1a35dd855689776565a39dd8ba38a7767bda31dd9916887761fea3edd85558bb761d5636dd853989b761ce63add84c58ab76175632dd85c588b761f963cdd868d8b37608d234dd87c6893762b0238dd85668a3761d9a30dd89708837640d23f5d82728bd764b6a375d871c89d7608223b5d8abe8ad767aba335d855388d7614c209669eaec10045abb0e0d1aaece9744abb2f9d1caec382452bb090918aec342442bb0e171f2ec345c5cbb0d691b2ec34a44cbb178502494e9761c1a2a5d84c18c9761c3a225d848e8f176091e2c5d87bb8d1761efe245d87e78e1761ed2285d84c48c17615b2205d82498fe762f0a0f2897cec28c46f3b090d13cec2ab4773b2b2d15cec5d1c673b3ded11cecc8b47b3b0ff516cec2aac6b3b0eab12cec29cc733b0e7314cec262c633b0bab10cec2e2c7d3b0d1b174ec11a46d3b0f8d134ec5604753b0ecd154ec4b84653b2069114ec96d4793b0e39164ec55f4693b2c1d124ecac74713b3a1d144ec34c4613b0b31104ec111c7e3b0d27178ec101c6e3b0e07138ec3c1c763b0ad915264ac760802331d870688c76130a3d1d86c28b4761f6e351d820789476093e391d85b78a476139e311d87928847613123e1d856c8b87609a6361d8794898761ec60d129d0ec28c4543b3eed190ec3cc4443b04b11e0eca7341fb52c1d87068d0761306241d821e8e076147a281d871e8c0761dfe201d857b8ffb6085e2fed87478dfb615b227ed84c48efb617322bed84818cfb6172623ed853183aca7bdb1a4116f6c3a946bdb0bab12f6c29cc73db0bcb14f6c2aac63db096510f6c3f941fe93eed87188bbb616f236ed848689bb608a23aed99168abb66b9a32ed87fa88bb615563ced87558b3b614e634ed8739893b6131638ed85d58a3b613e630ed85c5883b61f963f6d868d8bdb608d2376d87c689db62b023b6d82268adb6159a336d876688db625c2) (ReplayFast.packedGroup 6 0x28ab82538c2ae16ce20ab87538fcae1e2a2f2b84ce8dcae1332272b98868ecae67162b2b99de8ccae1266232b85ae8f4ae1c5a2d2b84b18d4ae1f66252b87c18e4ae1e86292b875a8c4ae25f6212b959685d1a7c570a011715c38c46c570b791315c3ffc74570d991515ce0ac64570b811115c39c478570a3b1615c11ec68570f7b1215c3c544915382b87ff8a0ae1ace302b86f3880ae082e3fcb85738bf2e1e2a220a9be5c3ffc4f970abf1de5c2d7c57970f1519e5c942c4b7123cb82098f72e649232ca96e5c7d546b971c8b12e5c27f4600939cb87d18a72e1cc631cb85b18872e08c63ecb84b18bb2e1ec636cb855989b2e1f663acb86998ab2e225239529965c244c45971ced1e65c358c599709fd1a65c36cc1a0524cb86ff8e32e094628cb877e8c32e4bea20cb955e8fd2e1a062f4b85598dd2e1b66274b82318ed2e1ac62b4b87d18cd2e1466234b84898f52e54162d4b820a8d52e6296254b85f38e52e16f2294b85d1848f262970b7910a5c9e2c7c97364b1725c36644f65364b9c258992e16f23a4b86ff8a92e19ee324b85948892e1e523c4b99b98b12e2c3a344b85478912e15320ace9c25c2de4509709991825c3a6440970aa71fc5c3a9c5f173b0504d34de2e75e60bb693c5ce62c77170dff15c5c2f9c67170aa711c5c2d9c7b170b2916c5c3ca46b17161d12c5c1374134d398b85008a62e1c62318b86ff8862e17fe3e8b87ff8ba2e1cce368b9b8589a2e17023a8b85388aa2e1ce2328b851d88a2e13763c8b823d8b22e1cf6348b87bd8922e4c92388b86ee8a22e2b02308b85d58822e1d6a3f0b85398bc2e17962ae49b85c37fc4e170fff1d85c119c56170efb1985c2f9c46170d671e85c379c5a1704171a85c2b9c4415250b87188e42e1b06290b9cba8c42e5cea210b859a8f82e1e6a2e0b85eb8d82e776a0df49305ce5d474173f9506ef4a82e16a2320b95c28354244170bff1e05ce5d41dcd2c0b85728cef268170e311205c39ac7017096b1405c29cc60170d731005c2fcc7fe709ab17f9c10346fe70a0d13f9c23d43eb13bf385bc8afce133233f384ce88fce4b6a12fa9ef9c297c5be730a904af4d7ce7ce60b9e92f9c26d425c139f39dd28da9253e70d8b18f9c2e2c43e70a731f79c39cc5de70bf31b79c2fac4de70eab0c404ebce16f22af384cc8cbce1d3222f387fb8f3ce517a0f8e9679c256c69e728bd05ad493ce140238f384868a3ce170a30f38222883ce17b63f7392b983bba5ee70a071bb9c3bdc4ee704771db9c2edc56e70a5b1bd24cdce080223738bda8bbd27ae70a1516b9c7b746ae7183d1c58495ce392a397387558a5ce1ce6317387e5885ce556612fa9f39c37545ce71fc31b39ccef417bd267384d08e9ce13ce2a7385bc8c9ce6586227394a98f1ce1df62c7391d98d1ce15ce2473854d8e1ce082e287388868c1ce66ba207393d98fece17462fb386f38dece08ce3bb293d9c37fc17cd3bb385bc8aece1b3233b3878a84afa47670aad1ed9ccd745b670dff1ad9c2f9c4b670b791cd9c3ffc53670ba318d9c2db443670eed1f59c2fb45d670d991b59ceacc4d670f1506b34eace1cce22b29559c3a74656709b504b248ace27523cb3820b8b2ce1d3634b387ff892ce1ace38b382538a2ce121a30b387c6882ce17563f3382358bcce14e6373386b989cce12963b3385558acce1236333387f988cce08363d3385738b4ce08ce353390a4894ce1baa393384b38a4ce16f23133854d884ce142e3e3387f38b8ce09ce36339819898ce6f0a3a3386ac8a8ce13b2323387d1888ce1cc63c3385d38b0ce08c6343384b1890ce61a6383385fe8a0ce15661f7a9819c259c406737851fe9c3e8c5fa70e631be9c2d8c4fa704631de9c258c57a70f6319e9c2acc47a70fb31ee9c34cc5ba704671ae9c85244ba717471ce9c834c53a73f3d18e9c13644da521d3874e8fb4e136a2ed39e9a8db4e5f220ff49369c38c475a70b791569c360c65a70da71169c3ad479a738251669c3fd469a70b431269c33d471a70f231469cd85412e130d387ea83d9a41a70e0d1fa9c260c5ea72b531ba9c10f44ea70a3d1da9c240c1dfd2b53850b8cd4e09ce235388948f54e1a062d5387ea8d54e777a0f6692a9ccef4087d39539dde8340a52a7092518a9c89f442a70a351f29c2de45ca7090d1b29c360c4ca70dff1d29c3ffc54a73e631929cfa4c44a70d051e29c3c1458a70ba31a29c268c48a70ea31c29c33fc50a70e7b1829c3f1c40a70d371fc9c3ebc5f270d1f1bc9c3afc4f27097f1dc9c137c57270cf719c9c2d0c47270beb1ec9c106c5b270a731ac9c35cc4b270a8b1cc9c3d2c5327097318c9c11ac43272fc30f7e4fa4e121a2e9386ff8da4e1ffe2693877d8ea4e56262a93867f8ca4e1cf62293869b8f24e1f5e2c93868f8d24e1d7e249384bf8e24e09be2893867b8c24e4292209389228fc4e1ae62f1384b98dc4e1596271397e18ec4e65fa090c9589c884c6627110d1189c2de47a272be31689c3b6c6a270f971289c34bc72270baf1489c39bc62270bb71089c36647c270fed1709c73246c270a731309c11cc74270bab1509cc58c6427194505654884e1c623c1385bc8b04e121a341386c18904e166a381385bb8a04e141a301386cc8804e1fda3fe384d58bf8e22f637e386b989f8e1a5a3be3856582e9257c7090d19f1cc38c47c729e31ef1c247c5bc70f1f1af1c36344bc7119f1cf1c8524318129e384868c78e1b0621e389d48fb8e77062ee385bc8db8e121a26e39bb18eb8e42922ae389228cb8e1c0a22e386b98f38e12e62ce385658d38e62c624e386cd8e38e171a28e38c6084afa61c70b791071c3d847ec70a5b17b1c36645b853763850089d8e121a3b6390a48ad8e248a336386b988d8e12e63d6387458b58e1596356398b18958e1e12396385c68a58e318219b098b1c243442c71a41197e4f98e1c622e6385bc8d98e1bfe266387ff8e98e090a2a6384828c98e160a226397d18f18e1f622c6382388d18e1e36246387238e18e178e286387e38c18e124e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cd1d13c2b34544f29071913ca0ec444f3b871e13c2874584f0fc51a13c931c484f0a011c13c38c4504f0b791813c7254404f12451fe3c2aac5f8f0eab1be3c35cc4f8f0a731de3c39cc578f097319e3c2b2c478f0b2b1ee3c2fcc5b8f090b1ae3c27cc4b8f0da51ce3c3ad4538f2d8718e3c1394438f335b1f63c34445d8f0b111b63c25044d8f09711d63c3c84558f0b2119c34cb1e16f222c786c18f31e420e2cc784868d31e4292213a9263c53842e8d38c79ba38a31e16f230c784868831e247a3f4785d18bd1e42921d889ba3c2de44e8f090d1da3c1234568f049d19a3cc51c468f0aad1ea3c48f45a8f0ba31aa3cde944a8f21911ca3c29b4528f0b0515234c51e16f22147891e8f91e17462e479bd28d91e09ba26479a238e91e5b3621909523c4914648f3df31123c35cc788f0fc51623c2b2c2df5344785768911e6f0e384787278a11e3286304787078811e16ba30da9fc3c26845f0f2a73091e4de1e78362787910389eca770f0e6b15c3c65dc6815338786bc827c2470f090d1ec3c84ec5b0f0a011ac3c24344b0f04c51cc3c3d34530f04cd18c3c1394430f0d551f43c370449192e8785bc8da1e1b06268787fc8ea1e1dba2a8785a18ca1e1b3a228784be84cb2790f0a011643c2434690f27071243c3e34710f04c51443c2e74610f09491043c13947e0f0ea91783c2ea46e0f0ac10e8849c1e121a3b0785128ac1e165a3307850088c1e121a3d0786d48b41e7772350784968941e12823907879082752520f0b791883c360c420f04851f03c3a8c5c0f09a31b03c2d0c4c0f0beb1d03c29cc540f0aab1903c3ad417e9220785bc8f01e52962c07891e8d01e1c62240784868e01e1b06280787ff8c01e08a2200797bd8ffee166a2ffb879a8dfee156a27fb875d8efee17ae2bfb820f8cfee157e23fb85df8f7ee13622dfb85af8d7ee147e25fb86ef8e7ee1e2a29fb87ea8c7ee1bea21fb85558fbee1d562efb86d58dbee14e626fb87398ebee16e62afb85d58cbee13e622fb87e58f3ee15d62cfb84ae8d3ee1f1a24fb824e8e3ee12ca28fb87b28c3ee158a20fb85668fdee3d720f1097bdc105c4ef5377b8539824aa4ef70a011dbdc38c456f7090d19bdc3ffc46f7321b1ebdce6ec5af704411abdc29044af70ed11cbdc274452f70dd118bdc3ec442f70e471f3dc2f1c5cf709471b3dc351c4cf70a071d3dc3c5454f70975193dc8eec44f73d751e3dc3ad458f70fd51a3dc37d448f70aab1c3dc3aac50f70a73183dc39cc40f70f2b1fddc2eac5f770d2b1bddc2b544f770ed51dddc395457770f2d19ddc13341f1923bb85bc8f6ee13322dbb874c8d6ee120e25bb945e82c1a7377110d14ddc3c54637713a910ddc38c47d77090d175dc360c6d770aa7135dcf8ec75770fd9155dc28e465770f97115dc34bc79770eaf165dc2abc6977378b125dc25d471770fd5145dc718461770aab105dc3aac7e770dab179dc29cc6e770e73139dc2dcc76770bab159dc2e2c66770aeb119dc13747a770f8f169dca2f46a770ff7129dc267472771eb9149dc2ba462770ecd109dc38b41f193e3b87338b8ee5b36363b9d1d898ee647626489d1dcb66c5477203b13244c8ee1276223b826b8f0ee13be2c3b87ea8d0ee4292243b875a8e0ee73e6283b85e58c0ee3c523724901dc2de47fb7090d17edc360c6fb704dd13edc2d7477b7095d15edc377467b72adb11edc2cec7bb70ad716edce26c6bb7112d12edccef473b70ecd14edcbd6c63b70a7310edc2aac7db7091b176dc72546db70a05136dc5d1c75b725f30b744ab6e12ea32db972d88b6e61b63cdb96ba8b36e12d634db875a8936e1faa38db86b98a36e13560df4986dc243441b7112d1fadc133466b52f5b85f98dd6e1316275b8ba38ed6e08d22b5b94f98efca66b70b7911adc360c7ab70eb516adc3f546ab70df512adc2aac72b70eab14adc29cc62b70e7310adc2fac7cb70d1b17b24b96e1402365b87188996e121a3a5b86c18a96e6d36325b88968896e1d6a3c5b87ea8b16e159a345b82668916e1bea385b85558a16e1d56305b85398816e1ce63f9b85f58be6e1be6379b87e589e6e1a563b9b868d8ae6e604a339b85a188e6e1aaa3d9b86b88fa925b370b791acdc2c144b3704051ccdc266453370e9918cdc986c4337369b1f4dcaa6c5d372cf3052d4da6e122e269b858b8ea6e517a0496954dccef465371441114dc725479370eab164dc39cc69370d1b124dc3ad46135389b86a78a26e517a0d0e984dc243441370bdd1f8dc25745e3735b9097d4dc6e1c1a271b87d18ec6e1cc62b1b85b18cc6e08c6231b84b18f46e1ec62d1b82098d46e1566251b87d98e46e1a66291b85948c46e2252211b86818f86e16062e1b85168d86e74920f0c930dc25dc7437090f150dca2f4129d321b85bc8886e1b3227ea9e0dc383458370a151a0dc60f448371edd1c0dc5dec50370aa5180dc3c34403735851ff5c25345fd70fa31bf5c94941cc527eb85008efae1c622beb87ff8cfae4dd623eb82208f7ae14822deb87d88d7ae1c8e25eb85e38e7ae128e29eb86a38c7ae1e2a21eb973a8fbae12ea2eeb875a8dbae6c1626989375c280475d7090d1575c443465d70f151175c4ea479d7276b1675c2e1469d704451275c2f6c71d70d2f1475c260461d709ef1075c3bbc7ed7269917b5c25d46ed70eb5153a49dae1c623b6b84868adae5cea336b9d3588dae1f2e3d6b87588b5ae1d5e356b8557895ae12ea396b875a8a5ae1bea316b84ae885ae15563e6b85398b9ae1756366b8ac0899ae46720f8c9d35c280454d7090d1935c9a6444d739751e35c3bb458d70b6d1a35c2e0448d70b3b1c35c24ec50d70f8d1835c25d440d70eb51fd5c2eac5f57169106fa4deae739627ab9bc28eeae34fa2bab877d8ceae1cce23ab85ff8f6ae1dce2dab82338d6ae16f225ab93d98e6ae174629ab9f158c6ae154e21ab96e58faae49962eab91e58daae165226ab87948eaae66e62aab874d8caae082e22ab85738f2ae27522cab85bc8d2ae121a24ab84c18e2ae221a) (ReplayFast.packedGroup 6 0xaa71367c1264759f0ae71567c119c659f04a71167c9ca4799f0e671667c259c699f0a3514a44933e140238cf87188a33e088230cf85208833e1da23f4f86e88bd3e1f62374f823889d3e5a6e0a469da7c2434569f0d8319a7c24f4469f0b3d1ea7c390c5a9f09431aa7c3dec4a9f09271ca7c397c529f0eb518a7c28d4429f14691f27c35145c9f17471b27c11544c9f377b05f94e93e155a2a4f820b8c93e16f2224f92878f13e1c522c4f86cc8d13e2752244f85bc8e13e751e284f91c78c13e671e204f876d8fe3e130e2f8f87cb8de3e1a5e278f913c8ee3e120a2b8f851a8da5a671f32651e6048e3e1c623d8f85bc8b63e1b06358f859a8963e1e6a398f875d8a63e158e318f85eb8863e083e3e8f9e3c8ba3e120a368f87fa89a3e146a26969d47c2de4551f370f1947c9924451f0ebb1e47c2b1c591f041f1a47c377c491f0d9f1c47cdf2c511f16a91847cbe54411f09051f87c60f45e1f0f19089c4dc3e1c62270f86c18ec3e1fb22b0f851c8cc3e1f2e230f86978f43e155e2d0f87978d43e4572143c9287c2de4721f240f1487c5464621f2c0f1087c883c7c1f04991707c29b46c1f043b1307c291c741f0f2f1507c9924641f0b05179e4883e5ee63c0f85db8d192581f0f9f1a07c29b411ed240f84928e03e2752280f90078c03e7dee0b769007c2de47fef33f717fbc3e1c6fef0d2f13fbc28d477ef1b5915fbc2c14432133f798fb88fde1db63df784c38b7de1f2e35f785db897de093239f79d798a7de146a391898fbcfbdc43ef346517b94fbde09322968977bc28046def0e31137bc2de475ef0dff157bc2ffc65ef0fff117bc2b9479ef39b7167bc2e0469ef0f81127bc378471ef0be1147bc3f8461ef0a71107bc39c47eef0a3b17bbc26ec6eef047b13bbc39ec76ef0f7b15bbce25c66ef0ba311bbcc1dc7aef0a5b16bbc12646aef397712bbc29b45d2d397785bc8a5de6e363177875a885de50ee3e7784928b9de146a367790be899de1a8a3a77948b8a9de140a32778582889de1aca3c7784ad8b1de1456347784ce891de13d23877847983e2a50ef2c97021d4c1de16f2207786cc8fede16ba2fb79edb8dede155a27b787f68eede08762bb7826e8cede592e23b7858c82d6a7b6f0d8316dbca2446b6f0b4312dbc25747ba139b788868a6de140231b78718886de16f23eb786ff8bade17fe36b79c4b89ade4c6e3ab782208aade148232b7876888ade1ba23cb787d88b2de08e234b78763892de178e38b787e38a2de124e30b785d1882de5a6e3f3785238bcde766e3737964b89cde163226549d9bc2de4566f0aad199bc29b4466f26491e9bc3664140d2d3785bc8d4de5dae253785038e4de0932293791dd8c4de146a21378dbe8f8de43222e3784958d8de245a1a40931bc2804746f0b79151bc2434646f0dff111bc2ffc786f3f57161bc2e14686f0445121bc34bc706f041f141bc287c606f091f101bc347c7faf0f1f17ebc2e8c6faf3ad713ebc249477af3ed715ebc11dc67af049911ebcba5c7baf371b16ebca45c6baf0a0f12ebc267473af0a3514ebca0ec63af24f310ebcd23462e93ed785bc8bb5e1b3236d787f689b5e146a3cc09d6bc2de455af0f6f196bca35c45af0d991e6bcb9d459af21911a6bc2ab449af2c971c6bc2c64398128d7823b8c35e223220d7824c8b25a7eaf04a717abc48f46eaf27b313abc38c476af0b7915abc360c66af0ba311abcfa5c7aaf0b3516abc3cd46aaf0ab512abc350c72af0abf14abc2efc62af279710abcde5c7caf2257172bc3c3c6caf3257132bc2ddc74af0d99152bc3fb4532d3257945e8fe5244af0b791e2bc266458af099d1a2bcf16448af1a411c2bc2eac50af0a73182bc2f2c40af0aab1fcbc25945f2f0ea506fa4de5e16323f9493cbc367c772f2d9715cbcb25c672f0b1911cbc12647b2f260b05bb4b65e16f2359785568965e2a32399786cc8a65e78f2319784ae8865e120a117a9f4bc119c792d2e9785568c5a26d2f1ce9134bc2aac752f09ab154bc29cc652f0d73114bc2eac794d3c97820b8d25a592f37ab1a034d25e7e2e249789d48cef2712f0dff144bc2ffc612f0915104bc345414fd3f1785bc8bc5e4ece371789d489c5e662e3b17891e8ac5e174627b2998bc48f4462f21491e8bc805c4f652d179e538d45e1ae6251787f986c7a722f2fc304864a45e0802311785188845e1bfe3e1785ff8b85e1ffe36178b3a8985e376a3a1784b18a85e3eaa321785718885e13a63c17870a8b05e1aa2341785a88905e1c22381784888a05e1e023017854882ac2402f37a51ff3c12645fcf21e71bf3c86444fcf29491df3c2ab457cf23e719f3c2d746dcd23e784868f79e09ba2de78e4a8d79e155625e785398e79e41ce29e797ad8c79e1d9a1d8890f3c2de47dcf0b051773c1014453536e785bc89b9e121a3ae786c18ab9e140a32e78ba388b9e17e63ce785058b39e14e634e784798939e123638e7870d8a39e168630e792f98762241cf389b1fb3cdeac5ecf0e0f1bb3ca2f41c9d276785aa8ed9e534e2b67868c8cd9e16322367878c8f59e09322d6789d48d59e16f2256786c18e59e1bfe296785ff8c59e4b4e2167853f8f99e19ee2e6785678d99e151e266784ba8e99e420e2a6784868c99e654e2267941d8f19e42922c6786b98d19e15ba246784b98e19e1d16286782558c19e1f1a206785ce8fe9e4f4e2fa782668de9e1dba335a93d3c3ad4774f0df515d3c2aac674f0a7311d3c2fcc7b4f0beb16d3c5d1c6b4f2e871e434969e17fe39a79d538aee2534f21a718d3c25d4247921a789d48fa9e494e2ea787148da9e4f6626a7891e8ea9e16f22aa785d18de92654f0ff31153c5d1c57053ca784b98b29e159634a789b08ec4a494f0b791c53c360c514f0dff1853c2ffc414f38c71f93c29fc5e4f0cf71b93c849c4e4f39271d93c3f14564f3d271993c3a8c464f09a310804f49e6a4e2d279300849126a4f17471293cb80417e5392786ff8a49e08be312785368de1a424f090d1f13ccb1c5c4f048d1b13c3d344c4f))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd733e40c37acb9037b013640c2a0c99030e833a40c33f4a9031b853240c6b9489030e7d3c40c7d74b1030f8d3440c121c9103042d3840c3ee4a1030b593040c2b2481030e593f80c3e4cbe0304533780c118c9e030a633b80c104cae0326053380c38cc74f14701943482de2f6030b792d80c3814d6031d7b2580c78f47c217301b18094c0649fe0a16b180c2a6c860309e73e80c119cba030e673680c3a6c9a030ae73a80c3bec5dfd5501927f994061baa4501ac809e4061c6a047eac80c2becd2030e0d2480c260ce20324ff2880de804c2030b0d2080c2e0cfc030dbb2f00c3eecdc030dc72700c36bcec030e1f2b00c3dfccc030f772300c24d46be57a01927f9680694026a01871a833ea940324ff3900d8804a4030e35054f5880649fe42018bfd9f00615365c01ba009b006146a4c01927f84dcae80324ff2a00c55acc80324ff2200d8004f00324ff2c00d2004d0030e3520005200649fe70019ddf940061c6a0d6eb000c38d4093d40019eb9810fa7fff0fff17ffc93fc6fff0d3513ffc3cec77ff0abb15ffc2d1c67ff04c711ffc375c7bff09af16ffc3fbc6bff0f3f12ffc12fc73ff09bf14ffc357c63ff0fbf10ffc3c547dff0e35177fc2de46dff090d137fc852475ff106d157fc864465ff0b05117fc381479ff1245167fc35cc69ff0deb1f54493fe1c0638ff82738a3fe1e4e3e7e987fc567c41ff3dc51fbfc3f745eff1e3d1bbfc75ec4eff0f9d1dbfcdc4456ff12fb19bfc395c46ff0f571ebfc28545aff0f911abfca5fc4aff04191cbfcb4943ea9297f91e28c5fe1e2e217f87ce86f727cff09e71b3f4b9fe4cfe0d829b3fc3f9c4f7d267f8ac08e9fe17562a7f82358c9fe4292227f85398f1fe1ae62c7f87ae8d1fe1de6247f85e58e1fe1556287f848d8c1fe1fe6207f84e58fefe08362fbf85a18defe2e8e21d293dfc3e9c577d3bbf86ea8b02a577f0a6719dfc2bec537d23bf9e8f82de27b7f214916dfc56046b7f159f12dfc78f4737f2c790ebd4a6fe7f0e31bf959f886fe1baa3ebf968f8bafe1ab236bf856c89afe247a3abf874d8aafe1df632bf86ff88afe17ce3cbf85bc8b2fe174634bf8553892fe1b3238bf87ff8a2fe1ace30bf878a882fe082e3f3f854d8bcfe4b72373f87f689cfe1bce3b3f973a8e992567f0bff199fcb37c467f0d591e9fc33e45a7f0ad91a9fc3b9c4a7f0efb1c9fc4434527f0e9b189fc2804427f0dff1f1fcd37c5c7f2c3f1b1fc39044c7f0d9b1d1fc3e5c547f0bd7191fc38dc447f0d371e1fc12dc754d2c3f86ff8d0fe17ce243f85bc8e0fe1746283f85538c0fe1b32203f820b8ff7e08022fdf85188df7e73be27df85708ef7e1dc22bdf84f08cf7e09b623df84ed8f77e09762ddf85dd8d77e6a3e25df900f83f6a73bf25b914efc4ea463bf0e6710efc56047dbf0bab176fc29cc6dbf0aab136fcab7c75bf04671d534ab7e1c6232df86c188b7e166a3cdf879a837d259bf20df168f4d37e1ffe24df86b38e37e1bfe28df891e8c37e1e2a0be6906fc2a6c7ebf27b317afc48f46ebf0b7913afc2e8c76bf13a915afc2b9c66bf0efb11afc129c7abf0e9b16afc119c6abf0e6712afc443472bf0f1514afcf97c62bf0e2910afc105c754d3e5f97b98b97e0932365f820b8997e16f23a5f90a48a97e634a325f941d8897e413e3c5f85ea8b17e14da345f87b38917e654e385f875a8a17e1ae6305f85958817e5b3e3f9f90c88be7e3d72379f874c89e7e1d4e3b9f84d38ae7e29f6339f956288e7e16ce3d9f82268a31a5b3f090d1acfcea7c4b3f17471ccfc2834533f0eab18cfc39cc433f09f31f4fc8e1c5d3f099d1b4fcfc7c4d3f0e2d19dd4ea7e1b062a9f85f98ca7e1416229f85398f27e11e62c9f85558d27e1c36249f86fa8e27e12ea289f86ba8c27e354236a4904fcec7c12cd3f1f85bc8bc7e1d6a371f9b5289c7e734a12fa9d8fc2de4563f2949198fc6904463f0b051bd44f47e1d3223c4968fc2a6c583d351f98d28947e4292391f8ac08a47e2b3e311f8ebd8847e478a3e1f87ce8b87e12ba361f95c48987e1ab63a1f871d8a87e3ae2321f89518887e09c63c1f853c89cf2583f3f871a0fcbbdc483f123d1c0fc2de4503f2b17180fcdfbc4f65201f913e8ffbe42922fef9c8b8b45a6fdf110d13f7c2de477df0f1515f7ce93c67df2dcf11f7c38a47bdf0d9916f7c4ea46bdf041712f7c280473df0e3114f7c2de463df0d8310f7cb9bc7ddf04411777c29046ddf0ed11377c374475df0bb11577c3ec465df04711177c251c79df2d371677c933c69df26491277ca73c71df0a151477c560461df0b191077c3c647edf0ef917b7c2eac6edf046b13b7c2c1c76df090715b7c29cc66df0d7311b7c26747adf0bcb16b7c246c6adf09cb12b7c106c72df0a6514b7c3d7462df0b4310b7c26d47cdf0eb915124b9be16f2366f86c1899be40de3a6f86a18a9be1d76326f820f889be60de3c6f86cf8b1be6f96346f94e7891be5f2a386f92858a1be120a2f0e9837c3fb4471d206f85bc8febe575e2faf87f68debe775e27af876d8be3a775f326510c84aebe6b5e33af94e788ebe16323daf878c8b6be15f239ae9ad7c3cbc4b5f2a651eba4e6be1c6229af86c18c6be5f2a21af96178fabe1fb22eaf821c8dabe147226af876d8eabe1f2e2aaf86978cabe155e22af915c8f2be1fee2caf87c78d2be2b0224af850a8e2be133a28af85d58c2be1f5620af82358fcbe14e62f2f87398dcbe1ae6272f86c58ecbe12962b2f85e58ccbe1556232f82258f4be13962d2f84f48d4be15d2252f8e308e4be14ca292f82088c4be1552212f82548f8be3ce22e2f848c8d8be1dea262f82488e8be12ca2a2f87288c8be148a222f85718f0be3aa20aa49617c2804685f3cc11217cbf3c705f0b811417c3e04605f095b1017c56047f9f099d18454bf3e140237cf848689f3e50763bcf9cba8af3e170a33cf822288f3e141e3dcf84ce8dfc25b9f31cf1ae7c24944b9f29cf1ce7c1264154d29cf9bd58de1a639f3b4f10e7c4ea47d9f24cf1767c3a6c6d9f) (ReplayFast.packedGroup 5 0x48a1824d9c286147650a187dd9828608f640a187bd9fc86e0420cfaaf90c38c4de430fff2790c93fcee430f512b90c3ec4ce4304712390c3c6cf6430e472d90c371cd6430bc72590c249ce6437021059354c861ffe6321927f90c8627527d21ac909748613b66d2186c3934861a5e7521827795486083e6521870f914861e3e7921b81082a7ab243110d3490c119c92430b793890c360ca24324ff3090da88482430e433f10c27fcbc430bd93710c2fb49c431dd93b10c27acac430deb3310c29cc8c430d733d10c2fccb44309ab13d25a88616f24a21927f9c886b8425221a210988861bf6422187a39f086c8420d26ae10c2de4d84324ff2610c366ce84304bb2a10c23ecc8430bd91edf5108649fe7821a8109608617ae6821851b920861d6e702185f68f302a04324ff3010dbf0480430bed3fe0c5604bf83047f10a45bf0616f24fc1927f9df06d78257c1823f99f0655be47c185ec9ef0613565bc18962836aad7830b7925e0c93fce7833e4129e0cf6fcc7830bd907bf50f061ffe7dc1927f977061baa6dc18df69370649fe75c1bc80957061c6265c1927f91706c38279c18538967061f7669c1823d927061ef671c1867d94706126a3e0cb0e0c93fc83835ec13f60c38d411fd5ec1927f9bb06a0024ec1927f9db06e58256c187a899b061e3646c186e39eb06124e5ac185939ab0617da4ac1849a89a62e58324ff2960d7304c58309c72160c289cf98344c106935730649fe6cc1a5a093306b18274c186dd953061af664c1847d9130617da78c1849a8c432b18324ff3460c279c91830e353860c127ca183096f3060c3efc81830a9f3fa0c27fcbe830eff37a0c3adc9e8325533ba0ceefcae830a3533a0c93fc8e83095f3da0ca834b6830aad35a0c5dec43114b4185bc9cd06121a5341927f98d0616324341878c9f506f2825d41a3209b506146e4d41870f9d5061afe554187bf99506091e4541af208133af2830b792ca0c2434d28324ff24a0c366ce28309db28a0c35ecc28308fb20a0c396cfc830d5b2f20ceefcdc830bd92720c2fb4ec83099d2b20c7ae4cc830d5d1a425190649fe7a41a520969061d6e6a41849a99102948324ff3920df104a48309353120c3fb4848309ff10dc5f10649fe5c41b2209b106153e4c4184ff9d1061d9e5441973f8a832c8830b792220c2434f0830d832c20c2f64d0830bed2420c9a64e083093d2820c34f4c083098f2020c120cff031e0d0f5c57e061ffe6f81927f93e067ffe7781a1c095e0609326781820391e061eee7b8184fb96e0611ee6b8185bb92e061cee7381822d94e061e2a6381871a8bdca870313a93ec0c129cbb03041736c0c44349b0304013ac0c28c4ab03090d32c0c93fc8b030f153cc0d5404b303730134c0c2c0493030f5138c0c1344a3030ad130c0c126c83030a873f40c361cbd030f473740c271c9d0304273b40c349cad0304073340c85248d0331a53d40c41b4b5031eb93540c8efc95030e073940c341ca50347013140c49148503)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7f61826f97d861c6a4360b7b0c93fc9ec30e35055b5dd8615f65761879399d8614ce476187d3899caf6c30dff2db0c289cd6c30b3725b0c11bce6c30b1f29b0c33fcc6c32673295050d861bfe7d61a6b097586086e6d61a950825fa9ac304013ab0c2de4aac30e0d32b0c37fc8ac324ff3cb0daa84b2c30a0934b0c242492c30d0938b0c266ca2c30b9b30b0c27ec82c30bfb3f30c365cbcc30b973730c115c9cc30ed73b30c275cacc309373330c2adc8cc34c613d30c3c54b4c321493530cc69494c34aa13930c41b4a4c30e833130c7ae484c323bf3e30c3814b8c3157d3630cc3fc1e2d4c6182009d18616f254618706991861bfe446185ff9e18649fe5861ad509a1861412486187049c186121250618684981861612406184cd9fe8617365fa184fd9be8617f64fa186cb9de86172e57a1822b99e861dae47a187eb9ee86126e5ba1855b9ae861e2a4ba1a5509ce86429253a198d298e8620da43a191df9f6863d725da1a3809b6861e2e4da18abe9d686248a55a1987f996861ae645a187029e6861b3259a185419a686370a49a1870b9c68619fa51a18d72986863eba41a1874b9fa8616b25ea187dc9ba8612524ea18aa882962ed430dff2b50c2ffccd4324ff2350c2bfcf54352a1073f56a86247a6aa1a95089eca954309eb3950c427c1bd552a185bc98a86bf0242a187149f2861b325ca18d7d9b2861c624ca187ff9d28649fe54a1a1e099286be4244a1a9909e2861ec258a185389a2861ce2) (ReplayFast.packedGroup 1 0x1b38649fe4ce1aa709d3865a06123caa70c48f4c9c37b612270ddd84f1c370e12c70c3ffcd1c30d572470dbd8486c170e186ff943861ffe60e1a95090386ed42)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| neg 32 ||| pos 76 ||| neg 106 ||| neg 119 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 32 ||| pos 76 ||| neg 106 ||| neg 119) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 32 ||| pos 76 ||| neg 106 ||| neg 119)) (b8 : f 8 = true) (b12 : f 12 = false) (b32 : f 32 = true) (b76 : f 76 = false) (b106 : f 106 = true) (b119 : f 119 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 65, 152, 213, 239] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 32 ||| pos 76 ||| neg 106 ||| neg 119).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 65 ||| 2 ^ 152 ||| 2 ^ 213 ||| 2 ^ 239).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h239 : (2 ^ 239 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h65, h152, h213, h239]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b76 b106 b119
