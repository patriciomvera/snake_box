import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939850883) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 8247209713667) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517546404981246148614))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 18143619768329))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723149)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810447) (leaf 61027123585039))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 99517816152213) (leaf 134702859460773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 1613893) (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120437257))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 130305886822541) (.fork (leaf 52232238784583) (leaf 52232238784527))))) (.fork (.fork (.fork (leaf 61028197523471) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 114912858267791) (leaf 131406606508239))) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 139639713815581685712470158)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594038632592)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 121510330785989))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134705007206549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426780905495) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804116164759) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 119311441764505)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 105181121531399715726983244)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1826911) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212113) (leaf 141302345474265)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012))) (.fork (leaf 139104127393965) (.fork (leaf 148706731317236538923385004) (leaf 148707174052606756504830124)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 62129722499121) (leaf 70926084153425))) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505993) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4424081) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4538781)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4440557) (leaf 4489709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 745483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x481102002249d154e8ffe47ff95619102c0466024e01cc41d6e0760076381da81dae8edb076f94a7d140c0a07050503aeda92b4586154e8ffe47ff955290a700e6f073901d841e1607be07bf03e280f8c8f8f03e403e581f2e50fb03e0b3b641f368cf22ab6a282ca4501d42aaa89afb4537035ed0d80867a067f034381a36067e1ece948a0154e8ffe43a822c982270554d2820225bc8dac8a5f07ad216d80c63413a1ffc8a6e251d01d41164c3d9d28aca2d689e6085aea0810fff2a3ca2d68aa828f0e078f22dac0f10ced97ed50fff2a9ea39d8a2083a1a1ffe553543b201db116d60766676c816d83b942a9d1ffc8fff2a93a3e980fe08fe7297a2282c0eac8b3607df33b640b6c3fba154e8ffe47ff954711f5687d807db14a7d141653e102db4ee18553a2ea9194e8ffe47ff95200a9f28bbb0623818901894062603e602ebc0bb40ff2694fa2818140e050405050282c15740aab02ac015680f54879e475935254097c07e25fd9816e00c983fee1ffe549a07f783fcc0e840f8e07d503ffc09c4163e4553a3ff91ffe0afa276c9403d14dc549f27ef03d3d140e51e96a1682fcc35f68eae46bda35f90d80867a067d033f81a360d26033f1533912f43f7b477ba375da1ba0db625e20f76832a23ffc21c854b4442b821fc3a988ef746d7a1b6924f450dd25ec01b601b6c0f7643d921c201c8c0e4f1f06148a4159c8a8a065fa1905fc0419511ffe10e405b783bdd24f450dd091803dd997b04bc4650e81ec91b6c063125060393c7c180c9f691481904e4c43ffc140c050828f4b50b475742a9d1ffcd49247d98eaea94fc439015f44ed99d990aa747ff352351f3443eea53f548a457d016daa41d521ca53ed1751f8d0aa747ff2282c16d70f429db207fe286ad29f87ff83eb80ff0d47a676c816d87fd42dac3f0c3ffca80834240553a3ff91ffe5465476b03c6c1f4c07f047f514bd1a85e0a06050583bd9a05650e0029b53cea82d03ffca2d60fff2a1283fbc1fe40ff3074303e381f540fab2a1783bdda86a0eae44bd143f915f4500f4537821fc0a1050182a2221584158c501e24e12249909248db619b6d0e68200a12516c6eb65d1b06836d8124c849246e392e9ca86c84b0047f12f39ead5438824a42a9d1ffc8a0b28f4b50b917ff43fa12174f8ea1fc8ffe487202be89db20b260d86915f1141d3b32154e8ffe45979503ca83a8fb303a92282e94fd15f4154e8ffe694fa2818140e0a0b075903a980ea2541044bd9502687ed4fbc74bc2a9d1ffc8e8e07478397d14174b2215f453e2276c9435519e53ffe08008aa747ff23ffc0812044203980399c0e70073a03a001d090e880746294fa2818140e0e6b687d81cf19e0b3c22154e8ffe47ff94f8d1cec0764078703e981f548fae07d98eaea94dd4f8114dd4d4215f4f0da154e8ffe47ff94e9d140c0a0705050282ca0b253d55fc7875887ff94f311dac07f043ab212f8a1c00fbe676cd10087ff84390a7820ff3074301db01f1c0fab07a7b43f915f53b6aa77ebf8f1d2d502129daa1f001f6c0ea65e1b22be89db24ee146795058824a219519fec8afa276c9435d19e453a9453b029dc1f3450e10ea30b2f0759d15585d52329d1ffe505a29cd14e7118160606060783a280edd4d2ea3d28bf3a7330fe7a5e90fff28b583ffca72087f869c883fe99db3194e19e54d360ca88ffe47ff84390a6a0864a29a6a339c0ac20ac60565833c819de067607f983a181f1c0fab065fa1c991c9e8728436c036d80db806f6038001b681c6e50fe457d06bed17f40bff06bda1af91afc86c0433d033dc19f40cfe27ef035580d440d26034f019f81e9e927a091814d608c7c9d4c075722c9a95e42a9d1ffe0a5f052d922bc0f648f7668f6ca0687ff945e19dd3435e0c940590a68b07c907d783fd8175c0bb3293e8fef87ff8d0901ffe52f4299b23fd81fe6d1e9699d94bbe86f4439024f48d26467d035fa832c3ffca2d60ffe47ff84390a5900fef074303e381f5651e945f9943f915f41afb45fd02ffc1af686be46bf21b010cf40cf7067d033f81a360d560351034980d3c0da6033f049e835401230298894bbc75743ffc21c8050827ef03d3da5fa4fee03f62f0f18dc48db60723239291c9e06d8036e11b180e3406f80ea6463e8553a3ffc14be0a5b03d923dd97f7e1d4c2506406087ff81d041dac07f047f5d29f87ff94ba51cee0eca07d5a3eda94e43ffc8afc0ffe47ff84390a5468afa043594b1ca3d29afb4d8702ffc1af68d7e4360219e819f40cfe0687034980cfc046444652f938a03e516b07ff84390a5900e8607c713b162be528fe94e42ea9194e8fff03030303c1d14076e03e482eb81766527c1fdf04004493a4390a3d29afb676906c381af686be46bf21b010cf40cf7067d033f81a0e0d0e068d8342c1a4c067e0232223297c9c50968d170fff28b694404a53658fa8b02481108970f3b817548ca747ff349910bb80606060783b680f920faf05d702ecca4fa077c44bd949f915f44ed903fe233c816e60a6f27f6b4a09164ca82e21c850a00507115dc757d43ec3f04d2b515f44ed903fe233c8a4500aa747ff243901d5e8b2604b7821ac14dc52654d6a11ac036b48aae0de092f35141e3d9d02db4feda86fcff29f7d83ff921c8163b457d14888a4643bce28f4b3b6435f68bff06bda35f90d80bfc8033d033e819fc0d0e0693019f8a48687dc43bc233c816e650a004bd83a99a00c8b260d873fd9a86ba33c80b2010e42914148dd12f60b732805a2838141e4554a46910e4074ba6c3a88443a5d16e728fa12163bce07ff347a59db20bfa05fb06b58a44e4616a41019520b6d42821ffc90e4059306c38a07d462608008927440b02338119e0ec72781147a50ee28bf30d7da33c81af6867a05370346ca41685b628143428059a8cf336806503b875b2fd0412f71542153e0cbf462f147e910e61d4c46d7a1b600dec0e46064fa1498190c3f8b139d0bab65060327d0a4c0c86052502938139e86f6436c038180e341a887ed30bab63503445d137d1aa61ffe51062361145ac90220fff1a1203ffca3800ff303a103b5c1f1c0fab03f803ab9a2ee84f8287d82a9d1ffc8fff087203efda028ced9059302ab815660ab7055d86a818ba006d146d3219e819f40d36033e14298a0f13b328b02092768d3a24dc0ec00ec7076f81d29a36a0771687dcf028325033c8a35e8b5a02dc1443c765d45851ffc8afa0593146a5973b40c61d6c897ba05951881e77058ed15f44ed9286ba33c88afa515a68ce2fbee8674fbeca3200ea628cb03a5da0571b220b5c0eaa42c80439014dc50868f950ffe487202c98361c4fea0d6b1407c9e11195216b43cee0553a3ff9a2f28afa276c945a9a2b4d15d455d81ff9164c0b73287d077e85b5d160a8af07fa87ff945cc7a7c16e0a2bc1ffa90220fff287d9204021c81bffa2c10fff240b076c9e9d076c87ff94168a2c407f807f983e381f5607f0a029457da2b550fb1d970fff0b1d8fbfa76c9640874b03acc86e851582c77513c88f74ed9251d145414bf42a9d1ffc8a06050393c208f2c2a9d1ffc90e4050582c9879dc1bff282d144fc35ac34221f7d9160476ecc65445370283a7ef44390086c42ff8b87513843e0b3b640b6c3e6e154e8ffe6893a2818140e0a0a050590fa87f1e0751087213bd50c940b2f0753a1d391d353b32a2200ecb03f001cf0948ac3d04553a3ff921c8096f05b3095250b6c50d646758299a40e410050db40e371fbaa206d219c04de8d2f4ed9a21304004493a4390119c08cf27a23f4182db50d683ba2283a764c3ffc947e3a1aa204ced97ec50b6b1cf550fb1cf50fee46793d6d87ff963e87ff858ec7574165a2e7c2a9d21c80aae055982adc3540c5d00368a1b491b4c86d4433d033dc19f40cfe06838346c1a16067c0693d0a8836d037ac1bde0e378b9d4bd6094304be7ea50b360ead0a0e0f510b2f1d6710e4093d048c0154e90e4052dced882cb140407e3c2a9d1ffc90e405030281c14144ecc1eaf0aa748720339c155c0ab3055b82aec3540c5d00368a1b491b4c86d4433d033dc19f40cfe06838346c1a6c06b10685819f01afc0d27285383fe80ffc0590059781d69a1500efe44bd8f8c47f904f2e4507400ba83250a59a1150a48df2c47d8902509fa2bf94194a102d0942c770a6ea0b104004493a4390940646520465211918d16d05304950251a7634439015f450822845a6ffca0f01ad6053713f7a32a5421814dc505807530164281742b1c097c10e147533d9c82c850578b1da2be8a0e03fc82804341e0a0b00ea627988e9787ff24390164c11380dff8f4b91194be7ba03f0ffe487202b1c1594097b2815a1de0164c1bff282b93b683ba46becb1dc1001124e90e4240f04810119484646345a251821a8f80e1ffe1ab51e3d04bea05310e40dfd013917f8d3e820800892748720435c1156f90235f68a6e086f035ed0d80d020433d033f8141e0a0e0687019f81e5e9bdc0f43077644bdcf31887202838141f1eb608008927487201198119c08cf039883b689b90c7f69e673d3a0537128fc88f6cf799e6707318fef097b025f0e9782845008823301cc41d96874a425f029b80a113f82165e397e21c34022141f08aa0dcc8dcf436c036d80e4c070a7efd0dda5dee236ec0e52f8321ffe10e407dfb2806807d3b65dbb43ffc1f7eced90ff50ac78da54f2e4325044b890223bce0553a3ff99fda8a07050590fa82c024ff6457d13fc89fea4ff167fb816689e103d2a0b341e2a165f067621c80e67276d8e6b83c8cf4f887203a689dbc1d3a0b5d3cf621cc1ad60d5acfe188721273134bc869146932349d0cf40cfa067f44838b1da2be80b213f7221c804f89d8b0aa745d52329d21c84f3127be93ea1181c0c0f074383b680ef8cfaa45f98d8dd9e9ece3127bf836d81ecc8e4f052f93e98139e89a627e0a21ad50ac43909f6c1b5a46c721b210cf40cfa067981a441a3c127a7ab90aa7487202ab8157609f64350a1a890cf40cf7068d833d80d24f57221c84e3188f73cee27cfbd2f837b21be10db006dc038d03929e8553cc84e553de4165e4f9b4435a97e87ff243909e66447b45f982fd817f41afb67bf835ed1afc86c0433d033e819fc0d1b0693019f89f0a127a25ec13cfc74f41001124e90e404670233c9b8aeeba0c624a0c194d08571ec293de479dd3de221c91fea154e8baa4653a3ff921c84f3545ff82fd817f44f3b679993d390c0c0c0e060783b681d5e8fda671b13d3d8d601b5a455702adc7fde867a067981a440d3206a10d2906e05223089f6434426c49136c8cfa046d023dc1a3ceeba9e101ea208008927487206bed1afc8cfa069313d0d119c08cf26e4074a8872049e821c8297e4d799345a32a443907de0fc0621c8077c075b03a5d361a4d220ee9447b5e97a16ba67dd123a3acc242e364443908ff41f129dfecefe279421ef81f36ced9347f0aa747ff243909e0c0fb703ca01d200ee207dc03fe03fec9e2a8a0705050282c1eae875a422013b247e3d3c3c0eb48b3607e3b1ff810fe3bfa1ffc90e402cb03f1d164c1b0e07aba439009c53b32779d3ba608008409276c873c8200220589db23b2e9df68f0e079533b6606d416589dc24ef3277aa1d490b341f4250c8ced987a10aa747ff2118414163b764553a3ff919d64ee5677413b64b1dc3ec878084a1e1f3d4a455e0203bbd7bd83e7a159e0f9f676c87dc8553a3ff91415378e09c538ee9d928afa973704004493b1b71091888f2023d3d4c8553a3ff9141644b04d7db1e7436043ffc9d928a6e9d8f0fff27628edd83fd528e445bc2a9d1ffc8fff271da12d00acc056002b10f6741fde0ff203a103b5c9c7a0eae450582c980fcccead077bb27091b6c06da0e594580832a23ffc1216086b272da2d680b5c07ec5ea9a36d81c9e0e570397139d09d300f76667d06bec9402c652241a8f3a832a23ffc09b80c872747928058ca40f3a6415483487ff82fcc35f6865246bda35f90d808e464725219e819f40cfe036c01b701a1c0d26033f037f81c0c06f823d7a23297c9c3f0944e723ce90998285a154e865447ff82adc14b64a0147bb26bed190e0d7b46bf21b019054067a067d033f8197e8d0e0693019f817163c3d23d7a23297c9c3cea154e8fff25edb2fdd98200a5f05f986bed1eec87b26654a35ed1afc86c0426e036d80cf40cfa067f01bf00dfc0e4f0687034980cfc47af44652f9381e7484cc8ce74bc64e50bf7ba361133ad19e43cee27194e2c8553a2aec34bc9ac636b50b2a1f9d0b5a2716a16b88f943f6a8dae1df2154e8baa4653a3ff99bc68c4a0625818981dbc05da07592282c164c4e1b45ad1287d0b5d382a154ecde44485821ac12de4de902db0ffbd88f6867a05f981a640d4c0d72270281ef19c1247ca1fb708f705a72b3fd15d4136a0ca884dc02a712f059be8864106430f6707c380ca6472321c910db00db6039301c60979432fe0ca48e46472521b600db80dfe070301be07e1289ce428a0a168553a296c14be07bc65d18f67a5d20efb82002249d1ffccdc144670233c08d0040603a522c989b8a4dc8075b2fd0488f68bf30d7db2eac978406be432923af919ee0c6b034d035383760b3fe12162cd44da44a3085ad11fdd0b5c47fa0ed10aa747ff335a10a080a0b02ae02ae81556055802ad03a6d9b5a8b5a26d803a5d91643d448a8105ae0755216423e543ff99b4a0e9766bf83aa90b68447b430f47fa8653a19511ffc8b731e22b11ed1b6c0bf30d7da30d80c380718072792eac1af686be46bf21949194c867a067b833e818d6062a06d5036b81b4c4d8543348337819769c750ba90ca7432a232fd77d4866002e413bea6b7a23dc9a3e8ffe45fd06bed0d7c8d7f636e2f08d19ee0cfb046d835380d480509776d0e9f5ee983a799a3e9afb636e2236de11d34880b204d2726b192e9074bc242c0b6c447b45f986bed1af68d7e4360219e819f40cfe068d834980cfc127a091812f601d3c87544200a12510ca8bd9c031881704194c8e464723a1c911c94ca0c436c036cc1b6c06dc06f9037e81bfc07260380838ac0e14071803700fd10811a05d44220a2758173c09ba0425814017ee004a144ff219c4142e047602a2482b85ad1348d0b5c47fa1d5545501d2f0ffe45931347668f416da23dd2e91e97c2a9d10d6096f267f13458896042c28c8b0aa745f986bed1af68d7e4360219e819f40cfe06870346c7fde8d26033f11ebd1194cbd8052d811507ca8466b459503d7d7ba61ee216b405ae23fd02ca83f2435ed1afc86c0433d033e819fc0d0706870346c1a4c067e23d7a2329378e3e548d170aa747ff23ffc1fde0ff203a103b5c1d5c8a0b059301f9999728ce702b08f83194028e4f45f986bed1b6c0d7b46bf21b010db44580433d033e819fc08570e590341c1a1c0d1b0693019f81deec7af4d2f132a5119485ae1f2a01fb199780f76452d86f1e345c137097380c873a8f0aa747ff932851b6c06da071b91601219c08570e5903bdd12de4ca945ad016b878781fb2154e8fff25edb304014be0f7643d92153a5ce42a9d1ffe0dd706ef037cc0dfc070a07278395c0e5c4c33453d82af8989a4c8a4435825bc98204bdb47bb2297c0f648a8790090fff077bb321816df305a124e84944553a329d1ffc8fff042b872c997ee8daf45f982fe817ec1afb436c035ed0d7c8d7e436021bd80cf40cf7067d033f81a1c0d8e06c5834981b4c067e0d2f06a808abc04644465211507ca80f3a454382a2c3a96bf7d03d9212850cd209ce44ab032ed185604dc0875218851eec90d404a3019840a590c121ffe0b5a262283bdd982c9cb246d7b23146dd42a9d1ffe086b04b7816b80fd8cc3b0d7d928058ca530d21ffe0d7b433d034388f5e88ca5f2a1225079d41251154e865447ff23ffc159c854e02a8815401eec8cbf4250a2e3c98184c1445ad0d97478684c1644b7818b8787a0668465323ce9182c0bf325029194862343ffc8ba63bde1ffe4c10077ba2dbe2e542a9d10d6096f052dcbdb87ff8215c97e80ef74e59236bd1b7486d806dd839180e3810ce25fb12fd5123c04aa422312fdd35f68d7b5e418d7ea1614a0185ad018b865341005154e8ffe47ff825bc14b64bdb45ad016b80fd8862e1e1e920b48d8c066844eb03ce910368c161ff191948109c084b0310a1840280503f47fde9b4794030aa7452fbd5c8200a12516c1a48b20493212495d34894b6c1f04196ce10baa479d81e785df412510ca88a8e0667bdc2836d075322c041b683a98fdd60a9d2eca08028ace5ee0a1c210e1486d806db036bc1bfc0e0622c032e70142c04181fb0bd5885b992eac7f7e06524e5901904785cef361c8c86d806d7872ca05741005779a848139410b738aa146a7426e015387ba610ce4d5f469e8563bd9d826e46a08553a3ff91ffe064a0675817f821a20baa4653a3ffc21c84b604623818901894065a065b83a2c1d1c0ede03b803c980f9807da07f503fdc175e05da0655832bc1fe4cb74077da25ec888a8aa747ff2282c164d28e2154e8ffe453302d7c276a36aa5f8d0366d1b3c86d0623da19e819f40cfe025f033cc0d100690075922c9a36b42a9d17548ca747ff23ffc967c8cba074383a281db4076e03c883ebc1fcc0ff605d702ecc0cac065807f7b2d140ef88a6605af91b087e5e8a0b1d5f097b236102a9d1ffc8eaf450582c9a515c12511ffe4a58252d92978962ecb354250129143b642a9d1ffc8fff2592a1d000fe08b2f03ab2282c164c1bee225812a6d0a6c0b5a05adcb1487ff929140e8438b84553a3ff914160b260df7112c09536853605ad02d6e586c3ffc1dee8ef6948b4b0d6522a1d041e3607d407a72283a583c3ffc1d0c0f1e07d583d3d141d2c120a6c4b0462c0ca45824a23ffc0ff00ff307c701fc01e9e87e643f632abc95b09cb246d7a36c90db486d806d9836d81bb606f103910396c1bae4ae3079d32b94892604a142a801744090070d2158c0abe95c345dd0d2f4a15824a22a2c3a9684a142e9120a90c8804800230399b824a23ffc5a7e44a44373237390db00db3037501bc00ddc4abc1f640697893980f3a631812b09157c0a8b0250a120230641251922034600250a17440aa0fe0a154e8fff055b014b80a60460124e603dd90f648f3a426e02a1c099929de154e8fff025a015980ac005622320b27300dd48dd7479d21b601b6c06f6036d038dc39643da92449a14c03d942a9d1ffe4a4864078295c156c052e02981299c0ff00ff3074301db01e3c0f8e07d581fc01dee8f7643d923d3d1e7487e6426e01538150e0a0e0266023a894f6102264174a77842b929b581e43cce868f04944273240890df08db6036e0375c1bbc06e81a301a73842b872c97a728db2422a036ce458529150e820ed6078d81f501fd60ef644bd82dba2c143ffc1f144a450f8d0fff03b51291476bc2a9d1ffc890b053302d7c8d844a4a450582c9812de086b1e770eeac4a871ad21ffe297e1d5d0ffe45930f3ba114458ed9484897b7a5f3d2f651f8f4ea51ec2ca839f43a6a2a7d15f4356a1ad68d910461230b042109134a21064b2366d1b3c9c5a433d033e8086515220800892744670233c80f41d2a17548ffe42ee02ee80fc085fe2123a2d6816be454f0ef90b5a05af9154077dc2d7def441c210e1486d806db036bc0e340def0ea64480a4e62f8a91af686c0433d033f81a1c067e089c44b88723239290db006dc038d01be076fa96ae1b1cbeca7fc744ae61a292048553a3ff91ffe46c2075726ffc164c44b007a7a1f9914dc495c455b127301e74850624e1a1588158c0abe054582a1c0f648a5f029603bdd1eec84dc24eba72c91b5e8db2436d2fefd0db00db306db012380e100e0707278955452b412518b00bbb81e83036d8094286f2037f01c281c9e046081814251089c11a251af68d7e433d033e81a1c0d267cb9497f937d0dd703850393c8c82fdfa154e8fff24c92215c93508db6036d038dc0e481cb2086703bdd8c8a85ae052d8297c16b407ec47bb21ec90c620c877c1b0aa747ff8375c0df806fe03850393c7c180ace632083bdd8c8a85ae052d8297c16b407ec47bb21ec98d8c04dc026646848553a3ffc8b00c95106db03bdd1c9e086b2322a16b814b60a5f1f0602d680fd88f7643d921370190eb33e154e865447ff815400a9c055107bb2296c0a580ef743d92133092dc458064b1a36d80c1c6a9a0ca89cb2421d036bd0db4c802036c036d80e000e4f1f8d8cbf824a2f4188b0084a146db011480df827be1ffe494b45ad1255d10d7254a1ffe40f21e670eeac8dac0b6f1def3d0622c0319041b6c070a0727bf7e8553a3ff91ffe48fc42b082b18159605661f0621c991c9c8e4f439421ca50db00db306db01b701b760ddb06fb037ec0db406fa06ed1242112de086b22c03244092520f3a44eb0ff8df66c1001124e84ec2489a36391b1e86c84365219e819ee0cfa067f01a440d080d1e0345011911194c68b4495025188d190c761ffc86224308490c8200a125108c008bf913b04016482a140908a2f5d61ffe0ef74e5945ca8200a3ff9188c8622460b0184013de8502420c46d9a475212d00ac0056205651224d10ae0fff247803bdd8c82bdd41baf065447ff23ffc918607ec6420bd53824a22a9d0ca88fff050712331157c055002a8923240fd8c8b21ea9a3bdd1b6c096f04358375c0e140e4f072b8128591440cbf45c783ce90c5c468943342305a3ae43ffc918407ec47ff9230c1deebcda8b9506d806ddbcd282d727948553a3ffc91640ef744b7821ac7aa68db6038501cb8159cc894053d83ce98bc845f00abd3c456363c6d886fd850283932393d0e508729436c036d80db80dbb037301bd80db40e3706ed489b824a21951159c855002a8c831840db20b4250c2a9d1ffe4895077ba296c14bf1d8a790b20a69064752e154e865447ff23ffc164c1bff22be321340ff4c60d240aa1fb116be0ef76320a1ba91bac8dd746ed21b601b660db606dd81b980dec0e2a0395037ec1cb606da071b8fe150e52485b065fa2e2c90c60f3a6128917902270468962f8035ed8eb8855e433d0277cd63c1005175691b145e7912554a3e899a1f65c65c8200a2ead0ba0482a48d681781901085e805e7826e8103684740248a16a05a343ffc90920ef75dee4641832a23ff91ffe086b2322a16b80fd8b63746db0393c1cae072e2419032fd1716062e1e1e819a11e748c168cb54832065fa2e2de1ec190241541285197e85c6787b1ca18c8305c60475b7fb9b718cbf82e8465b8200a1251154e8fff23208f7cc0924892643d9214b061163dda1ffc8c3b8ca5040045af0fff07e7e3b854902481382cb076687ff22c9a114423d8807c205e1ffe4346779c3eaa1ffc8b2622ee9094434bc1138235cc68985d5a37bc7f0a904177f3054e026e469e8200a125111ce047227cd0ffe62890f3b8892911ee8f94846603b047f6a2a80eb6a3f091f990e348e36471ba1b601b660db60386038a81c8c072a07170396c1bae0e4f8e7b10ce23f12393d1b6cf54e16551f6a1c5e8718436c036d80e34072603923ceca3630f3b11c8c8e474392239290db00db306db01b700de80716072d038e81c7c06f88f033d5346db0371c1bae06f2037f0383c0e140718071f8393c1cae072e23a6239191c8e8e4a436c036cc0db80daf037a01c580e340e2b071d01be23cd42a9d8e903ffa8f54077443be1bfe8553a2ea9194e886b04b791e790c0c0c0f079da1ea17fc6458337831b0d8ca90cfe033f044e22af412510ca8bcee23c7214e014ec0a7703b103dfc0f9807c25fa94704a3c1a10050928865442350235811ae478545cd44d29ef2219005abc43381654040145d5a19511ffc86181de3a17308d76065e03200175189bc8b8602a903399163c058c030b069e90b5485e042420241c0b3c0b3b040da1384133e09ce45ed2283c60fc14203a9825ab48671120076fa1eb21ffc8d7b54ef0d7e8368a1b491b4c867a067b833e81a6c069a06bf0272909c89b78236089b79e9d058ed779c3cee8e8f0a0b2383472d429c0f3b10e348e36436c036cc0e180e2a0717010050ca8c720065faf7910c5c05c21f0c2f8510ca08c0705a7816810b448584020e0571a386a2fcc219c8e36438e236cc1b760e2e06dd11c60165e47041de3a19001734065042ea313790b3c0552161c05aa83e611b601df68b2f0553a3ff91d648a0b0435825bc8cab12160ca48ca6432101900190e46fb2382a1f31f0e51bf1154e8ffe43e481d457ae28a0b050706c383d151b7832a410050ca885081eb891b1879d88cbf4ea601c6918bc0666062d8332c0db00ace5a19837980dec0aa644e7a13a179f604fe026921068465c1949194c864203203e1c865fa332cd5b41b0119fc3c207e03084e10371cb28ac745500fc10aa747ff2282c12df027e21c286ea46eba37690db00db606dd839181c6e0729789b0b6e8aa11ab006d7a36e90db00dbb7a4904617f1f040045d52212809ac0afe45e58bbe83971123def2435ed0d80867a067f019fa159c2a9d1ffc8ceb02ff442586c721b290cf40cfe067981a440d1444620bc0863080f9054e026e11a811b6c0dd708708f74e34f438dc8d2efdd60ca88df3037f01c281c9e09d622480ace8200a2ead1b7e0def0382027390830099e0220a1781190cfdb6084311fe0800c659124f3fe31fef2fa3808c8be7b11950401424a23ff98ce6868a4d70a33f8182c06ca04f7a1889105c045203080206d094288be0a05065442322232908a804460281227bd185e730e0f2c8f2e42a7013707e1086d8037b01c201c8c09ce45672267815140a2b0d628c9f9fc38bab86178ce69ff18c46849f2225d12b4041288ff448f778f0b2a1e9546420fc30aa7455702acc156e1aa062e8036990da88cfa067f019f01a4e12047cb93bab20791048e039c16607e7c125112e4097609430aa747ff8273d09d0c48004d30edf41eec87b242a4815792078053e0a8b1063a31582398092884a142a8462187ff81ba91bae86d806db01b987d9c0fbf6306912903f64100517568fff23062120011fc07ec423a0206d89468dba436c036ec0dec071c230683efd7f8636ab129184e885adc22887ff812490dcc86d803781127c1f7ec22845ad81fb108c0fdfe09288aa747ff814b80a600f7643d921538207284dc0239036d820640dd70273212851454ff4a124e8ca747ff2ff8c0c448c46466d0183018343e861f0122578232435591ab4867a067d835ec0da206c97fbd069146932349d0cf40cfa067f036381afc06d412a5bfde87ff829bc8b9458fa375c2a9e1ffe58f60802c58017a224171faad15f109f045bd22e02f8311c9e8db68b010aa76119b03ca180c100509288a0e79c10aa747ff23ffc17e60bff05fd02fd835f68d7b435f235f90d808a0e22c0219e819ee0cfa067f036d81a1c0d2f06a501a681a9c0d26033f0375c1c9e1a5e089c0f830119484645b068d97408a83e4e02492249977ac40ae1672023bc08d807b24329232991eec8c6b0315014b08b0c10ea445501529367c2a9d14fc10d4388b0aae36b5455045950fcb85073efa87ff83fcd16541fa61ffe0fef07f903b5c361c3d3e1ffe45694d6a115c51fcc45501fdf0fff22b6a6f758ac315aa1ffe456608e8315407f943ffc1e9e8f4e8aa10fe607f5047407a75155d6d20433a1fcc0fea0d868f4e86bda35f90cf40cfa06870349834bd12ce6e9e36901dfabc4d888c044e034bc3e5c1e573cee1f7d8d08889fc447e0868114fd14df151e19e7124a7a863d9c1ee6236d81c9e45081d9a02caa288c2cbc0a6c3dd122898f425157e0a0f2270a1005175686545ba78da408948ad3f0373237391b9e86d806d9836d80e2c0e5a036f01b848a283bc7432f02e68895085d4626f222f816340b8602400206d7ae488a71da1811d016763c05107505c1356d0ffe42ff3b768200af50c7b383dcc46db0393c8a0644de4e37a1b990dd286d806dd81c6a27fc2e780b9c44cf226d89268725bd0aa272b13ed8968401a0a6c1cb246d7a36c90db486d806d9836d80dcc0e2f0378838b81bae3bc742e60175189bc848008a42124116340b3e895b10d0029b1138119e40b2a89770b2a1ea244bb824a2375c0e3112a60ca886e646e721b601b660e270393038ac16740cbf45d3018b82d141251175688e6023a012850dd48dd746ed21b601b6c0dbb0386038a81c8c071403948f86116743c0242f4057187ff21f91896c1faa1194be5408c905fe05adc47b9de50e4f82322e56808acf922868a1138219b0ffe824a2246c11cc19c316ad1a3a0ba90654465fab5e91734d1265a7eecd20802849446d781ba9dcfc100509288daf037501c687f863f77437c21b700dd0d06223c2fd0a16beedda11ccd1821a4c1a5e842b3fd4392f0c2f79c7040045d5217c017cc04d614ea0a59415fc882b102f07aa48a1917f86c7035f80da8ff7a784813a277962a9e0ac8f6025b04c1fc1395434e467382b180ac80acb0803233c819dc06780393239391c9e8729436c036cc1b6c0dbb037301bd81bd406da071b837680b200baa4653b10d50c480c4a032d032d8196e0ede079301f68175e05da0655832bc1ff68c9646cda36791b3e867a067d033ec19e6069106c501a200d900d6722220fe3c75942a9d1ffc8a0b0d2f0e68c844687e2442b848101df6bfc304932fddc139e905c7eb12d052209a3c681f4e07f103fb25671154e8ffe45058b5000fbcc4241eb981de910d640f28841085720791108039641dea154e8ffe4533025bc7bdec3f52159a527c0c448c46433d0f64c1af6a02e154e8baa4653a3ff987e286060607032e80f220faf03fe230f91b1c86c8433d033e819e6069106cf10fc908c20a0b0d2f1091c0fc0c3f503be2ee586e9e33f874db0aa745330481205b4fe3c757c2a9d1ffcc3ed45059185a1e78580487d2bf8f1d4d43e75fc78e9aa1ee2215c7bae43dd5fc781d6987be1cb21d2f0aa7453342258ea60ea79eb98a13d50c88aa745330fcfc87a292301dd08a74154feb40a0b2c0b2f1d4f0aa761e2a3c2c1efc0f9b5eba01dd912de0a6620d64090a1b990e6535ac43bc21de903687bae1cb21de543941ffd0aa744b790ec81e543dd707e3b03c877564073452fc1308553a3ff914cc3f0a1f9f8fff083583fef5dc2afbbc816c4151048d219e88014c0b00311231191af60d8a03688944d7d243cb84e94bdb78d6b10e100b2c0ffe61adaf3387a72c0f2214a069788566c27e433d0359952ca8d7b0368833e80d900c466162bb768553a25bc7d2e437421be301cd37fe0a5f7fad0aa747e3a29987e143eef1f81302757b623d7a15f458ee10ae435521aea481110d60cf3467b219f10cfca9d448ae8a785868a067a067b833e819fc0d9b06c5836980d803cb87c4b435902cb01e207ae63bca2270a9db61a290b85dbb41f450fb8859807cfa44e153b6aa6d85c30b2f20fc2242c225c05900d6b06ad61a1c184052cb09fa1754c0d81ffd0aa74653a3ff98674865c065d03abd14164247695b0aa747ff3012c860458ee863242ba206a0100117548ffe5fee8119108ac08af1f2410c750cf40d8e0311296f50c2406d2436a22ef919ee0cfe1e908342c1a4f0c1608008cf3068501a46182c1001154e8ffe467502aec3540b6281fee81b450da486d4433d033dc19fc0d0e06858349c08c8845604579011440bc34bc1a94711685f6a5fa156c0a5a85630aa7455b82aec84f90b0a0800c2e0442b8216c08642d05040ba33cd0cf8867e433d033e819fc0d8e06d301b000a6c10e2087305c1853a89aa012de8a76d85c2422b76ed2a7c558d115e0871043981ffc9bff2161103c8799c3d39614a069788566c27e433d0359952ca8d7b0368833e80d900536062330b0c85889cb261628f50ddbb50ad45d5508ad7cf42caa03ac2a9d15761aa04368a36990cf40cfa033e42b3868721a290cf40cfe036540b094fd8a5f45df434380d6309fa08008baa47ff2fa407a72bcce213f21ac50d648d66435a2a5950cf40cf7067d033f80d320d7b034c01b201a740c46614b21758178e09c7421109b785d526f4d7ff4100117548ffe4348a1a491a4c8d27433d033dc19f40cfe0358836381abe0d7e036a0160182a41b55031122f7c108c2bbe0b02c2180b0104004493a24b80f82bc582131909a50cf40cf32101b09691a6e8d3a467d033f80d1006b404652209c2c0c341c1a1c0d360358823295e24225e373c425a4679a19e81a6c06b104e521601098d02160800c203440ba34dd1a748cfa067f01a200d68706e19e6867c433f2a7850cf40cfa067f036381b4c06c07d250baa4653a3ff90c0c0c0e076d03abd0c408d8e436421b2938a6867a067d033f80864069106b301a285428160623a004361f55069787a1cbe691f338f9d4d5042caa114c2838795cff61ea8c2a9d1ffc8ceb4f7f29d054f7bf8e87ff2366d0d9c8d9e433d033dc19f40d87034401b207c6b07e6080088ca60298464820023ff90d0c0688069301b100d8c06c804652119122303e4e060d818815a7c0c2b440bae56a022c1001139484e460fe21a2119f40d66789f040044652fab02324306c62342ea9194ec164452b9078d0c480cb6065b83b781d648efb4553a3ff914dc0a6a07fda3d9d19d60c9b5f6fafb286cdc1001154e8ffe60e2228281416055c055d02aac0ea0074a074ba3aac1d5e05340537029a81d3e875a474f305047f8224c75fb78fbbd7f8a883e041f824597f9e0a1f193705900553a2ea9194e8ffe60da21818181c0eda0757a1df10c40c16204b783639275d02da154ec1aa475f81d410eec896f20d6029ba048435597d9502a282de4197074ba3aac83360a6e03ad2fcfc7be4127a053503a797ede075442cc0ea78553a3ff919d60a6e0eb50aa747ff306400ef441914675bfc7a0293fc78553a25bc82f6418008710ffbd0cf40cf306bd81b44816c114b13ca105f17dde4151432512044435902047e7e0a6e7c4b0aa747ff233ac82ea92044d64c174a0b840fd8553a3ff919d61aa0453707f682002249d154e88ce0467824e80e948eb65dda025bc80f0b40e0b20415882ab0aa745d52329d1ffc8606060703abd0ef88a0b1f8e120494bf2f4bd10d658ee154e8ffe6025c13c9fa70baa82002249d8282091a4246211e811e40817446d024f90d22867a06cd8326919368c72452b0690467f01b401934c04a193704004493b04c9119c08cf024e024e81db40ede1dd9ad04a08f844ba07dc10017fde891a4246219e88100869103443017019f4081746b3010902c042a9d14be3e091ef0bd5c8553a2ea9194e8ffe430303038181e065c065d01e441f5e0bb30757a1df10c40896f06c721b297fc6067a067f033cc0d220699035081a28816c8ab705330296c14be3f9520742a850ad846a812706ffbe154ec0d9455b02adc7a5e8aa7452f8438821cd03aa1ffc8cf3433f219e819fc06b106c701b01a7b4a5f980e658ee81c0859803f521ee11ebebbde07a52f74c79b43d791ede8fc743d221e693800f74e0b2c1e2281aaa5fa0cfca9d45e90bf54a0653d2f8d2f21a451a4c8d27433d033e819fc0d8e06bf01b51391c2a9d12de10e20595016581f0c409548ac0473422ba696a0928865442a70955480929d4b428122a2c0ce00967094306c84365233e819fc0d1e0345409f87ff2facc311439191c9486d8036e01c680df0fdde1aac86ac46ad219e819f40cfb0679834780d12048c6040091a9ff7a19e81af606d10d5009e500f34bfe37fbd3fef433d01b44354027941f7509274653a29ccdf641251150e0ace42a80153809428a17023b0a2f85d522ef97b428be6371f2d400fbd0400446521191082463360802882f7f030ffe45933d848553a29987ff8245a141e3fd77fb104004493a3ff9164c3d394dff8f33877561b464465224a821a809461fa60b35108420817445bad9b067b432990ca48630062f1ac58493a538823b4920142c0a25681acc893e467d27398413bd4987ff219281de68598077922c9837fe9f061416a5fa18e48df60a9c0a564567246587034249d1ffc893e44470435108c48592116f04004493a2a9d1ffc8ceb1f850fff07dde091a424621050082408da200a219e80d220d3b06bd824f909d4095a02312343d0d1086894345233dc19f40cfb067f01a800d500d9706cf035680d940c9b464d2944d400a0a8651cb14268493a3ff91a1c3fef42312164812b408b75b36893e82cb11f88493a2a9d194e86910354824f9128e3ff4434421a2519f40cfb06cf03568e5e4346d0d20a510033d033f80da00c9b526a22b282002249d128c08da0c66846282002249d1a1c0d1b0465211911234848c44a3010480842095a228d0d8e4365219e819fc068a7c6b3e931ffd0ffe42c901160239a1192141c3d1e141c3d2a7fa63cda1ffc8b264f290c2f13ff11cd376708ff024926954527c366d0da0867a067f01a980d203fc259a3053605370efe9df28baa820021040dcd4d1205d5c286c48b419f122ccfdba1b5e86da46dd21b601b6c0dbb07230393c0e3810ce06532ee2c329410011b3686ce433d033dc0d3206a6034c0352c73380f67453501330150e3f9d0803075410a9c07bc4dca21485108e136a0e4c8e4f436c036d80dec06da071b87531ed8c2a9d15540531052d827d934a626da230afde279862a8c54bead028200a2ead133c04ce7d310c2e05f58502836d037bc1c6efdde0900259e083014660c62327e0ba2259e7c182b3a139604f413fd049444bb825cc250c2cadb78c273d7aee13a20db40def071b8bd11770496ae0a9c6a722460fbbe7ec0329e0802842604270a5682db0f2a82952293d0c9c0c9e055f027397b0c28ba0b6c1d26084c206e19e6867e433d033f81b3606c0064da9520a00c10050924b3f8021404e1867f01848db34142014dc0ace4ea73f0382c02f44de83c100117548ffe42c88f46c7e0c3d201e840580847702b7c5a3c947c27441dc516e63ada7e760baa433f24ef4db3c2ea919e6867e433d033f81b1c0d9b0360032691936a00502f113758553a3ff919d63b920d24a36391b1e86c8433d033dc19f40cf303660365c1a3c0d9e091803269347c326e7b4418821514d996154e8ffe46758daa9276a0d9b4368254350cf40cfe067981a440d20127a02462f53df78c13e0d18c1538294437c81bf4fb3e1ffc85911e8dbef4853736358d1887a486bda35f90cf40cfa068d83498a7f42ca87c3c1b681bde0e3712d5a43387aee273e1ffc85910573858085b30fdb9ea7848c8653afb607c7c0c9b4f098315c1976a52246d321b510cf40cfa067f0346c0cf80d277ab90baa45dd817781d160ede1b5523bed154e8d9b4368273a10cf40cfe04b5033cc0d20950213ac27fa0a6ce6620c4486100a0308bf1037067a0679920485d52329d1ffc86914349234991a4e867a067b833e819fc0d8606c70366c1b160d7e036a01889188cbe9212debeb186bd81b452decf2bc18368bbe433082f7864bc20980844205e0d228d264693a19e819f40cfe069b036380cf80d7e036a03ff935400622462322ea9379c9bd45b053bee1037065443c303c6c1e4ec5a6188c8ca75f438ffe88e68fa342324fa01f434249d21ae08ab1f2406dc422b0f92a7d006522194e8ffe468726b850cf40c1a3a2d0baa47ff21889188c861136e50da6436a233e819fc067c0693be4e8368a1b491b4c867a067b833e81a5e0d36034d019f01afc1b717b970d0e5e54bca79f2d26a810da28da6436a219e819f40cfe0687019f01a4e08ca5f2704649e538232908c8be540db88f16de3f435f90d808cfa067f034980cfc04004493a1120111e6f7a2e0c90d4127d04004493a35f90d808cfa067f034980cfc093e486a081786bda35f90d80867a067d033f81a360d26033f3d5c8465211910890088f37c50ffe47ff8f8a90f1c878943ca217f8c07c3ffc7c46254b0d7d81fe90fd485981f8f0ffe47ff83ea90fa08fb742ff016607cf42ead0ca88c5f03171ac1832a232990ca4862e35250494432a22e6817360cbf4250a18b929cc29b8328c195119de0676197f0400448d212317aae84210e6306918c6684898493a329d1ffc8cbb4368a1b510cf40cfe0687036381a4e08ca4623224f9089045d214d6ef820d229d35433d1d2b8553a299816be51e61ffc8fb742ff01659e75c2a9d1ffc8a6602ff3aeb832a21c601c9e7176124e86914349219e819ee0d0e068d8342c08c8bdb809190401443b821f840dc36d9e22c1330150ef7061c5e8718436c036d80dd40dcf7ae709ca420022ea91194b98a1ca78ef49104c05d6132f25e3094304dc02a702b390e10870a436c036d80e340def21cb095a116f092743672543519ee094703540a8685d5a133023c204e842732178109b80bcf77d10bab42660478409cc85e0426e018d1df444eb86c74100117548cf306bdbd4b8870a1ba91bae8dda436c036d81b760e46071b81ca5e8542ea91ffc86b146b32359d0cf40cfa067d835ec0d900d9f05df24e3831146ff0380cf50cea642a9d1ffc8a0b0435bbb3880321c991c9e8729436c036d81b7606e606ed3d738200af01c5d5c26e840dc72c816dcef7e0b982d5a09288654453b029dc567412510ca88b7a05bd81d041e3607d407f383fac0eac85d44717a1c610db00db606d787531b1bc12317aae246a1196919a6c6f04dc779104004493a236c08dc4e561c6e10ce7879365d1dee3d4882002249d11ec4de226ec205e177c8aeb102f0846102f0401424a272c87a1ef37639648daf436d236e90db00db606dd839181c9e071c7a150b2a1d9f0ffe5e91269790d228d26433d033e80d620d8e06bf34f685950ef38553a2aec354086d146d3219e819f40d0e033e044e0232439180e38f3b2799c11927a3c3ffa1ffcbd1c5b142305d4f0c48c1e89c1ac51acca965433d033e81af606d1036425bd8200216050b008ad635330b736c1b3c9e05d52f24c78b02efa0b6cf34272f6ede615cc418a15cc2efa175686ea46eba1b601b6c06f6071b843384b5689cf44cd9c358200a125179d48551056722a2c094288bb05cf0259d1196bbec04f511eb87ff8f33c3a144339e26ce5eddbac12510ca88cbf4ea5a15180aa03c1f09430b9a02a8819006734d97477b8360d1cbd8124938dc12863964bc4546d7a36e91b6c06d806dd8393c1c8c071c08673c4b85950e7b87ff234390d10868a4d70a19e819f40cfe06bd835980d94a79e17548ffe5e5d8a5940c4485804364217c4d45c2ea953f60bdf34730aa745d52329d1ffc8a661e5782ef917bc0611790f0baa4653a17580bc40c2b43350c97833d01b44d50434390d10868a433d033e819fc0d7b069b81b28dedc2ea91ffcbc970623256c10d908bcb34850baa45e302f1c381e16061754bc8f45ef817c08cf42ea91ffc862254b281b210b008cfa05f311b0865da198464bc100510e4f1fe0cf40cfa068703499b28c10f040dc2ea91ffc8bbe5e32831190c448c1a0493a2a9d17548ca747ff22ef90c2205f00272234d91a6e867a067d01b440d580cbb4539029cc2af410011b1c86c8433d033e819e60d3702722272909ac6d6e1ffc860c026311a58200235ed0d80867a067f034d80d62067e0272216015e246df60ca4bc49194d06525e218ca685d5a19510c800642770f06da0e59363785d5a195118be062e02f0231fc65fc18b88d8c2ead1c6e07240329232990c84433e1d4c8b361f3f0e46472521b600db8071a037c3c27832a2d8d0159c8a8e065fa1c9977b4393e219c3c1a52d5aee084e7c1b0136dc8cfe033f12308200a226c68ac88cb44cd1cbd87232bc7408028bab432a239191c9486d8036e01c180e340726037c032fd139e84e8454702b39154c89ba04ddbb7e84cf85e087ff26f3c3a9412510ca884a146ed236ec0e520cbf4317017082d043ff90c300def038f1a9887232392d0db00dbb06d781ba80dd2bb561b749a870bc12f1f044d08cb9de121540ea5c37fc0e040a17145d04e452db2100109c89a4377273bd6124d3bd5124d0f3642830f4a83752375d0db00db6037b03919de9ccdf024a412514b60ba221c6ed8120800ad824df2871184dbc2ca83e84d8347776124a12de12261b6c06da3965054e149f0654438c0393c197e85c2356d0494432a2375c0e300e4f0250a69d02ea4125111fe11af59ed054e1cc1b9868290a867d668ceebc553c2a9d1d6cbbae5dd5a2adddcdc2a9d09148ab6122f0ffe468da34791a3e867a067d033ec1af606c806b3b4f68553a2999dcec128511fc206e293e297d2b610aa7455d86a810da2942f4a870401443b010f840dc26a840bc329d0cb80cba074383b6834929ac624f50bab432a232180c8205e0462d8cbf8553a25bc2408123208028bab44df0137860761782175684ce04cf0d93c2f0416580b203b75059507ea8553a3ff919d610d01d94a125176ca04a143752375d0db00db6037301b6876680b2a766d065452d8236d80dc406f2070581c601c9e072e1a118e5f5157c3b365b480b4fc09000b9b1d9a2259d0ba886e64374217080db006dc065fa1bd00e2c06f81da2a2a1c72feecce151e88ea767f0bab43220339917dc16b2165e0b1e045f02c68114e0ce645ab219101676a13a0fc88b5b1f75109608030bab5324899e5163c08be0fb0219100bc084e108f184e68553a3ff9737e3a131d6b2282875d610e60493a1251194ebaee45bb02ddc1cfe076903f881f7975febb090250ae5f5150e07b05a32a366d1b3e867a067d833cc1af6069c72af040143752375d0db00db6037301b68124c849244753ab3824a23cdd1f94859a02e083aad756c04360250a1ba90db006e60493223a80f60898a08dc34659d762ea31d0fce9add104100117548ca747ff215a00ad207be03e901f581f3c857e54b2a1ac51acc8d67433d033e819f606d103640367ce57c100117548ca747ff2e8817570856802b481ef80fa407d602bf21ac51acc8d67433d033e819f606d103640367c19368c9a5d5e0a5953958311a154e8ffe450582cbc3a94439821c4ea9a4b608db6038c25e383d8211d011de3465440da41241b36848207b9a19e81fac8d72063985a6824a2195174fe88ea049321b991b9e86d806db01ba81bf40e1e038801c840e4c0e5a0250a2558742a85c102e102e98160e0cbf4e3402cbdd45cb4157cf41001124ea5f308f28be791f9c0e7b0467811a4100e04060495acc7824a22a9d1ffcba6b45038141014160aab1d32a16680b820e9b5d1f812854b60b43c46db01519a2143ddd38323f6a0800892757cf224dc100e092b71070aa747ff2281c0a080a0b055582cbc09288bab48f2a3a6d747e04a152d8298981b6c06f2070f81c480e300e4f039702e783a968b07133529925386e1c954240012c0185e06e6458fa33990db00bef070d857c8200a2ead0dd48dd7436c036d80dcc06f6036d038dc124c8492423a023bc10369049041d8120808500e9f47552139938328c7304cd8366d0bc0867a05ed81a640d4c9b3e16543eea092888ea049321b991b9e86d806db01ba80942b9ff1a2122a29a1e41251154e855a0298014b8739839fe07cf03b2c688e8f5e47b7a36d81bae070a0250a2a78159c8a8a1a21217047dd4100109288baa4653a3ff973b6856802b481f480fac07ae47b7215f9206410394358a359952ca8db6033d033e80c200dd7038501b440d9004a1462322a78159cb993054383d190f3290c332912d05024a2be79611a87b0481ca36d81bae070a0250a2a78159c8a8a1a21217047e5412511eb48f6b481ca36d81bae070a0250a2a78159c8a8a1a21217047c342ea9194e8bbb0312031280cb40cb6065b83a2c1dbc05da065781f89192c8d9b46cf2367d0cf40cfa067d833cc0d220d8a034401b201ace39a305978eb28553a3ff9141611180e2d218895a1c30ae7332100212ce914872fd25520a230bab46f7838dc3988b6ab4a4704dc02732413d1b6c0df3037f01c2813fe91e7159d040056c126f9413546e8a092888ff02a71404824a223fc09b81cd909430c8b68290a9e191f342e42e1343c824a22a9d194e8ffe449f81288729086740675033ac157405901cacad8a40ee20f9b07fd81ff00f28074807db81fd8197686d1433d01ae872be05961f8f0afa14e8a3ffc70da85a40b63113835ab0fff1b1487fa820022ea94a4c1bfa05df21391139484d64a490baa5b35ab60937ca04d604e52263c5df41251154e865447ff23ffc70e48a7b055f0129809520544054582a38129e3450049321b991b9c8dcf437421ba50db00db306db01b701b760daf06fd0389c0e340726072d01b781c56072006e381c600df0070e0725832fd0cd238da457d0e45d0a080a0b079d22cd874dc1640722039131c89390887ffb6d087ff816583e3419511ffe0ff24e530175116740cde16e538dd82cb0100517568fff07f783b5c0f1c0faa079d21ec971c438f356e5231fc0bc08c06065322f5c0bd80582441d2cf78553a2ea91ffc8fff03fd214c071ca3465552b236790bac0cfa1a1f21b20d4643ffc71bc85a40b610ca747ff21ae9352235da167405a142d122b6c63542a9d1ffc8fff1c5b272981fde0ff203a103b5c0f1c07c607d503f7c1e748fbf42820164008028bab47ff8174071740f4f461787d810a028644045f817811036899f02b8083a87ff847401d5c8b2b0fcd0aa747ff23ffc1674388407f783fc80e840ed703c701f181f540fdf03f623ce90f648fbf42820164017568fff1c48a2d6c0ff485a2462f8178118fe065245f5846b50be809ff07a7ae1d41d5c858e11970fff1c470d8103fd42a9d17548ffe42980964554ac915d02eb0af611834d0fa0b9c175208008927446783b680ee284004493a2a9d08d20406024c03b2d0ebc8530598f0fff1c04047402d94d99d6d24384f1c302165811cc0b86049321b991b9c86d806d98389c0ddc0e1a071581c80167497261ffe07fa43f622d6c1f7e88e6049321b991b9c86d806d98389c1c560b3a03f322b680b8c168608028fff02d20da406e9e37cf42410241870000ace42a40e0b01fe4078e03e303ea81fbe36624238824991b9e8db61c1b81641c0f42a9d1ffc8fff05038141014160f4f479d23ab9113e099a68ad38234238824991b9e8db6038c016580ca8b7b26ff506545b530dc81197e8b8a6e49065447ff811c4124c86e646e721ba10db00db3036e01c180e4206ee037c0e0181e9e8aa643348337c6ff48afa02d821ae96bfa35da0ca88551065fadf696eb40b8e0955070a5b52236d808e20dcf124d0450095506545bed219780aa236a64238824991b9c8dcf46d9836d80ddc343d0553a3ff91ffe0fef07f901d081dae078e03e303ea81fbe0fbf47a7a281c37fe0eae4226012a90b8c1f9a6e4084710493237390dd08db3036e01bb81c560e56037c3786832a212490dcc8dce46e7a1ba10db00db306db01b701b5e0dbe038301c580e4206ee0715839581b8e070a038c01be00e1c0ace42a40dec16f628654432f343d866f8d94865fc10051756865447ff83fbc1fe40742076b81e380f8c0faa07ef8ddf41f7e88e61bcaa337c197e8b8e02552db940bc0864605f782a996eb4373610370aa7432a23ff91ffe378642a8819c86d4c8f4f42d62281c37fe0eae422602c68465c100517568654465fadc81171c04aa5b7281068d2042be86ebe37791b5337208553a19511ffc8fff0207011c40af005ac4339032fd0b608b8e035d235d90b20162f0255219e819f40eae422301a440d100a0b0df106978463c195119be0cbf5ba5211c5baac1005083411e1027321498647c2ead171c36e502b70178115e6dc860e4cada0436c012080dcc124a08028bab5b98812490dcc8dce436c036cc1b5e0dbe0383038ac103688e605c70db940bc0864602fc0d94055342ead0a9c08bf0647a17e042b4100509040906040da36bd1b6486d806d981bd81c1c072205532daac647c1005090405a96cc10bea0b050401432a2da4c092486e646e72373d0dd086d806d9836d80db80daf06df01c180e2c072603770379c1c340e2b072b038980e3006f8040da32fd0cc036fe1b2903ffc1fe40faa1b7e07fa87ff8d9487f7c3ffc6df2b6520f1d0fff1b7b2d9483e34db886ca408e605c70dbc025543ffc3f343ff90c3036eb42290226c59bcdb944b988c6705a3a19a10b0c15c6240c0632168f0c67145f0fff057d015e80b5888e605c7017200b6086ba46bb235dd0cf40cfa067f01b440d9006d01b67ab5007efc2a9d194e8fff065dadb1c6d70852e02e60f768553a3ff91ffe054e02e603d3d140e0ffe47ff83d3d0c280c3f5a552d1880c183cea17568fff0553217301eec8c6f045f8325d10ac862a027002d1d15b617821376415a17548ca743120312864bc195119beda8608028708482a870a8200a19516d26049243732373d0db00db606d781c580e14081b4567219c8ac44d98c200cd9986ce4da1e0e348e37438e21b601b6c0dbb03730375c1b74bb566cf036575b412d9ec6cc8d9861756b67d1b252316c6c8c19426c3c2e55393f0e4b46dd81ba4e4fcd084159c88e6049321b9959f0d84a0928894e6c1d0401440dab641b17c1a4919ee342e08009be5040ba26384e54d8a5afbc11c5b074317828cc18b9b2bc12085a7e206e23282eae103685d448b00daf86d7a36e90db00dbb037b03919b1541951197e88e603932b39449342e28d5b4697846542bdce4f410051b6e06f8040da26fc4e7c17810e3486d803731c9f9b0f0453c0cd09abd0395239591cae86d806d9836d80dd4072106e70cfe06c40249a1bde0e376c4b0ace438421c290db00db6038d362686d7a36e90db00dbb037b01c71b0242399b074329d6c483ffa1bde07246c09067c54ea233e8184ea93a0924ae240c93040147232392d0db00dbb06d781c840dd2081b424921208090219260dd2b5fe46dd8e4b842788cb849321b990dd086e9436c01b701b76071a037c0392c175690ce166c01949139e85f80bc135f80ca9067a067d035ec0da206c822550cdf226d04004200a2a9d17548bab47ff23ffc11cc09264373237391b9e86e8436c036cc1b6c06dc06d7837c81bfc071a039301b840ddc0df70380839581b8e070a037c02b390a90357442ad02abc6b4e852e02980d6a01fde0ff203a103b5c0f1c07c607d503f7c1eec87b242a70275c1e9e9d17079d2164036ca35aa426202678099c05e0440da2f6c137c083b05df2273d2e0c860c0301031191f7e8d8f5546233dc103c06a013cf04e64292051682c835a683ca34cb8553a14b80a600b86025524398225c0baa4653a43406b1c85dc032e03b681eee8f6657cf01538165407e05abe8275c166c1d17114d10e2020022ea96b10856802b4b4b9825522ca85a0a2f9e1abe8d179165e08a642cb0c2350a9c746a08028bab4206010686aee1a371ebd1a80450ba149027343ffc21a20fff1a65ad4901fde0ff203a103b5c0f8c0faa07ef8d4c80b20092745d5219516934353b065fa1980687c9d3502eb024f954ac8b8e0200210051ffc8fff02552757d088c067a0679834ec0fcc844e0229011401d5c8f3a440da69780c18083b062326b84102e8d8f4463a132419ee08ae0350013a827943ffc0cd20a9f02a88a9591eec8f4f4639026bcdfa42a9d1ffc8fff05038141014160f4f479d23ab90b20089b1a4d0d15909981eca154e8ffe42c80d475140e05040505b4a4820022ea96a28856802b481ef80fa407d607d934b988970d3d4699c8e7f03b481fc4170c04aa57a1a3f291ffc859802cd02c2c0fbc8eab4334218a819368d9b46cf2367d0cf40cfa067d833cc1af606c806b3844e053ce311a124e8ca747ff229c80a740e6f075f83e3c699e04aa57a1a11181f0c859802cd02c2c08a407c143a8219a11e5e862a064da366d0d9c8d9e46cfa19e819ee0cfa067d833cc1af606a003640359c227029e713cd05c41f0d0b2a07670be78b1d43ffc0ee20f9b07fd81fe91f6e05901a6101659847c2a9d0ca88ffe45038141014160f57479fad2b03ad41f410b3005c407cf212a95e86857e4585819804a72a9654315287882cb07e082a88226cd52c2ea9194e8d7b036881b5827302efa693e04aa48d081d5108a43a6e0ca88b8a02e2032fd0aa23d2a154e865447ff23ffc1fde0ff2076b81f181f540fdf1a412281c0a080a0b07a7a3ce91d5c8551044d8232d197e84aa44fd833384f742ea90ca88ffe47ff8d1951b368d9e433d033e81af606c806232188968d685d603060a9590fcc8f3a433481148197e8b8f0955065447ff8d0f92238066008cc8f4f864da32690c58d0a61ffe07e642290171825542a9d0ab4053007ad01d780f602f9e02cb0f5e86e381bf00e1408cb44f5a27ec56741251094c0a8b0493227590dcc86d81be50b860ba9060433cd0aa74297014c0611a90391ebd0654438c0393c232a1752527ab40a170cbd0e0928b43346db0373c092484b1025902b39382c17520928870a038c02b3912cc175268588db64b61065443850393ce9c43ffc18d6053616db0d03d68441fe20b82978e16543f3e08028494438421c290db00db606d781ba81b9e09264249211d05d12206e092486e6436c037f81c0c5b1e1ffe325f42b082b18652c33f642dd03c681fbe900a467901c991c9e872943fb21b601b6c0dbb184481b981bb40f7345b70249966da124a0928865447ff8b8ec67828b7b02df01d001e3607f058e6033c81fdcb08903dd2cf850c700fd744830124959cc2d5e154e8baa4653a3ff9177cad0246bda2ad80a60067a03d8a34381b1c10394623218891b6c0c16033501bf019768c1a03ce23f2d0998059a02cc027bd0eac8fbe4223044e04654100517568fff19d921308130e0f1e4679040191e548e4e5844836cc1e0e8e070a51049445d52329d1ffcb2eb19ada33c819dc10064393239391c9e8729436c036cc1b6c0dbb0373037d81c0e0722036d037fc1bb409264249211b05c48336d19b803f791ef6874816d2818f0197687ea45df235ed1afc867a067d035281aac0d8e069303119182c06610332030681e7eb37a07b5271b008e41286154e852c0513a144909880a3704f7a1579113c1a5e0eb5308919b6218e07b94cbf424a42a9d17548ca747ff22ef95a048d7b4298019e81b1c0c464311219a819768c1a1952240e5950c2a9d17548ca747ff23ffc662c07fa584483dd966700bbe5681235ed0a60067a03d92363820728c464311236d8182c066a06f981bf019768c1a079d21f99099809ef427b2114813ae903223a3040145d5a329d0ca88fff05ed818e00c6c07ec465da24180cc004924373237390db00db306d7837f81c0c0716038d01c980e020529452b21781197e8a164337016b10854063404751ab3824a219511ffe064a0677819d8197e87264727a1ca50db00db606dd81b980dec06da071b83768124c8492571201fb165f8863c07bb2b894824c2ea9194e8ffe47ff82ef95c8e8d7b56d2819e819768d8e0623230681e74840152d5a43392dac3ffc65d00b6e6405064a18448cb890c700b6e07ffb1fc824a22a9d17548ca7432a23ff91ffe0bbe5681235ed0d7c8ab60298019e819ee0d0e06c703668188c8622460b019a819768c7e4330030680b4832b003f323ce90f648f764e38a13301b6c0dd7037901bf01c9e09ef465fa1118113c0452033703ab9094288c7447f811504b3c33b8200c8b7207272393d1b660db6070381c880db40dff195103cb938e21eb265340401450b01e593a8e9c33026f0703840dcca61090269c614ac84de393b0bab432a23ffc177e0c4e0314832f80fe80ff3467901ff961120f7a45b70ca090c7007ee44830124934aa14a609288aa745d52329d1ffc8bbe5681235ed0a60067a03da2363820728c464311236d8182c066a06eb81bf019768c1a079f21fa50998321644f7a1c010e028452036c036cc09428daf06e71c6c85d5a19511ffe321145df831380c520cbe03a301fd01fe6ae3b190a0c9410b301fa60802849447e32ab490c9425b247232391d1c948e4b436c036cc0db80dbb06d781ba80e0206f80374824990924846c171201fb9646a863c18458f7a8200a2a9d17548ca747ff22ef95c8e8d7b56d2819e819768d2f069b035280d620d8e0623218890cc20664060d0bc581e7cb21603da214b0144e84c4026521399081c96ce09980a87145d0b7205b98be787e343ffc6394b1cc19038c8151cce0f1e45b902dcc544c1e221ffe0b6e1fbf0fff18f38c80416de1fea1ffe308907bb2c7ed0c700b670fd90aa745d52329d0ca88ffe47ff82ef95a048d7b4298019e80f648d8e0623218890cd40cbb433003068639c3cea17548ca7432a23ff916e40b6a05b98c23d5f3c308907b7a3eed18dc063818d8832ed177c8f5e4330035ed0cf40d8e0623230680f348a8718491c7187ff82db83f8412510ca88fff18d6a16e816f40b7b078d81fc10ba8871846db0373c0e48049258d781ee9120c103907eba1ec563620fee5723a2f6d67f42a9d0a60b40661122f081fdd040145d5a329d62b084c204c383c68103431770783ac2245b4a0cbb43300c668092486e8436e01be0d6d412511754865447ff2c60c177cad8146bda16900cf40d8e03112184035b486f6436c037280e4c0e5a0485232fd096204b219cd0494431e03c5909001ada437b21be10db006dc037501ba0393e1286194e8654428d0c569120c0f1658b08b91d0c740cbb43300c59c0a508a9f065fa9508393438190e0886d806db01b986026249a154ead01429803c1935b4903242a21aaf82492695429542ea917568ca747ff23ffc5f3430b003a103f7c0ff4ae3b184483dd96238049243732373d0dd086d806db01b701b5e06ea070301c680e4c070a037c0c479625a8bdb05ef018d80bc08622465da36391b1e867a067b835181a96050a5f6d04944553a2ead1ffe2d025879814c0094287b2454f014a514ac8ace428a026f8e6043ffc62183efe09288aa747ff823fc120c07ec431c0b4050a6007b2481ca36d81bae070a07278c3cc250c100108028494424921b991b9c8dcf436c036cc1b6c0daf0375037f81c0c071a039301b780e1430cd0250ac3cd5e7a30e1440ba11c4e1c42a9d17548ca7432a23ff91ffe0bbe5681235ed0a60067a03d9236380a8806224567219a8153eb72e0800840145d522ead1ffe0bdb05ef017c45e7a05e054b2815f95cc6081742b503ab910761a86040da267c41d42ea9194e865447ff23ffc153c052945672285915140a87065fa3ce90cd20cbb460d031191b1c8d8f4364219e819ee0cfa06bd81ab81acc0bbe42f88bcf49f0c2ea9194e8ffe584382ef91af6867a06c7031190c44866a02cb0c23d6112308d487102a9d194e865447ff2be781976ad024330030680a60079a47af22a1c20728db603850393cd3b41fd85f3c3f1e1ede8f73586d08ff0240ae218553a14b96b9c100509288baa45d5a329d0ca88ffe45ed82f780be2062246c72363d0d90867a067b833e819e60d4606a58359860522f9d17cf0c0a918ec063c0639032ed1f8e8fde43300c13509000482181d0b680124c8cbf4373237391b9e8b9a036c036cc1b6c0daf037501c680dbc0718040da12850bc085d444cf82b78095020ea08028bab432a212490dcc86e8436c01b701b5e0716038d01c980df005e0465fa18105f7004e844cf881b8200a12510ca8848002410c0385b40081b465fa36bd0db48b9a036c036d81c5e0dd75f91050a604b0927424f0be780b2c1cf2194eaf9d17cf0bfcc1f8e8f7b58060249909248906047f83f790c740cbb43300c04d1b6c300e2093065446eb81c281c9e2fc7197f040157f084948200a2ead0dcc86e8436c01b701b5e071a037c017810c0804e844e7a267c80941001154ead824df282978119489c742322209837c48448132f0bab4653a18e00c6c0cbb43300beb15f84afe917e004928200a12515fae2fde07b92120411fe081b441b811c4235e73120802ae2442410375d10368db6041b9cc4824a219511b5e86da436c036d80e100e2f06eb8393c197eafc707b922e6809001b900ba90494447f82a7c094284a6159d0bab449321b990dd086d8036e036bc0e3406f817db05e085cd015e82d6410050c0804e844e7a1310133e099e0e3d0206d09bc1eb20ca88f6f47dda2418092486e6436c01c580e4c0cbf45cd02a7c0b58858c3ec10afa586d0b2f0b1cab980755c249d17548ca747ff23ffc0c942e3617aea2dd816ee0e7f07efa32b8196407de57bf22f6c17bc05f117b38b9540c44adbc42492363911de067a06b90b4b85d523ff9177cad8146bda35f90cf40cfa069f81ac41b0c0d8e034f0b3b8217e8c4643d82b46909d484e945978276c216e3aae17b6063c167f2b9385caa0fd646db0249909248dd75c490ca7571d8ba050a342da5065da19805e1c2f0d175d2bcd95e36af4f174804928200a1251085008fe0250a2538094c2f4346db037bc1c6e10ce139f0654438501c601c9e0ace48cb85d4820022ea917bc05f114b2815f9082216021ffe0eae579722f6c0c782e4e172a8bb503f642ea91ffc8fff05df235ed0cf407e646c70311918340f3a444f0bc6d5e3e08ba11970dc652d021b600e34433a0802ad900329218045c9c424e154e8a5a0dfd09f750800843402c0a20ac4e54bc1d0dd48dd7436c036d81c8c2eb959fd04004493a2a9d17548ca747ff23ffc5da68887022201d09100c073c576d02ef91af6867a0687034bc1a940d8e08c1a231d188c8436055902ad8182c0c1a0330813281cd4aeba42360289c0e6c9c7145438133008e40db612d5013d93a260df313af0bdb031e0b9385caa0e7e44932b89024942ea91ffe2ebc07dfa6ffc5d948bde02f88a595731c2ea91ffc8bbe56c0a35ed0d7c867a067b81ac41b1c0d8b1731a18890ae430ae5d262eb817480926830086528200abac8092486e6436c036bc849cbab917b62e8757272e24824a22ea91ffc8bbe56c0a35ed0b48067a06c7018890c202e9a4258812c83ec086d80717839180ba88b3f0ca10401424a212851214847106e5a955840dcba40124cae8a092506e64374a1b601b76071a07259136824a223f811cc128617548bde02f8818f052ca2e601f77040145d523ff95c8e8bdb05ef017c459fc862254b2836d81b8e0dd717270b954124c8492572fab9a81036848107b7a39b973041251081c04710250a23fc1ede8e6e38a70fff03a103efd2270160208029c964200a1251109e08fe0240812851d3e894b11970bab437321ba50db00dbb038d0392d67dc2ead1b5e8dba436c036ec1c8c071c59f70baa4653a3ff9177c8d7b435f219e819ee0d8e06cd018890cd431ee1754867e54ea233f817bc6d9a1ffe2da356d6836d81bae070a038c0393c0e5c2dca0493212490b2c0742171003ab90b321f9a11feb6460802849442412d9396c8881b8200210050928add216ea0b8385c22081b4207011c4102e84a154ea212c40964b7421ffe048102cb0f7682002100509288baa4653a19511ffe2da5065da1980197eadf405df22f780c7829d4040ba1038103688fe0241012850fd8894e0253046602ea4100108028927424a22a9d0ca88fff06bda35f90d80867a067d033f81aac0d26033f06978102e840e040da23f8094284a2023902538094c093e4567215280ce4103c02ea07b287ff816587efc10051076725a194e86544308019a819cc115f197706e956e2a36ec0c000e4b0ca50bab437321ba50db00dbb038d0392c0bc08c060ca50baa47ff2b6050c7c8bde0e8a06cc85d523ff90da28da6433d033e81b1c0d7e0e2d862285d5a36bd1b7486d806dd839180e381b7c0ca50c77063b2d8183920b3f90c00194a0802849443932393d0e5286d806db036ec0dcc06da06ed024990924881b4240011c4250c10051c8c8e4a4725a1b600db80dbb06d781c680df006e9040da96ad106e249a37ca139217548ca747ff22ef95aee8d7b43351d14824a21ba83386459617548bbe463d2596435f41001124e8baa4653a3ff91ffe0c6f0639031cc177cad0247eb235ed0d7c8d7e4360216e816ec05bc073f83c681fbe8cae05b5019e819ee0cfa067f034fc0d620d8606c7036581b360d5f035b0362c0d3c067e0623218891936ad3c040bab5000fbc959c442d842480b008ae7185705981f952d2b0929045604558c2b8200210050928840202070b42009d40c2b43d3231695a3407de45770162508a82d21040da36bd0db486d806db01b981bae0926424922398090012861374048202bd0124910ac86e6436c0dbe820022a9d5a280581440f0104168841001154e882704158306d0a7c13c20800843202c0216050b100827118d0b2f0755a4248b1cc3ffc8b541658765c29b83b8cb324653c18e018dca95a59d02a9e17568e370392017810ca48bcf0ca106d80e350af210370bab46f7838dc0e482cd8086701781190c194a0c6208ea0328224991c968dbb0dd30a4745550522838b21b603734153809b8104f46db037cc0dfc070a04ff22b3913ac8a8b081911e985d5a96ad219c05ec194d0aa74435825bc24542a9d14b628fe099806310273219410df086dc1c952a5646552c028553a2ea9194e8ffe56310a9590cd20caa0e928b0090bc2149f163a032691936866a0637031bc0c5424d402f1018b01794062243b423af92b60875e46c7a1b2516cc0cf7067d81aa01a5c0d5a164501d29593ca40c4559250a8553a19511ffc8fff030c03ad90970103942af236d80b340a7b0543238fc1c9e0e570276032fd183c05c20cd10654443583ad9120c08ea081ca12491b6c06e646e72375c1bbc070a038c0393c0db00db3065fa389c1c340e2b039028a18653a3ff91b368d9e46cfa9cac0cf40cfa067d835781ae406c806b3818890afc866c033501698577c2ea9194e8ffe42eb0a4f50cc02b8105d5219511ffc8c464364233e81b3c0c9a464da31ac0be20c72031c0315c34728ebe43b421d7916cc2c37443583ad9120c10394249236d80dcc8e4f039701b60197e871605cd02a7c0b58858c19cd0b2f0e9504944553a2ea90ca88ffe55e3229d814ee053c053d01ce00f0c07c003e481f281f3407ce4567233ac0e108709438521b601b660db6070301c681bee0def16000b0590bacafce194eaa5646550b009581e29e115e7aa8c85d523ff9182c297d42f1018301f0e8c9b43cc29cac13dcaab9044f075185d52a4c87ff42a9d17568a660297014c0579c0eee43db23d6d0bc09a7144df01204527c2ead194e8ffe45ed81781579c13bd149ea74ad0cf4069115ec230580cc20c1a07c3a326d0f308d9f44f7233ec113c0d6703a8a6978227027f24e710baa47ff231190d908cfa06cf032690be21a39489c295d8553a29980a5c0530077721ed91eb69a3434e304004493a2a9d17548ffe55692221c0888088a04458399c0e740e8703a201d18100c080b024b01d2119d62b6a42eb0ae60188c8d8e46c7a1b210cf40cf7067d01a800d5c0d6606cf0ae6d15540aaf0297014c02a2209e607372ad3839b42ea9193485f127c30ffe556a2ae4853de29fb13e188c68553a10d8570a8ab6055502abc0a5c05300463a39b90e6c8d0e55ba0d0f85d52329d1ffca93d43308326d0d9c8d9e46cfa33dc19f40cfb035701b201ace062245ef93e1833d033dc2a2206980350039ad132c054e027809f3c73542a9d17548ffe55a48ad30177c8d7b435f219e819ee0d2f069f836380d3406a203112ab1d15540aaf0297014c80a600e6e44db01cd9132c04fa0278039ad502e39aa52fa1ae108c1aad48553a2ea91ffcab2a0d70831191b1c86c8433d033e81abc0d6b06bd81a081acc0d9e05df2accd156c0a6602990231c437c329d293e2a56464d215f90cd40c6e066b02c58577c2a9d17548ffe556a210d810d62b1b05df235ed0cf40d0e06c70231d0c448ab6558f0aa745d52329d1ffc8bc605e38305c0bc42ae415768231d0aac0ab2055b0a9591936932006cda1b391b3c8d9f433d033dc19f40cfb034601a641abc06b806b90345c1a9606ac03640359c09b4062242bf219a80cd80aef42ce023780b4c8a270dfc2514868721a210cf40cfa06af01b441acc0d9e1436857e8553a329d1ffca72b0e488325919368ab602970231d50fa8d0e4613833580cf40d6b162d0e5e42cd0e7b8553a3ff9544c8faf03ee233ac54da2a8b1554aa9bd5572a9ba3a5694e208008baa4679a33d90cf8867e4e22219e819ee0cfa067f010801b36aab617549138442d810c819ec867c433f2711138b40cf7067d033f81abe0da603600a1b45df42ea9194e8ffe55462a7bc52fa0bbe46bda1af91afc867a067b833e81a1c0d5b0358836381b2c0d9b06c5834980b02862254bb22cbc19540ea64615a44042b64aa187ff42ea91ffc85d6153f0a9fc35c20c464ad82363953a0867a0348aa1494f7aa059537aa9c117548ca747ff233cd0cf8a9d4433d033e817bc061106cd83699437c44e15374a76c165e3a9a1ffca72b1532a184815cc296503112a9882c04a93554be1c4454b32a0946c7219e9503415c854b829d454b30ffe46138a95422700ea642cd07d19455a8b58653a33cd0cf8a9e1433d033e853cc0da619770ffe551a2309c548c857215212a8e14f0c2ea93472858054bea88a820022b9c0ae40588040baa8e035c215b04413823194e842a9d5110a9ef029728b5820022ea91ffca96514ea018890b02858046c722b9c0cf4081746bd82b585df42ea9194e8ffe54e8a1818181c062046c721b210d94867a067d033f819e6069106b301a29509ca828757ca83c20041001541805815505a697838a688271195113805978eaf82cd0fce8200215f90822a18e1ad42c1a17548ca747ff2a7ec52ca062242c02363d0d9085f152d70baa4653a3ff917be0bde03088160119768d674330833ec1b3e325a1ffc86d146d3219e819f406b106c7035f85016188a154e8ca74655074ad0a5ca2221ffc8cf3433e219e819f40d8e53ab0ffe489c210c80cf89c53067d06ec462343ff919e6a96f0cf9283c230b04004493a2a9d17548ca747ff23ffc19d60c464d1ca56c11b1c8d8f4364219e819ee0cfa0679834280d1806910695834ec0d4206b806b9035e81af606cc068b834a80d4006bc06cb836ac1acc0d9e02ce0a640177c8bcb02f202b58293e8c96440ba2ad815540aaf0533014c00a5c042404250211815ce0aea046f8a16018fc8b7f128b0335809d4a16a08008aa745d522bac0be20817464d29460104e082a041582ad815540aaf0533014b813ce04e951370b2a0ea90baa47ff2305c178c05e202c0aa1e14b2c2a9d194e8cbb529c219a80a600c5a192d067a067d036381b4ca57a19ee0cfa06cb83678192ca51850dd0ffe4358a35990cf40cfa036881b203540188a08008aa745d523ff919d6293b42eb0a53117be0bde064d21b391b3e8cf7067d81ab81acea4fe08008baa47ff218891b1e86c8467b833e80d5c0d6606cf032690be2057e4208856c87ff24e092ae42ea9194e8ffe54558a2d519541d250e9a8a4bc177ca5380e8a0d7b820022ea9194e8ffe4a4f8a3d90bc4060c05e38326d1b3686ce46cf2367d4e56067a067b833e819f60cf3034601a641a8c0d5e035c035c81a9606a8035601b201ace12300dfd016700c4490c302bf219b00cd40420040ba2bbd09b4081f02d32a3fc4a288a2737e909274553aa3e937e8847c3a7309274285023e9144ca2fe08008aa745d52329d1ffc8c4649ba836391b1e86c84364a6fe80cf40cf7067d033ec1a140699069d81a841abc0d6a06b5835ec0d4006a806b3036781ab4254802bf232691936842003350335818dc0c6f05e50205d15de89b6040f0a2f9160c0b165461a746d2c6c160042a004e98493a13a81166a39704950a868553a1579351204e908c58a2dc160c2c5a124e84ac11670baa4653a32ed3a56867a06bd88ac8177c8c9b48e190c785d523ff90da28da6433d033e81b1c0d9b06bf04c10623412510b840a8a056722a784b9c1286124e8baa4653a3ffc0bac0ae602ba017c4284808fb064b222d818b486620655025280b92a166177c91c50d630baa4653aa1f4177c86be46bf233dc19f40d9a06d3031f9437c2ea91ffc8c1702f10597464b4329d0d628d67433d033ec0da20d9f065da19a864b449a464b4198462d42ea9194e8ffe42eb0305c0bc40aef465da31b864b42cbc3ad410011ffc862246c7219e819e60d6b040ba10782c544f5812be24fa124e8ca747ff832a819948c7e42e0241a112542e5e165e3a5e08028bab449321b991b9c8dcf436c036cc1b6c0daf038d01b781c14070a040da1781159c91e310750aa745d52329d1ffc84610dff89c88501027c1455b0a08d4fda8432089c2714c0cf8867e46232188919f40cfe0306030681b4c06c04fbf0aa7540b2299814b60a5f079503fe80ffc11f8479fa3ded1ed4854e4f9f0aa7477f21dd10efc0efa077303b9d4e5c853002a709f3c77542ea90b029b1f0b0109274553a3ff919d60ab7055d86a811dfc86d146d321b514ac6886b033d033e819fc274006870346c0cf80d270b9a11928200216054f9a88270d640d7b85d52329d1ffca7d70e29831190c44860c060d09f750d62867a06bd81b44177c861119770baa42c0a16010ad88bdf08e30d5b8447823291a1c8688433d033e81af60d664f9b0a8702661cf9820022ea91ffc858142c0241ac104e0bbe446522f7c0d14963c0c452794077f29ce1086427b9433d01a4434bc9ed21ffc86b106c7074ac20d6957217548ca747ff235ec4f46058146b32359d19f40cfb03640367c0c448c9a464da19a817bc8aca08008baa47ff2527c104e0bbe446521a210d148cfa067f035980d94058045ef862282002249d154e8baa4653a3ff912de086b13a00714c188c862253b289dc90cf40cf30354835ec0da21b33440ba24a84eea8bc60a1b02ef90b00861106b3232ed153671fa080091da4210920182002249d1a1c0d1b035889d4d08c888ca448d2160112bc084604a3114685d529d780b02858045e302f7c28949d220d628d6646b3a19e819f40cfb067986ccd0d100d1f0de388ca8493a2a9d1a0e0d0e068d835581194891a42af2277c128c225e08008baa4679835ec102e8bbe423d02f18900c53880b0286b146b3219e819f41b33434410d485d52329d1ffc9c5a0e298326d188c862243308178929c42a9d14cc052e1dd70ffe46cda36790cf40cfa06bd81b440d9025bd0c4504944553a2ead1ffc8b6e12f109c05177e07fe47ab233ac4e2004a142a80992511fe048013810f7a8200a1ba91bae86d806db01b980db404924493211d02092081b47bd212084c941fba0802849445d5a19514c8c88ea023a09b094c4c04a14375237591bae8dda436c036cc1b6c0dbb037301bd81c5e0dfb038881b680e520492534e215440a9c1ada040da12080850084f021489b600ba885c2065fa18200c122c7e17568654459502c6c0a00860a065fa19804d9c1faa09b4291a154e8ca747ff233ac0fc89c2e0e0c81eb10a60251852a8294eca894100509288bab5349012850dd48dd646eba1bb11bb486d806d9836d80db80dbb037301c201bf606da037d01ca409248ace534e29a9d098409863aeb040145d5a195110369c8142140213c0c1009fe44eb21518e5f41005154e8ffe48fc21e0419d61049040da1e81090499ea154e8ffe533a047e10f020ceb12d8236d80de4267d024921b990db00dfe070301c84142c267945cf82e6c386699ee11fe048003d0299287a5c1005092489674373222f88964994c4b608db6037f0387c0e240718072781cb84bd20401424a22ead0ca88b9e02ea217040b8426494583832fd11fe08fe025801200185e081b458fa33991b648bef0324236cc39142a9d1ffc8f2a46758992511fe04800783a3c59385c706609248dcf46db1cb78200a1251175689264373237391b9e86d806d9836d81b5e06ea0378037e81c3c0710071381c580e3407210393039681c56070a038c012854c4c26224261026180f02846013fd049444b3071a10aa01ea608028aa7432a23ff9159ca5e3466781704174c25e9065fa2c1c4be611f846758981909001148458d022f80b58881b46358322c081c07a04e2d014b864d4100517568b3a07a5a70b8383207a0447f869e9163c08be06732206d18d60c8a064b217810c540570168d0bab4230072dd185e1165058fa140911fe0ce645f9064885d5a19510c10060a03d4a1180280c2e782ea42e1811cc09264373237391b9e86d806d9836d81c4e06ee070d038ac0e40071812e722ead0ca88c4e031405a292e4a6ad859d42ead0bc084d223c3040145d5a16890b428bd712e0012a9106c0b0a0ae3065443330151063542ea9194e8ffe461381848197690c7177d09ab177d09cf44cd010a040dc2ead4b5a1952080286da06e79c6f86270313c32844338274412511bec8df7436c036cc0dd40dce0384812853822124a08028bab46e32371d0db00db606d781c681bde09cf42742266c133405e044df881b8653a3ff94b14860c060d094e03a2a32ee08008aa745d523ff919d60c4646c72363d0d90867a067b833e819e60d3b06bd81a600d400d6606cf0956d19368c9a45e5095c10ad005690afd040045d522ef90be206380d1ca3f580ed00e7e0dfd0104027048c57132d06d146d3219e819f406b1033e048c02c0494e031141001124e89e74278a221c275436cc6d9419510a9c06413a910512420a04ca85d52952c19368c9a431611c285d5295147ff42dac7ddc2ea91ffc9e1342fe017e85df4903075b41b600dec6b6a0800950d4246273a108dc6a6e18dc0c6f1ee50a8e3aed0baa4653a94b4197686d146d3219e819f40d9b06bf0716c64d42ea9194e8ffe4308819a8177ca51519351bfa04c789ca84c7081784cd85e08653a35ec0da2805a17568ffe430c017811814871a436c0e3b8553a14c064d46aa4653c46c86bdc23e9124e8aa744ab939685d521a41250a8cfe05ef01b4064d42ea9194e8ffe4335093b949fea4e9034c826d910dc0b361d970baa5278219e81a760d7b03688746d177c84e942f104c4d35128d8f467b81a10224c2ea949d03ffa17548ffe475da153849ca867a06c703658319c30fe17548ffe469d835ec09d40bbe42f1030fd1b1e8cf70350013c41d749d1345438226c170c75ce17548ca747ff2346d1a3c8690433d033e819fc0d7b036401b404010326a08008aa745d52329d4230a449473983b180fac080f02ec02ed8493e8ab202ae025bc24f486914349234991a4e867a067b833e819fc0d9b034d0351c0da80c9b464d2928d18de0cbb462b829a83d747ffd136e850a0e8f99db924e814d07b742a9d194e8ffe522c0920419368d9b4367236790cf40cf7067d01a640da20d87035601b2009c404da4535015240f5c855e481e014f819768614060d8c3f827102a9d194e8ffe453501eb918ae245f42a4891a019348d9b4367236790cf40cf7067d01b441b0e06ac0364032ed0abc861410fd8c3f8553a329d18de0a3e065da1b450cf40d1b06ab21e58653a1369438e069a464d233dc18de4a96154e8ca747ff2281c141404da50e381a6914d40c9b464d233dc0f5c8c6f036914018553a2ea91ffca391064da366d0d9c8d9e4368219e819ee0cfa067f033cc1a140691034c834ec1a8c0d6a06b5835e81af606d1036b034a81a9606bc036081ab01ade06c80348090811d0e0eda05d98692524f40a07050521c791ff890204818050a120d0805d20b42a9d1ffc8a070505214f8200290344324a14f4e42a13e008dc196b441f881791a1235782002249d119c08cf122d0aa7455909009443c0ebe4533875e8285049e90a228ce617548ffe51ca88f350be00be604d78136032e48aa747ff2282c0ab805580b7701001124e8ca747ff23ffc102ea3d9440f848c0122c88f2047b824f91166200951ed832ed172c0cc7061f26910593c329d19548f56124e950d4246223689f3c1001124e8fff040f8245911e4093e45bfa0098553a2ea91ffc8bbe51e2a281c1414055c438f04004553a329d1ffc84e211d4049e8438e84f804d705d710a92196b4208810c00abc881f02f322459182e128e051f023c819769320430a0430d08b48b0f19b704004493a2a9d194e844404450202c41e684da427c04c800a921a31465da40f114fe0488144f0ffe430604f282002249d119c0468420704004493a878c4546a36944670233c08d00eda11bb81d7914ce0ebe44d588df4122e886e043503b2d166c1d2a1a368690433d033f8456486d03ac90aa74653a315c425605104559024591a368690433d033f81af606d103682016820028c5446c49a49515721b21107e690a0800a337119c88d0846ae927a469326f3919f4083f04331aaa820028d49107e08470da509ca820028d250cf40d3608202219837f608174dd209b78200233cc0d32081744dba219809f0669608008baa42f904ef409ac0c9a440ba367d10cc6e7e1cdc8a670e6d040045d523ff918ae062c108604101107e08661195a17c0270465ca080089274553a2ea9194e8bbe435f235f90d808cf7067d033f80d340da6033f026dd197688174a8b015300888088a261f09aa04d588ab8461c8c570316084ad10e42a9d45ea855604b7812d812d42301433d034d82080886608a328be072f435180d4c22b24284831bc1934852146cfa243cdcfc34d82080886e2c5904004493a2a9d17548ca75165a221c11140806024b08b7819348a3e0637828ec4564867a068d83558122c855e4a9603318e2442a9d17548ca746cda1b391b3c867a067b833e81af622b2435001aa00d580bbe465502a580abc85e227c104005161032691b368d9f433d033ec19e6069c454b04004553a329d147c0c6f051d88ac90cf40d1b06ab012310abc886606630205d359232ee17548ca746bd81b44f5fc10011d0e1a4946c721b210cf40cfa0679834dc102e88662081225e1079886494204229d45350f6685d528a5124f48691433d0366c193485f206379ec7820022ea944f685f2051f031bc450e84f80944026b8334a975c440f8916820022ea9194ea19f462b01788197693694369220fc19ee069a09b50aa745d52329d1ffc8c9a46cda1b391b3c867a067b833e80da20d97035601b2044ca8a9602a4832ed438e866102f80c3f8553a329d0abc8cc6065da85fd2626316a154e8baa4653a315c0c5821f91095888704476224442f904e3519348d9b436723679429e867a067b833e80da20d870356032ed0a9821fa0abd040045d522ef90d7c8cf7034d026cd136c883f311104004553a2ea90aac0ab2110f0889d0cf40d9b064d217c8177c86be46bf233dc19f4069a0693026d9101649ea08008927434881a6424f4844404450202c2a2226ca0800a202124f04004493a2a9d17548ca75010032ed152c0c6f064d2366d0d9c8d9e433d033dc19f4069106bd81a801b0e06ac05df24e3543f6055e51002233808d0144208008927493d2221c111474da154e853e18370aa7474383b683492853406c721b210d928f77433d033e819f60691068f036781ab4127a064d228ec147c055e450f0916820022a9d17548ca747ff2281c1414055c055581560424621bf4303030381d0e0bb3029a029a81eee8f6650e383269147c1f37423706e9d107e1f350919040046cda1b410cf40cfe034c81a40428e136a0800892745d52329d43288c57062b0198841e6219250cf832691b3686ce4368219e819ee0cfe067981a441a8c06a606bd834a80d20050905df2148509b008f2040ba802449f41001175485f2051f02ef91af686be433d033dc1a36069a4303216f10c8014d014d41eb208008baa4653a85fc197686d14369219e819ee0d1b06cd81a68193485f2051f01369107e123217548c6f064d2366d0d9c867a067b81a641a8c06a606cb814240a42847a026d2175862d4329d4256215f065da858118de0c9a4368233f80d202162428e0143848b4144108dc855e42aa2eaa175486d25010033dc429e069a064d217c84d9c2ea9428a214f064d2784d0be406be4dd189b382002366d0da0867a067f01a640d2009b2441f8211c24641001124e8baa47ff831bc19348d9b4f42219e80be004d805f3033cc0d4c0d6b06bd01b58102e8521466da111011160499047b817290b20162a194e8d4a46a5a19e819ee0d7b036881b3900b41001124e88ce0467811a0122c8a6a034721d7919ee0d4b0a2104004493a8405102c0468076d0841042048534075f278304040432e194e8d36434e219e819f60d7b03688367d00b472510814721414d41d7a080089274ffea1024110e0444044583a1c100c080b024b01264402ea0f2053507368553a2ea9194ea012100a88080413e8caa0e4a2315c14fe0c9b46cda1b391b3c8d9f4368219e819ee0cfa067d833f80d4c0d5e06b5835e81af60d1706a581ab80d780dab034401ab00d900d0606b381a40144ea0b645558831d18e47d8e17548ffe47ff8291911ee090e05cb082dc177c951d430d030e828a48b1602b6016042bb47d847ff43ff93ec20aa745d522ef918e420a202af228d80918951d45d523ff90ad820a3430c82f7c118e057e087119721ffd0aa742ab0121852342a9d17548ca747ff23ffc19768c6f0f0622a5819348d9b4367236791b3e86d0433d033dc19f40cfb067f01a981abc0d6b06bd035ec0dac0d4b03570361c0d1006ac0364034181ace06900523223dc40dc8ab202ae01218144e862c05df2184428a48cdb431122c382e542a9d1754a030101ea175840ae055e42860246940b68e7b50308166872f43ff91ffe08c7430c816480b94336e1ffc9644462322bec56bc2a9d1ffc85580513a24384096861a061b8309c2c888aef02c00ad787ff23ffc19b685ca5021830f92c88859115af0baa47ff230e8178c058a42c08aee8553a2ea91ffc8fff05df2184428a48cdb42e522c38187c862242820c1b8553a2ea91ffc8fff03160143814340bbe448d215790c220a0b0a292336d08708ae60b950baa4368a36990cf40cfa06cd835f819369d9a193505341cdd1e1319770aa747ff228284e34329d1a6c869c433d033ec0da20d9f064da7d2864d47b78200419a80c6c1303187f0baa4653a3ff90cc20c560e2d8c3f87b72299c3d742ea9194e84e2029a029a83e5e9f490ff281eb10f5c050946a32351d0d48867a067d033ec1b360da606bf8326d19348c7206379ebf8493a2a9d3eae127a0fe9a28680a180a7e064da24f91b3686d0433d033f81a8c06900285223c848b41001124e8aa745d52329d1ffc9f9e465507e9918de1f5d454b032690cf406ce46cf2367d19e606a6067b833e819f60a46469501af00d580d0606b3823c808f4055e449f273a1141608db0fd5215a00ad2080a021c216402bf410011ffe0817440f113587b7014291a8c86a4433d033ec1b360d7f3c270ca74fca014291a8c8d47433d033e81b360da60a008c9b82002249d154e8baa4653a3ff93eba867a0353035ec0da20cbb462b8326d0d9c8d9e46cfa1b4119ee0cfa067d833f81a2e0d4b035e036ac0d580d0606b381a40144e88db0237024f90a9408f2081e2291909188a0b063907d910ad005690407810e10afc8c3a2a3b0baa47ff22ef9182e54760ca88726072d1cb9868d8366c19368c9a4287028e848b4329d0d228d264693a19e819f40cfe06cd8351c0da80c9b464d2142918ae729e154e8baa4653a3ff90c0c0c0e07bba3d993e7a855c093d26b1861fc7cd114740ffe4f9ba14383e64326e1ffc89164f988d1e87ff232691b3c8cfa03641f168553a2ea9194e8ffe4f2f2282c0ab80aab02ac07c550c0c0c0e07bba3d991ffc9f1d433d03638f8b43ff93aa888db02882352d19ee0d8f02c80c3e820022ea91ffc9ea10f5f01eb10f5c1bf4474f231c83df00c9b46cda1b410cf40cfe0679835ec0d981cab4dc721a40177c9448060b85911102e84110415091a85d527b1c3de2867a06bd872ad18ac2efa0800892745d52329d1a3606940f6d82ef90d7c8d7e4dc5a33dc19f40d4e06d306f481976893e4331023681294881e123504004493a329d18ac0cbb43692369919ee0cfa06a7036680cf81bd2051fa24f928900817446d024692460760a17548ca746932349d19f40cfe06bf01b5024122efa080089274653a7250197686d14369236990da8867a067b833e819fc0d1b06a5035380cf80d2702882236c08dc093e4de903db81d3e8817423c012312460789e080089274653a32a83c180f6e03d6279ed19ac06360f420784d1af686be46bf21b010cf40cf7067d033f81a360d4a034b034980cfc0510446d811b83c2e24fa17548d9b4367219e819ee0d7b06a582ef90c5814460800892745d523ff919348d9b436721b410cf40cf7067f033cc0d220d7b03610352c0d2005114288218b011b6046e05df224f9102e8611023c02f9d08401232124e8aa74653a78203bf88caa0f0603db80f589e0e433d033cc0d220d2b06bd81b5824f41e134367236790da08cf7067d033f81a9606ac0348078983c7a051042af2236c153424fa124e8aa745d523ff90aa80a7e049f278bc390a89164316012b8177c861119b7040042370205d08f0048c4902048c01d3e8b361edf04004493a2a9d17548ca7466b833580c6c055e45df229f80c58093e4e42a11b8102e84780246210784afc2ea919368c9a4316018d85df4329d3ac63ffa154e8a96063784178e55c2a9d34928f7747b3236391b1e867a067b875511a960a7e046d8510820022a9d17548ca74ee8219e819e606910353035ec0da2127a065da72500f5887ae0eaa215083bbe0bbe4639032690a4486d0423d033f8102e8690046d1d8682002249d1ffc8c56060b8326d2c88981e43672129019ee150d4357048c008222b5e1a360d4a06ab036381b2c0d9b064da32693aaa09274553a329d197686d246d32369d0da88cf7067d033ec19fc0d0b0351035380cf80d4706bf034f81a4e127a0ebf024f93b5407ac4ec0a29f811b610110abd09274553a76700abc8a3f4ea20251c0a80047a03d70246909d212040ab79d988553a1524ecc418b018e42efa124e8aa745d523ff93afc093e4ec0a76280abc851e048b2236c18b485e2301d09274ea20251c0f5c091a4902048c01d3c8b361ebd0aa74e71a29f83d642ea91ffc9bd207b701eb10c580bbe45ef197285c5066884ff22c784ffc1005159c9d4b4384a38591b6c0db3036e01b680ddc06e40ea6012a9119688eb397b0c6f19350d8e06cd832690cd465ca194e8ffe46c70366c19368c9a4315019a80cd08c16187f05903a570927434881a9837a424fa159c9cf943842410c230e10060ca8870a0727872e0567437fc0e080a160a5109274553a155014fc1cab449f219e811e40d1b06cd863fc48b429f849f432fd0aa42b3a09e0306e194e8ffe4348a349d0cf40cfe06c70366c0da8136b0c450ca74e5b0ffe8653a3ff90cc80cc629370ca747ff2335c19b40c9a48e18622893d212200d229c7b0a211d19194f09d73a2f06a103689c768e5f8bab83688cbb8368a5438311412511756865445438133039f2855002a881538094286ea46eba37690db00db606dd81bd80e000dff071b81ca423c20a17065fa178118cc28ba17568ace4c0201c210e1486d806db037f80e340def02732478409d084dc02f02285c179e28ba124e8d9b4a86a19e811b66e56154e8ca7465da1b450da4867a067b835580d540a9b0abd0bab4375237591bae86d806d9836d80dec0dfb0703837fc1c6e04e6450b0266c09e8052842f0217d84ffc19e81a1c119239842eae0c1c32fe1bde0e37346f1a3509d104cc38290c2f197f045c1037055e464d2335c54dc339865fc151865fc1180d3d436381b360c4643308c9b8200a21ec0874206e188c8c9b464d219a8934c329d0d4c06d10290231bc65dc12510ca884a9054706a4c2ea436d86ebc11c440dc2398493422fc42b410050db40dcf040da239c48fc2b39151432fe10368474124d0c570e3d2720c64dc329d1ffc857202bf21ac51acc867a067d01b440d900cbb46138622864da28990d9c8cf71a97040142140213c281433e80cc806ac0abd067a1a950aa742980315c14fe144638e832ee16fc332a154e8ffe430a114c85438133081141249124c88fe2127040142492249911fc40ce09288654425881548092486e646e7a1b601b6c0726038c032fd0b84175217bc2efa08008d9b46cf2367d0cf40cfa067d9c228200236390d9086ca433d033e819fc0cf30348835980d14707a19769167177d042208c904ca144f0baa47ff233cd0cfc867a067f01ac41b1c06c002bf23119178c2efa1076206e11fc045e12cf09bb0bc1046012cf0bab447f814a5149e85f8191d0d9b46cf2367d0cf40cfa067d833cc1af606d103640359c22706d5619e6069103440359c102e91380d2f01601108c1192154e852e06398c9a838ca36ec70bc478409d09c1009ed04b1159d0bce0bc1119c13951006424a21c990e5286d806dd81b981bb60dda0250a227c08e204aa45d389268507879a88e90ffe87ff22c98d88436cc6f746a5c2004100108686e6e154e8ffe4675831cc19348d9b433d035180d4c05090a410ffe42ff11d08493a2a9d194e8ffe453903e6d19d6157a0800885a0218881782002249d19e606910d7a08178d7d91d08d7b840085d523ff936e209ca4d70a188909c88bc702f80bbe8553a23c80a9428fe164c3e7a0d228d26433d033e81a6c0d7e0db889ca82002249d21a80946040ba11e8244c2a9d37668d0e4687a1a290cf40cf7067f06e050d4006ca044786d691566279a1194844836030da635410baa42f704da868721a250cf40cfb0368835683540157a08008817426d233d919ee1a6a102e89ca441308ca88db89ca84c58223c3596272a10be205e08008817421c233cd0cf41a060d2224fa17548ca746250189829042538250c512c272435180d4c0509147f0400435f235fd0d808cf7067d833f81a9c06a4033f1b808dbd0400840ba142408f428fe1094205e0c000c060bc10cf30d290817820022ea909a8112f05df2690c40bc18305df42ea91ffc8bf73569092746bda35f90cf40cfa068d83498da6c33f80d802efa194e8ffe46bda35f90cf40cfa06c7036982186194822f3098b102f0baa4653a3ff90c0c0c0e0c430baa47ff26bec3540058142c023119178c6bf2127c927a0479848c834e26a682464346d238a6bee080089274553a25bc3666867a0687034581a3606b108e0a23290b02858044230209c228c895a0238048a8493a2ea91ffc8cf30348835ec0da2093e4d5006c750d10868a4d70a33e819fc0d660365016050b00862245e302f7c5df41001124e91c14465222a812b408174413810480b0291fa09150aa74d860ffe839903ad823a09ad435f70d0e434421a290cf40cfa067f062701a3c06ca024622adc310c1191119490d704558223c8a3415d05df42ea91ffc8bfa05fb0bbe8232223291156479a115424fa0800892745d522ef91af68d7e4360219e819f40cfe06870346c1a4c067e08c184461119c08cf09150ffe468721a290cf40cfe036881b28d58c1005175684c1026104e6859507d18457846486bda35f90d80867a067d033f81a1c0d26033f1118869ba46cc465445106d3419e81a1c232a2a1c1a4617568654432083218197e85e04727a36d871bc19511b5e86da436c036d80e540e4f2f0b05cc0ba90b2a0f150bfb177d081b426885198d500c4686db0e4f8773211c8124c9aa448968dce833e0817835081b44204c32ee1c9e32fe34e812aa08028bab42608261c28b42a9d194e8ffe433a111d826e09fe823c0817867d8d1f85738817860509cf8433010b82eb893bd102f0b9a197f0cde197f067a067d01b440d900cbb460d0c46867d0367864d464987ff426782f0436ec38e4100509288daf03750206d0898128608028db203808206d083404190a2d049446eb81bc8234e1286159c8a9f197f0b8a197f091f447f84a18200a2ead1ffc8618036d0373c1bde0702038f0206d099c08e702742478409cc891f46052292c179e1462124e8aa744b7025ac49f43ff91f0c0fba43aa22c9888c41b990db0381a3494100208008baa4653a1a841af60bbe488e0303c284a13f217548ca747ff21818181c30fe160c2c5e0990272a13948cfa1a6f11e10bc105960f830400424622469289068ca170c12861ffc91aa188d04e848f0818102f041378133c139a284c205e080089274553a2ea9194e8ffe4cd6225bc0aac0ab2025b066dc33b6840904438111011140e8704030202c25101a114d0ba17580bc40c172ce10ca74a88a19e81b360c9b4330951885d523ff925fa19f50a88a19e81a2c0d2f069b034fc1b1c0d9b09c982798187e8c9a464da2ef92a2c8c57035f211c0132e0cf7048ba27280d3406a227d30baa47ff21758261e8c2a0cf2a19e80da21302064da60790d9c8cf7035e03ffc2e0418082f042ea91ffc8fff06b7036381b360c46464da17902c522c9e1754927a4348a34991a4e867a067d033f80d620d6e06c70366c1afc06d4064da6729175c4c4e17548ca74ce1218180cc20cbb42c810c385cd84a1820022ea91ffc8fff061fa31191854111c42b4015a415fe2c9e08008baa47ff225fc09800e66040704f7d24f48c2a08b48692820022ea9334a8404040702ec8176e618e17548ca747ff265c4330819900cb5a3038181e0bae05d9830fd31988d8e4364219e819f40d1e02462246911b462720800892747ff2111011140e8704030202c2dda18634613047109e5c1001124e8baa4653a3ff90c0c196b422202228100c080b0b768618d184c13cb46cf233e80d9005900c45040045d5215a01014080f05db170c82002249d1ffc9288024622469327488da046d82518128e16ed0c6623098277a081744238109008421452431b0651d32a2867a0350865344fbc329d1b360c9b433097478653a3ff91a7606d10274a306865dc3ff927268c3f433d0363d0d9086a1067b833e813ee869808ef02658c95c1001154e8ca74c73264283246177a0a10032ed31288c560bb921048082818a107ff234ec1af604e9488e0279d187e90640d4104004493a2a9d17548ffe42aa0503027ec138d09ba85050127c96b00274a256811e408f3040ba27681054166d0a8b02ef9187e950e1af70ca74b04063f90cc804ee0947234ed0cf40d4f06cd82a19143c326e124e8aa745d52329d1ffc977a0c6f219e80d220d3b0350835ec0dac093e4274a2ef922380a9704ad012b8183409fa465da17c866dc3ff9318298d70bbd063790cf4189c460b98cb8553a329d1aac0d9b02af2326d0a9849a617548ca743320632d0cf40d9606cd8326d143c05e218b50421102f18882eb9092745d52329d0d2206d10c4e224f9197685d604ad132082002249d175498a949fb024f908f0095a0479023cc25fa18af433d033cc3138881742eb020a8b424329d1b361393064d2326d198c5976154e8ca74bbd0508019769894462b062710cf40d5609c981579152e5802124e8aa7434881a841af6093e488e02a5c9bcc2a9d19368d9b4367236790cf40cf7067d01a441b5606ac09e8855e820022ea9194e8ffe44070203c30e88606060701960187e8d8e4364219e819f406cc068f03678091894481935040045d522ef925100d7b435f212310cf40cf70423823d808f4042106cd81a881b341026288f040045d523ffc302a85680c2805d7112fe04c0039a01d701e14078c03c723c7c0f2007920bf3a5fc0c25c1001124e8baa4653a1020bb741001124e8aa745d52329d1ffe175c44bf025fc0980075c03c601e391e3e07920bf3a24a82ff8854802a6060c5289c0c9b4330832ed27065d1e194e8ffe42c8031191b1c86c8433d033e80da20d1e06cf032ed12348c9b462b811b00c5407824535180d8653a326d1b3686ce433d033dc0da20dab06650cbb87ff85c310f1c878942c805c0c0b303c3e0b20311a1b1e8cf70350013c41dfe8a870507813300a3287004380a1b601b6606ea039301c2421c24f8a154e855e46ab21ab10cf40cfa068501a841b3c156f464da1640ba1c249d154e8ca747ff21550128e0542048d25eec68dc249d154e97d8064da366d0da0867a067f01a440d420690049f21231152e095a09f509274553a329d1ffc862a0be2824691a368d1e433d033e80d2206a1036881ab0127c8a9704fb24fac2af42a9d194e8ffe423605dc82f088a7b02aa028782f6e867a035081b44243627da124e8ca746870346c1a9e0d8e024622a192f4a0cbb436921b5119ee0cfe03510349c09f4895a127d0927424a219511ffc8669030a030fd13ec8c1604ef81a890f128cf70a0001a4821c2093e44ab025680942846202e201d31089c04aa46eda377d0db00dbb039301cb0200c0668197f0aa74653a3ff92ef40cbb42a6018500abc89f6497b0d568493a2a9d0da286d4433d033f81aac0d272e930ca746630315c2ea211c20888088a074381258177c92880990035ed1afc891a433d033e81a2c0d9b06d30326d19768c5708e1040045d52329d1ffc88174679a48b50cf4060606070363861fc249d154e8d16468ba19e819ee069106ab824f9152e157a1a360d96048d2236c62d4329d1ffc97324b9d83119218606610b37171a8493a1b210d948cfa067f034780d14091a44a308ca8493a5ca521868d8e4365219e819fc0691034510fe8493a2a9d194e971a433d01a440da2093e465da2a5c21ae8cc60344a157919f6356a154e8ca747ff234381aac0d8e023222329188c862244f9819840abc89df22e90fff02c805bcc2e0617064b820faa82002457440bc16587cf42ea9194e85814ad821ac51acc8d674303019e819f40cfb036881b201b3e10c309348c9b820023ffc081207424a4c82cbc72f42ea90bac0bae05d781760176415070b56849a00918891a4b6305b7c2c525902080089274405823d808f416b044a385b3419368d9b4367236790cf40cf7067d01b441b5606ac24bf0baa462b017882c9414200b2e8c9a850b052985d52329d1ffc85e405e30326d1b3686ce46cf219e819ee0cfa03688345c0d780dab035601b2024be0c3f430a0547465dc1001101604782c0104004493a2ea91ffe0e7f07efa24bc2d1085e405e58326d1b3686ce4368219e819ee0cfe0679834ec0d420d46068b8352c0d200817424622469108e047a02108142808e08aa74288a15500a7c04e9205316584ace222ac23b458e6080089274553a2ea9194e8ffe493401231123488da020a05801152e095a0479023cc2cda85e2060b8582019369320270b138319770ffe4b28231582c940c9a4b2ea1850187e8d8e4364219e819f406990350834dc13944c56194e8cbb463f21b4919ee366a080088174679a19e81a2c0d1b06cd854a848d410011936964443682105019fc56361b368d9e433d033e80da206c826270c9b42f321b3919ee1b061ffe163b07dfa16503f3433f836542ca80b2c3eea1ffe0fdf42cb07de8493a2a9d194e849a054b822c8262a32ee1ffe0b2f05970fbf87ff81cf1166c1d0a124e958c0a7e8588d1276049e2aa315f84aff0583408008aa7440ba33cd19ec867a067b834580d620d9b06af82bfd19348c9b4577a18b018e60470425b142e87ff823682c088fdf48220eab85d523ff90bc4060c28110fff0b0021f19165e1d42124e92a4127d0927424d024d82548122d093412f282002249d154e959b040ba57b90934093604b5049a048d4249d154e8ca747ff257491b368d9f4368219e819f60cfe068501a440d3206a106af0359c0d200581448d2245d164c0ab2025b0564921d4853a0871134b85d52329d1ffc8fff064da31580bc40bca0ad822c982b6e8d1b468f219e819f406d10364030fd0c2815bd08718cbb8493a329d14e40a73029d024b8ac3c2a9d1234891742ab02ac8096c159e2b5b0ffe42c0a46a46234249d194e95a8429d04a909794329d2b46867a09a5a32ccac3c33fc1a0e0d3f020b250f044b43ffc1fbe8b2f1d570cf3467b219e819ee0d1b03588366c1abe1530122f0aa743682559519fc05560348091a87ff2164425ea91a90b030af60b59040045d5233cc1a1406990350835780d9808174ab283269193685e205e5055bd2ad609174347233dc0d00068403500105909e2225a1ffc84fa44fb230a822d428f818fc89b645a50272923382bfe1b3c8d9f4368233e819f60cfe036401a701ace0690097a82bfd122e845a0577a40a5288a08f704db213208ddc1001124e8aa74653a3ff91ffe122d0952049a025e48444044502018101604960990054b81234891742ab02ac8261e8c2a0a9b84c08263832ee0da286d2433d033dc0d620d9b06af82bfd240e326a2a52867a068b0366c2620326e194e8ffe436884c0819768c9b460b81b3919ee0d17035e036ac154e8fff02382170014fe332a2a2c13cb261f0ca747ff2185022389167197706a106bd8447027e419e86c74366d0da0867a067f01a440d2053fa08008927420502338119e049c049d03b681dbc4e9a24f4246a08008aa745d523ff912de0b260435851e50ad0149f0a6e839ac0f0007a603d401ea80f420ebb099f24ef4275a94e2040ba50d80842058048da11c18200220a8104e091a48de08ca82002249d1ffc94cd0a64211101114093b024f03a1c1d1611834a4ca1a21184c11d3279704004201022ac2382944d1a1f0baa4653a3ff929580c9a464da31282960091a468da34790cf40cfa06bd81b440d90062246232430c181c111c433081e101e2e32ee080089274467020a8a4441001124e8d9e4368233e819fc06880348023290918891a44138233ca4442ea91ffc85e405e30326d2386311a080089274204011101114093b024f03a1c23069320068721a290cf40cfe06bd81b440d9444ca289404004493a33cc0d22081743c203c5c0ad886ae467b8343c21ae08ca44a3093e82002249d154e8ca747ff2480523b4858144ad011100d6286b246b32359d0cf40cf7067d033ec0d520684034401ab00d900d1f06cf823290c448c46448d23269128c066a02090225d13be055e45398147813e62a6e19348be746cda19e836141b3919ee06ae0ad9067a1a6d067a06ad856c823d1446863f0c9a847b0c7e820022a9d18e60b4a02462245d0aac041408d31029820022a9d09e484f1420902ac848d4100117548aeb021202ef909188d7b433d0d1b868d01a380d6406ce024622bfd19348b4a08fd046e18b5042213ed0baa45df2447017cc27da154e8ffe42a601850187e8d8e4364a19e819f6069106ad049e82af4329d1ffc8d3b469f219e819f60d8e06d3921c8553a329d198c0541064da13a51b36867a1a7704a14567246583754315c65dc19510dd48dda436c036ec0e5407290803032fd170e19a2194e8ffe4348a349d0cf40cfe06c70366c0da80c3f464da1850198c32ee09f48a3e136d08f2127d04a1440da375d1b6c1b6a200c2b3a0ad815fa09e42a1a154e855604b5049e90d248cf7068581a8808b440a60d080d2a03500252909e2112a124e8aa7454b81550127c84a419950baa4653a3269193685f2031b027dd0d4286a2433d033dc272686d224d30cdb19770ca74679a19f10cf40cfa06cd84e4d1b4c49b217548ca7431203b781936923046cda19e8679c1001124e8baa42ed04e95119c0ebb4944091785d524e6d17bc0c9a46cda1b410cf40cfe034881a409ccc49d8250a127a09190cbb431b0cdb84ad855e840ba11e049f42ea91ffc8d8e06cd830fd17bc326a17548ca747ff24e08187e8bde03088326919768d9b433d06d18653a36390d90867a067d01b441b3c0cbb431b0c9a84ad04fc840ba23cc11b424fa194e8ffe4679a19f10cf40cfa06c70366c1b4c0c3f464d219a865dc329d1ffc9358433d01a440da2127a065da12311a3c8690467d033f80d9006d0061fa19a864d4329d1ffc8d1b06c70366c09188c3f464d249e90cd40d27465da33f836a4249d154e8ffe43488357824f4093e44ad823cc0abc86ac467d03598948c249d154e8baa4653a2ef91af68d7e4360219e819f40cfe068d835581ab606b106cb0366c1a4c067e064da49e82460048c448d24a34127c895b02af23318143c316a154e8ffe42a601850987c305c193686ce467b81af01b5605c019951024463789b685d52329d243c3ffa0c5811c217548ffe427e21a850d44867a067b836381b3606be061fa326d0bc42efa17548ca742f10315819768aa747ff215300c280c3f427e236390cf41a861ffc8c2a02c8862282002249d17548ffe493d048c00918891a4963219e81abc0d7b036882ef925b486ce46cf2367d19ee0cfa067d836ac0d580d67252f040045d52329d1ffc8c9a464da17880bc80c56065da185018dc0c3f4364233e81acc0581457fa164408482bbe080089274553a329d1ffc8d4f06ab01ac41b1c0d9606cd849551936892a054b823cc08f0055e440ba2878198c082a0543231690b028aff43060164415de8c3f46afa185019ee06d219770baa4653a3ff90d228d264693a19e819f40cfe06c70366c1afc06d42441125f049f223cc08f0081744150160515fe859115df04ee09d30400446d0205d0ad8042415ff0ffe493423098194e8ffe468da34790d20867a067d033f80da206c80368126d8493a2a9d096c096a127d0ca747ff21a451a4e867a067f036381b3606d4061fa32691936863603308cbb85d52346d238c8baa43482486919fc05e203680c9b8493a2a9d194e8ffe44a3812900abc854c065da31588cfc100117548ffe468d835581ab606b106cd8326919369242467d01ac01afc0bbe42f20160515fe8591241104004493a2a9d194e8d2606d3024f9096c091a44a3823680abc881742a60109019768aff462b056c82002217810ce205e17548ca747ff233cd0cf8867e433d033e819fc0d8e06cd836980d800c9b45df2178818ac0c3f430a0cbb85d52329d1ffc8d1b468f21a410cf40cfa067f035ec0da206c8036802ef9187e8c9b430a0315865dc109016942bbe17568bd623d904004216010c040bc2a9d1ffc896f0593021ac09188581468fa33ec6b3c3ff91f6e07f603a403fec0f280f9b03fe01dc41f8e875a48e90f5785eb8668840da10a04ff4139913fc84f413ad088f102f0aa748ea8ffe826881340547c2ead09d08beb09cd0400433e034dc225e205e1ffc8b2604358470523681606140e0a0b0e9d0cfa1b3d0b2623a104dc09cd10fd0887044611a1c868a433d033f81af606d10365114b85df219e86bdc30fd2344367a0c702efa154e8ffe44b7821ac164c11922366347a16be086e064d246d84e5433ec34e41a7119f6367e1acc8cfa0d11067a1b37060e0cd10d3709c90db606eb84a185d5a2fa80be8339a0b0086c8467d0d6685cf096784e509b684e5231191a6e8cfa0d91089b02270f36860b8cca82c0213910d688cfe1a750db61b8f0551197f0672159d0672197f06d80e110b9f197f065045f50ca682002249d154e8817449f2211812d611921ffc8c2a0573826d84fb421cc10f4206e16540b2f0ea904004493a221c0888231a08008fff046521191110c10d122df0aa74653a3ff92186111d188d0ca7465da1b450cf40d8618370fff08a80456022ba111848af0ed7867b81a884fb435f919f4369a09288654437501bc00e4c452a0db038be0cc032fe16543b3a17548ca747ff233cd22a6443a17548ca747ff21a4521fa867a03030303882143ffc89cc2ead179c05ea194d054c13ed10c3225504a1465fa12000aa4259e08009005124f0cfa0cf90fff068721a290cf40cfe06bd81b440d9410c3089a244b87f94100110b641a6219c194a16fe252a1ffe10d122550400420403a2c8954269c27242ca83f4436cc380c1b601b5e206e17548ca7489223038223890c719770aa745d52329d1ffc862043112181819d432ee17548ca747ff23038875c1001124e8aa748808205d1156085b02322435c12dc24fa154e8baa4653a3ff919e6867c433f219e819f40cfe06c7036980d8043c2124e8432086a0435c49f42a9d17548ca747ff21a451a4c8d27433d033e819fc0d8e06bf01b5021860cbb46750431c0c448c26177d092747ff81f181fbe24fa16543e1a219c273a1ffe0fdf45950fca824a212e8097812860dd48dd7436c036d81c8c0e3708670ca68553a25ac115c1192154e896e044708ca83c722ca83c4c317c2f042ead180e06010bc109274653a1270127432ee154e8ffe46750305c62342a9d1ffc8674030a0622820021af90d808cf7067f035cc0cfc1068102f0aa745d523ff90864088f0852041ac177c8d7b433d034381a7e0d8e04632232915760ab20311227c8806c2a9d17548ffe4358a35990cf40cfa06bd81a200d900bbe4465218301576311a092489264241011d040dc1001154e8baa47ff22ef91af686be4360219e819ee0cfe068701ac41b0c0d8e03510357c0cfc1073040ba22ac10b608c642322160115760556042503119205289de183704004201010c80b028580441382bbd08b0231a08640ad60b030432102f0400457502d2d107c160219ee363e09d227da177c88174360233f833f419e81b36326a08028bab44df82fac1036883709d10602139f06d806db036bc1b9e081b424104928200a373c1bde10494493220dc273410050db40dcf040da1204249416687e541b606d7c3638310417a427342a9d1ffc853205ff09ca8553a29fc0a58157a080286da06e781249124c84810473881b824a21bd90df086d8036e01ba80dd004a1447f84928553a3ff9140e13ea154e854c07ff218504fd41005175686da06f7837fc0e040e370273213a117d605e045e781465145c88e7050ba137840dc2a9d0a920aaa028505108553a3ff90a0813c20b740f8b03f901fd020021952102e893e433e233e8693433b80cf032fe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17823 21918 == pos 38 ||| pos 42 ||| neg 84 ||| neg 96 ||| neg 103 ||| neg 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 38 ||| pos 42 ||| neg 84 ||| neg 96 ||| neg 103 ||| neg 104 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17823 21918 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 38 ||| pos 42 ||| neg 84 ||| neg 96 ||| neg 103 ||| neg 104 ||| neg 106)) (b38 : f 38 = false) (b42 : f 42 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [76, 84, 169, 193, 207, 209, 213] := by
    by_contra hno
    have : (pos 38 ||| pos 42 ||| neg 84 ||| neg 96 ||| neg 103 ||| neg 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b38 b42 b84 b96 b103 b104 b106
