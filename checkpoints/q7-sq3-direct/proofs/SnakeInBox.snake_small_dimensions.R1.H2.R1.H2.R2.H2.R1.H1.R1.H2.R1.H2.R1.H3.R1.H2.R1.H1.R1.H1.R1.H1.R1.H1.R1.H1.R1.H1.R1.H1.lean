import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114909770817673))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47830433718279) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 1253401))) (.fork (leaf 31337759301653) (.fork (leaf 84628054144109948558278664) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127548389367904913555996806))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57727112241189)))) (.fork (.fork (leaf 57728185999397) (.fork (leaf 89464347790445215167578120) (leaf 92919941079177))) (.fork (leaf 128104984289447) (.fork (leaf 128104447402121) (leaf 101716168319113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130304812884133))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 25841409253391) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384971431) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783081))) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 64325255864341) (leaf 64324987297813)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 65424767508519) (leaf 65424633159703)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362575929))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630151012359)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333745221)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 51132458639373))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871693)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104501263)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 53331750412361) (leaf 53331750395977)))))) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 140244250521373594038632592))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 46734814781461))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704470319253) (leaf 121510599237829)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415303) (leaf 135804250415255))) (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 132507192107241))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192074417))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 66528305913909) (leaf 112434676557187077582389300))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424097) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 116559910174766)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2e3622dcc14dc8a6f47ff971b10cb40d0f2e5a97a4d12ee073c075901d680f120790079303c9c1e568f2f0515029dc0a380a37051781468b6160eea478323c391e168f1a44ff9678ec9d4100114dc8a6f45dfa3ffcb8d8dcb52f38215240a940a96054b81d181d1e0ec7076501e301f160f8e03ec03ec81f6c0fb707dda3ef81f7e080a05e3817980ad25ccc03cf227fc0b22096eacd90a6e47ff971b1bcb28522074501d800f140f9707cd03e7d146e0a6f479d227fc14dc896e0537371b10cb40d0f2e5a9678ecfcc29b91ffe5bb02e362343cbbd407fc07fd01d481d4c0ede076f81e580fa00fe607f381fe01fe40fda6eb783bfd14540a76053b828dc145e051a2c0ca1e911f0c8f724479029b914de85e06e36219681a1e5cb502b49783d15160546053f015049f4ac7f642c88346908600d1b06c302ef90b920b7a0d8e06c88a2200906269ca5a60a3263dd006e721ba51b5c0db603820392cba7a84de2ef68289d0c1430ea14dc85e06e36219681a1e5cb502c895cf5b2040d1a468d836180bbc8bbe45d38172416f41b1c048306d15a2a48dce46e7a1ba51b5c06d806db038dc0e320e4b2ef6830e9182c060a16d505e042ac02fdc5a5c2efd197cdc8d2eec22f3c0c3c0ccf074f01d400ed80edb03ca01f381fe605690537372d412dd6a2614dcdbb02e36376f10c7c0eaa03b801dc80f300fa603fd03f6dbb94051c0f010a6e4537b71b10cb40d0f2e5a828a814ee0a370517814681e948f876ece0f73848d229b914de8cbe6dd8171b10cb40d0f2e5a97645170e05c403a603a6c0ed20ed603c881f300fe00fea03f5215a4bb340efa4515029dc146e0a2f028d01e851efe87b644ff9678ecf2c29b9b8d88d0f025b02ee91b0c8d1b068d016467ed575bcbae65d85077981e041dfc0e73075783bac289c5c9a2e975d3e8537229bdb8d8dcb52ebba1d100ec20ec6078b03e781f4e0a77051b96c5479dd75b50ea807710a275d2b848da24e81d565d6d0e750a6e428e5c6c8200a29b914dedc6c432d0343c14540a77051b96c2cbab484120445839c80ea2073e43a5227fc0b2568aa08008a6e6e36219681a1e5cb52ea497539101e0738074f974fc3a4d72d4ba56846a076d1726475bc29b9b7605c6c4687839dc1d660eb6079503c79ba416a9a0b236a22b9943bde080285e06e5a974cc0be884d606590289d138c890a2acb04016e5a8132419365195138d0a6f44ff87872e36429b9b7605c6c4687974411d6c0f2a079903c79ba4051281e375c6c45b9829b914dedc6c468796585147e05910d3a0f2e5145e051a021803c3db2e81e1a14de85e0465fb7314b9fa8641032103218190e5d0444ff972887a5d71b116e60a6e6e36219681a1e5cb5b4ff0a6e6e362343cb9dcd81a6e3622dccb9440f4742c9029b9b8d8865a0687972d6cfe429b914dedc6c46879736cb9445ce644ffdc9b8537371b10cb40d0f2e5a82dcca74a0f3f6cafb678c0b1d67ee14dc8a6f6e36219681a1e5cb52e65227d813fe5ccc02c88fc4d16e6043002c959e08537228dee36429b9b8d8865a068782dced40429b914dedc6c432d0343c0edc0ee62e5101d7113fe0b7302c896a0014dcdc6c4687d96082f023ffc0a900be7074701d901e2e07c607d981f701f7407de43f001f84289c0a6f6e50a27fc1e7cd0f4b8d90a6e6e36219681a1e0b732cf35a82a8940f3f82bb5c908537b71b113fe0b730537371b10cb40d0f02c8d95e8537371b11a1f4e9614dc8cbf45c3019c01d34074e03b503b5c0f20079207cb83ec80fb407f103f903fac0fec096e0537b71b1b8ec89ff287a07a28537371b10cb40d0f05b9967f9b2be858e058f968dc7e5429b91ffe5c17425b14e04a5a453702d4b1468414dc8fff2e27b71680ff80ede07dd83f980ff13896b8aa8eb303c601e500f31405a14dcd3a6291194874a6e252199c4b0fff2e2597099b3d23b7e08028a6f42f023ffcb76004be04bf03acc1e2c078c03c881e501e54079643cc03cc80f348f1e603403c1d186e09ff02901431109c4d08b05bf81bd91bde8dae06d981cc80e5450552c5d13f69663a3c6e1ffe5bab2e0e83b781f760fe602dd021c80b22a8c29f3859e829d31488ca7960fc6b5f50a6e6dd70100512368a6f47ff96ec0b7bc07fc07fd03a981dbc0edf079581e581f3e07d007dd81f781fcc0fe703fc03fc81fb48ffb477fa14840b82144e2879b4891a58a0540054302a384fe887a44399239991cce873446d701b601b6606dc06e701bb80de20db206ed96f817a3c093e4240083b287cc3ffca4163f3ab79a07d407ff03fb80ffc0ee707fb03fdc0fc40faa07e301dd00f340eae079994858289d6bea14dc8a6f6dd80345cb764504c44bb83acc0f140f1603c601e440f280f2a03cc03cc81e3c8eeb429081704b76c89ff290a8f07a85414311186e50801e0f0a6e43c951a482cc02dbedd6439dc12dd434a2a216ea61ffe50fb1fe50a6e47ff96e290a440e8a03b001d880f1407c607cb83e681f360f9f43e916e310cb4096e02c8829b914de8a2a2d8581470146e07c8477923ce9b20409ffb2a30a6e44b75381848d232f91ffe5b6f45c3817100e980769078f81e440fb00fdf07f321fd014dc896e2911a2ee91b0c86c4468d81a401a340d8b035a0a3d40b2359ee14dc8fff0515029d814ee5b5403fe03fe80ea40ea6076f03b7c1e56079603e803eec0fbc0fe703fc03fc8b4020ffb67dfa3ffcb5300eff44393fa88537229bd0bc08cbf6d9d217c817cc063e032081908190c0c87066d819b80ea80eab03b883b981e5e0fbf07f9943c90cb40a3707a5a27fed3fc29b914de8cbf6d91a19c01d34074e03b503b5c0f2407da03f881fc81fd6519f6d8581968146e0fca43d1227fcaf66858eb46f0a6e4537b6ad0b5765b14430f03a780ea0076c076d81f701fec8a3707a3227fed0456c2cb6220ee7b6150a6e451b96c291ce407642d4d876682bb560ead8221d100f120f8e07d3168069e5d6be40ffc52d229b816a581fee07e207e301dd08fc85a8d0f4d0a6e4537a2efd0a380a372d76217a81d4e0eaa03b901f800ff45a8b1e9504004537b6b790812088b039c03a381d3e0e73473da27fc0b2259022caa585fad6da3c9c1f6f680614dedacc42c716b5113fe079e07835a01ad67a15201d1e0eca2cab079eacae816481e35680614dedac22d00a1cf00eb40f170783227fcacf4da379bed0a6f42a403a3c1d94079e44ff96a12b3d425dc1cee0eb303c601e500f305a010f35040142f021968a6e05a9627ce212f812fc0eb3078b01e300f280f2a03cc5aa5aa0e0f1b8537a15a48ffcc96f02c8818401e0eda9544ff96308271429bd1d6e89ffb2030b7e28e2cffa873bd0d2ad48a1e300f2852e91e37521927ce14dc4a5d21fa614de89ffb3fb09ff02c8d63a82c8d5eb8537a39ed13fe5902b2a905902d1b8fab87c781f590b2568de14dc8a2a053b01470146e051a051781e051e9687ba43e23678cb4c4861023ff016440fdcd73d4479034691a360d8602ef22ef9174e05c9048302de8a32e2d9e14deda542d1fb69450dac8daf42a002a181b5c06d80380838280a10cdfa0a2509ab024090ec899ac29bdb47e86d646d7a36c91b5c06d806d9837380e02070a070501bb0229228fd453d829982538a54a080295694415a37b911de04c8036c01c08284c29b9b45e873c03ad03c5c146e0f0642c8d78aad15215201d1e0eca2cfea109ad08a1d201d9607da2d12125bc79f429b9b440843002c8d7a88537368740a383bda14de8a3f02c8829b914ec051a051795cf50f688f7b5a97165d07d7c29b914540a76051b828bcb40ed9fc43a703b5c0b235ece0e7c075c1077a1e880b2259ff79730591224cd73d82185985a4b787a282c8d95f82c8d9e482c8959eacf141d880f10078a03e303e6c0fa45381432d167bca74a1f2214dc8a2a028e028dc1de4d9511e754f9c0ee905e045f350f282bb53a5aca65541ac8159dd82c8d902832d04a941e96599c29880f3f8537b672d0ea259d844ffd9cc9aa681ce9b3988a6e549315cfd89320e97428d028bc0e82d78c1d0d12a50e7d05e0465fb66710c440c46062381db8b33e59c11aa68efeacd1166900fd8d9a72b9fa29b91a348d1b053b034ac1b0c05de45df22e9c0b9250c846e72373d1b5c06d8038a0389c0b188aff422c01130465c29bd151c3d1f22930a6f451fd99d9a97029b914ed5cf614de89ff09528f478537229bd14540a76028e028dc0a340a2f2cb2b66150eb8875e475fa27fcb3124df56b9eb126416f41da21b9cd31646d7038f946f429bdb2f689ff027f144250f388f366cbaad4b889370ec6b2be510943ce365b90c2047fe03d0223c816f40906288106d15396af5927972c49b624c8a5b00f409149287714321201ef59214de87580f0e227febc5525bc783d4c407674136abc54136acadc15d8a7014c420800d67a420516404a6201d9a1d8e07d8af150a6f451f9647514dc851a051781ec9b2743dde0802891b4537aa3791c7c87204391236b81b6606dc06e701bd80e1406ec0733836dc2292100fb1f5091b4537a1648524c5903430c8185851bc8e3e471fa1c810e42872246d701b601b660db6036e01bb80e02072c0715039b80dd80e670380036dc2292100faa370400448d229b9af66844604470223c14ec0a72053981468145e08cb43a021d091a568696468d834780d5c06ac02c909da442a01e5c146f163128a9410c2c5a43ffc08d4076103b503b681dbc8771b1e1090613aa223bc08ec082b449f226ac14cc04e142830a8f8537363b40a383abe14de8a3f2c62a185851bc8e3e471fa1c810e42872246d701b601b660db6036e037380ddc0701039401cb01c540e6e03760399c0e000db708a48403c38fa0592048da29b914de851a051783aed1d7cd504048315460f0655f4ec5e41bd9354af05e0dec8def46d7036cc0e64072ab17757d2b173100f02c929448537362d97f434a5e14dcd507a52f0a6f465f23ffcb14e863e0333033381d4e0eaa03b901fe80ff889ffaf670fff2c2ea1380137c0b732c4aa3a1c1d14076207cd83e7d0fa4061c146f21c8987bc06dc183f8ef287ff8c688b12007520795d7e7830e161f10802891b45372222c08940896039e03a6c0ea0075107558a3791c7e86d81e5ca1bf813ee20f31cff0a6e6c38a1ce01d3e0754146f21c890db80db70e3e81470739c29b9b0d8875a076b03b6ebd4429b9b0ce8f2f07f503fcebd4561890fe028de6332ac20039155ecd0c3c0f27af5304004204582b8537a3ffcb00e580e2c1f9614d0ec40f9f43e9027fec1cd61310e70075a076503b581db651281d9d0a6f45b98cc50662a31a22c0ca27fcb0728ff303aa03cbc1fd451270fd1052203a201e241f1c07cc03e757a7ac12160cd16ec1aef0dc8a1dfa9dd560c11f34560e0f91040058d1160a908100e9e2988074982b483ffc662a57b42bc510f7877fc221816e6581518d10cc50662a58196c08218781e4e51280fcd0fff079581fe0a2503f3a1d0e078807c583e68a5761f2266283315af15088b039e03a281d1e0e9b03a8144a03a55601416e75fe614de8fff029101d100f120f8e03e601f381f3c07d047d3827febd5c29b914de8fff2bf62222c0e700e9a074f81d490ea809ff028e15f4c739c3ffcafca0f2b07cf83eec1fcc07f8af330a6f44ff95ef4afb457c845c303a6c1dac0fea2b0595f4e332c3a280ec40f9703e91582c87bc0ef24e3ea1b591b648db746d7036cc0db80728073381c88201e6206634457c343a803b6c1fe75ece14dcd7c0439e57a8abcca1d681e5f5ece0ea2076e2bdb21b591b5c072802c91df98ab2071f487bc3bfa14dcd78a43c483e380f9c0fa629e5a343caf4c843005b9d799827e3cb9a89407c985b9829b914deb54d0779a28fcaf30573f6bc9a1468145e0f66698b07bc8d3a3cb9946f238f91b5c0dce2b9fa29b989320f96428d028bc1ecc87bc447902de8da2c246d14dc8a6f465fb59e90b8c0b8e05c7817200f200fb203f883fac0932093628cfa343c16e6573c43080187051bcd709471f238fd0e40872246d701b601b6606dc03700371c1b9c0e2606e301bf81c540df606db8d5341df68a3f0e3e81648ae9c84014537229d80a340a2f23ff03db90f808fd6447902ac81056848105bd09168200a29b915f6857e462b031ac13960a2f03e02c2f0ae8008ab4206023182c655a50537c29b909f8449b79730a6e428e029bd1df68a3f02b495c250b24570b4218071f50878087f022101b591b5e8db246dba36b80db00db3036e037980dec0e260394037180dfc0e2a06fb01c88ae180fd66b8ca313d052429bd0bc085f46b7a883150c643c19462b031e90b18899a42a006e384634d4ba37ed5b14ae103f5aa5b03f2a0bc0d6f2436b236bd1b6e8dae036c01b700dec0e26071501c8809c889c76b7c15bd42fa41781189e060015f705e043190307858b4100514de85e06b6521bd91bdc8def46d701b601b6606e2038a038f80dc20e27037211e550a800a8e23c915b5d156405580415a17d10ad00632162d040142f022bed0afc8c560627818d8115685f442c621030107c3403118d04e444e3a29b9ad7c051a1edd05981a970eb5425ae567f28c895ad87e5410056c2684c810d7838fd105686d8042d43a08537229d80a340a2f07b721f01a2a49dfd048301bd91bdc8def46d701b601b6606d606dd838dc0e040e1b071381ca8ad3a8b2a224dc6f9820035a4d0ab84717454f02a980afc881742261b2c825d47928200a29bd0bc08b6b4659017d1189e04c9063da2bed15fe8a86055993f0c08980a0f4415a286c10be845811974b3f43480363851ea449b6873040045dfb58e90a92054a054b02a5c1f6c0fbe040502f1c0bcc537142b4829bdac78890b051f829b91a1e0b732b2d159790c2028de456d31bfc70123ebaac980fab6b2c958f87d7410c0aa4429b925ae4701421801468145e0f6747bd345490dec8dae036b0fe86a83c2469ac82a11f52da316c58e2c8c8a06c3a128008e88d1e0d330fae4ef4a10c016f416fe29b34dbc2a5e877aab04a16d8ac5656322b19956690cb4727aac1e29be0c38562369b8219680b701af36b06878e85dfa2f3ca432d5eb45bb016e00efcd60d1faf0b7327ce01ff8ac2e0a6f42b4956690b740b6f051f83f79612ac09eac2295644443158280f04d19a37230a6f6acd228fea72c28aaa0e429bd147f51722ac89be48071056915eb829b914ded5c42af5957b8ab34865a0687957bdab728a8a0807a399d1b660db203900a37814dc84fc053734a3108603fa1028d1cae9993b2fe8537a242c147f577a14dc8bbf465f217a4187c0c3f031001884a432865a0687951aca99c3f2e14dcd596029e1575ca6e04f9c295f87e9832d15751a6d83c6aa62054e10537349b514dc8a6f42181126d89320fc7428d028bc1ed487be68b5a2dea99fc29b9177e8cbe45eb0332ca43a8d0f2add35658a5763f3e41461e0214541a742acd829b914de8cbf6ace312640a38051a0517872b90ef8877869462164808602904471f238fd0e408dae036c036cc1cd40e6e07338a4ac7a3619c689374a3241463baa9f3807fe0e4f152f43c1429b914de890b051f9538ca9ce1510027e029b9177e8cbe6a73155c917ac0c7e063f81900a43ab9ae4218010d889368d1a468d81a601af40d9f065ba1468145e061002b603dcd1f0ea1192aa08fdb8200a246d14dc8a6f6aa634dc1762684302aabaa3791c7c8e3f439021c891b5c06d806d981b701b9c06f6070501bb01b6e051a051783c2da9ec3c3a0b245507113c137e043b284e444e3a1ca11b5c0e3e10edd4d1aaa113e70aa8854eb2534b126d8932550b1fbd1c7d42c928e2832d55408efed50c848da29b914deb9ae42181126d8932051a05179544951bc8619030b038f91c7e87204390a1c891b5c06d806d9836d80db80dce037701c040e580e2a073701bb00e000db708a495451a31e0f7e42c915410120c275553aa214b008ec20d239970f6b68c707b1aa8383dad0f628b7a28c5a164a862c2de9e8141648524c296c2063518f82c908765750e87aa197ea766463582ec8a9fc86825227091b4537aa51d4f520a6b0533824f90a04a47a120c27544477811d81056893e44d582998807684e142821ccb83080a3798ffc38091fbd3420602105b605b993e728d8429bd1a2e100f43992399d1b5c0db3037b036c80e401c7d146f08788138e84e450ed829b970be8a6e428d028bc3d8c29b914de8bbf465f217a4187c0c3f031082f280cc45219468782dcc90120f4644ff813f2a5e421c9b04c29bd75848430224da21c810cc0d1a43472347d0efc8d1b068f01a40147e0d2b06ab835981afe0d8606cf835780d640d77035001779177c85c92a3b8403ca93a0592a905091a4537a184051bc8616071fa1b601cdc37c3024b2173917561bb70256025680ac408cb44f502b6908980f5b454f0166873e28cb745350327d4a3d37e0138e84e444cd813046f861c9b108a83dbd1eb6d177520907324733a36b81b6606f606d901c8051bc3613027223dbd0982726e14dc8a6f6a2fa2a1c12dc05690537a2dcc90120f46451f950c03bf429b912dc0b73a8ad061c044306d08610451874d8e510e848d229bda86cd44444fb013f81eb685900b2a2ddcd116c1ae6468d2347d1a36069006ab81a81db8d2025a8729027439121b701b6e543c4af1543baa1d0fe883bf548728884fe880efcd18875350a6f47a3227fca85c890b02b482c7c10e4d4e60efcd21c02c81507c34e81afd1d61210c08936a0a1468d213041a36045006ab89d6946f2c208425a3f5e14dc8fff29f3a1470145c0519051b14dc0a702541043c89488c7f35502c1dce07fe03ab01f8a8cdc3ffca80a07fc03a903b781f77466e08028a6f42f0232fd9f3884be04bf013001e2c0792079503cc81e1e87864783a27fc186e04e2437b237b91b5c06d8038201cc80e0453e90338a299d803c29bd0a589fca1ffe53aa42db14f5912ee0e77075981e281e2c078c03c881e481e54079643cc03cc8a25143c61ffe53ca429101d100ec2078907c701f300fa08fa6289413e707d543ffca77607fc03a903b781dbe0f2b07cf83eec1fcc0fe707f914e1c1ff6d214a3cd0b73a7691af10d7986e407f340ef203c05218a91194dc0a70250d2290e93e701dce07e203ba1485a8f341001a748840a040b53a5a7ce0ee782c853108537229bd1ffe538845c301d301d360ed6078f81e440f9807d807d981fc01fcc8fea2911a3be90cb40a37028d028bc0f4287b647bfa27fca6fe0b1fa51b0590a6fb0fff03fe01d481e560f9f07ddd12887ffd2d5a998878e8443018728a2429b9a6565376451b94db10f100f8ba6210fff29b814c410f180fbb67ce07e287ff825dc1e56cf9c1e670a6e4537a3ffc0cb4051a0517877a50860533e29a994c4112ee073c03ad01e241e2e0790079383cad1e5e0eea478321e391e16d3431e1d0a6f47ff815201d1e0eca03c603e381f640fb707dda3efc0ef48fae43cf23de91ece89ff28b5a2de880d40542a219040045dfa847d153e06c4434801ad0a662531042a502a5c15b48cb64b69040045dfa12f012f6040402d3532885dfa17a817ad4c4214dc85ca05df236191b0e8d1b068f01af00d3206ac0ada829d814e6051c028d116c508e8889f09d30dce4374a36b81b6c0e3e037c512582002246914de8fff02b494ba51116044602240125012540738073b81d101d1c0e9a074f81d491d4e0754238b14349a3180e96473da27fc3bd284301994a29b914de8a3f05bd06c88363814d7146f087880a341d0214dcd2d86972028dca5b94b860f14079103cc50cb87ff81ff01dbc0f9f07f350d6a911948749f3807d4a3190fff295d94b390f140f9f67ce07d48200a3ffc082450fa1d4d52ca475981e440f3147aa1ffe52bf03fe03b781fcd47aa1ffe0fda42e0943cda200b0164fe9522327ce148741dcf46b20800891a4537a3ffc0cb4529642350235808d809260493839c81d66076103b201da81db40ede43b801dc41d6ea70404ff83b3d0b4c52a0199432fb8537229bd147e0b7a197dac208086028de1e810146875dd4a490f14079103cc512887ff94a340ff80f9f07f3511482d3528b9c61b9ae8537a32f9a4ca863e0333033381d54077207d301f801fd607fa07a53488913fe08c70537229bda4ce8a3f05bd0c20851bc526c4218071f51b648db307338403c09f8e6ba36441b1c04e3a13917a04e8de0f00b327412f526247cd81fc28944246914de8cbe6913148a4a43085220523014901d14076207cb81f4809220cca079d227fca45c211f02ef21f29a4940ef2598b35398537229bd147e0b7a18410a37809f80450291ca10c089369b1c02722346909820d1b06ab84e99091234ad1a5c8d1b0348034680d820d8b035a0176151eaf3721b0c8d1b068d0362c893674be4846b306638c8d8683e303ece8944170688053e707f742efd197c8c7e0320096d07edd3e703ff416d816f4212e1faf4f9c1fed0a6e4687d1288537225ba746429b91ffe0ffa075301f782a6a0eff45bf025b808028a6f47ff943cd0a800a86054709fd10e648e676885a36b81b660dce0380838681b640dff0af11463116de0fda68f6b04bd192e2fe3047914634105688577f2b0a6e47ff814607b943ffca3cc8edf682907748537a3ffca34651d5478b01e481e540796479901e6980d00f074775a30dc13fe43b505bf50c4853723ffca3800ffa075301f400fbc0fe707f903fed0f488eff61da82df8a38a096ea1e70a6f454709fd11cceb08fa2170a6f68d2851389f3850f2287d146781fee0fc607d501e990f04962c051f946a4a3588b6f184ca3f796104a37a663a449b0d3a4a6382db02de8663a47351fbd0a6e68278fef8537212da8cdc1e481fcecf9c1fdf0a6f67ce027fc3d3416ea8cb53e700b201c9e9bf9405f1c6f05909bf9050a44d5a0df838c340dc38cc2c7ca2dd449e16f53cd216f5462e4b64178209b543b6a2f29983146f18088a8d15e28537b4605151c217310bd26a9caee460682d38870e4388236b81b6c06d60374cd398537a28ecca4410051c7c872246d701b700dec0db704e3b0f74272472ac663a28f5a2bd08f228b38a37816f5453212368a6f465fa38f90e40d13a46d7036cc1934781e08008a9f108fb1bfc15b48d8642120346c102e86bc0417056d62d8c1005138e84e468a2a26ac0990400a7fee5145437b21be11b5c0db60374cfa7a1e405e08efe944950dec8def46d7036cc0dac073203950fe84a7e4100512368e3e439021c891b5c0db3036e037380e0206ec06db8122111fe0481049f220ad0990783e16e7449a163f448a163f44520bc0933561e304e4a88f04b1c799a9cab51eb0bbf469f21a811a36069006b30347c1b1c1cd6147ab3348537225b87f46449b3bd307204a6acf9e8d9fa11e1e8d423c9fb6c1cc92d2c4a5a14dcd105079ba14683d3429b9146e05181eed0a6f454516fe8537a3ffc1ff685210c17d015a7ce0ff7a7ce0eae8200a399d396a8db3020e150085b9c96fa80acffaa7ce0ffe83cd301a0a03742a216f445a214dcd0d946858343ca1ce8b1fa1970400448d23ffca1a40b1f2745a235808d8076403b503b681dbc8ee762d8ca1082c814350a19250cb28694e8b87ff9434076f43ffca18c1d4aa19650c927ce143181dcf3a2e1cee0eb39d1708733bd30b7a0b4c4f34a7ce075694b61149832d14248a14c504e0200a29b90bc0d04c44bb812f812fc0e77075981e280f18079103ca01e601e3c896e02c8925bc89320f07624d91a7809c4bc171e370b6f28258f1e8200a29b90bc0896e27ce225dc097c097e0260039dc1cf40eb3075b01e280f18079103ca01e6016de503a1e3d0a6e42c7141f8a112896e27ce23bad16e4504e1e3d0a6e44b713e711cee0eb303cc03bad164c08726c01496f453b8a6e8200a1781a09c50522826220a8097c097e0260039e80bdc50590537a32fd1e0e84e2437b237b91bde86f846d701b601b660db606eb01c200e2c0e370399039681c2e072a039804524165e065e56f48cbb8537214600a2c433a0f0d058e058f8a51078dc100514dc882704b74f9c82de1412c289d3e7208028a6e42f0225dc097c097e0260039dc1cf40eb3075b01e280f18079103ca01e6012dc5033461b93a30783c36b80db00dd606e7cf348537229bd6b7e502b453f027fca05285161e0f04e228138f078bfc8feb8787d40010860295c6799045a06b72872e4398a36b80db80dd603754f348537a14800a420f074775a16ea4b7c3ffc9f380752076f03cac1f7607de280333a3014de8fff03d2214809ffe05ba1dff0a6f47ff93fec1dfe852127ffcfbfa6ff0a6e984113ff06c3e60e29f58178210e53f5e14de8fff07ed33f541dfe8b7227f5a27d815160a7e02a082a1c0b22449902b4cfa58537a3ffc9fcc85200a9a87a487ff93f649cc607a467efa184010e53f621ffe4fdb07b926f761edc146453751dd61ef410c27ebc1645ab0c15a40b230f7a14de890b029093ea89f888a7f02a104525600c1ccb06eda1b700e68250942f023ffc16df3eba16df3f0a8abe17821ffe4fb267df125bc3d24178138fa86d646d9236dd1b5c0db3036e01cb81cce072227d6129882f023ffc6c34cf9e24b781e91185c061a0be90a6f44fb02a2e7d241b581bacff0a89371fda0b224fa105b7b66082180d8690c211ffe1c7c9696250504014537a17811a2e4e7d42a40153015340a9b02a703a380e900764076583c5c0f8c0f8f07d981f680fb80fba03f001f84081c041005ed82f7c0b224f7b44fb027fc1e7c88739bf34f2b67bba30dc9d183cfa79e4857602c082c989e784f334537a14849ecc8430224dacc7516de0faf679913d8022d0d6e69ec40faf45b79126627353cc89e8e8cbf4397239791cbe873146d701b601b6606dc06eb038dc0e640719038f0385c0dd44f3467a082d1d281485d00d40a19c50d0806540b650a6e465dafe9c195c07b445158f7b848da23b8121e093e45d98b6682db13a389e6ac96f224d817048d3c3ebe9d1e3bda364c246e9c763bda14de8a7f02a104525600c0ddb4da9b5b98537b3a301e7c8c37029013a5516fc4ea5046393af09d908b6f07d7a467052ee8c7b431213b309e028c5603150cf711b5c06f6038501c980e5c0cbb5adca1950195c0e66436c037ac0e120e2a0537a31a8878809b30547ad018271429b909f81510277201f59424484501fdf034ad0d2c8d1b068f01ab80d6c0d8b035c13ba815d40c6a0579a3d590aa216d559b12a2f21e8073350f688a4f064bce898537acf910c520c9719ee236b81bcc06f6070701c280e30072c0397026681976b5b94271232b81ccc86d806f5826cd13dc3fe5151f0a6e427e093a418d43d5a9d8cbfa39d7b4ec4634f4ebd853723ebd52ee8c6a07ab227dc94c64a690fad0430224db3ab116de0faf48b40467052eeb5b9463da1cb91cbc8dae036c0cf710e326e027f46449903eb23ebd22d029774633b3ed8537a32fd14fe054208a4ac0181bac8ddb465da19791b5c06dc039401cd018f6a19f18f50ef6674910f0271dc16d89d1c43c523bab539a24c816f07d7d39785374cc74893525e211e40b4a438c21c651c6c8dae036c01b701bfc0e16072f0381d726429bd0bc08cbf66ffa17c00c3c062206230311c19bc0cdf074f81d441db4076e079383e6c1f6e07f003fd0335c9cc48520029083d1d1dfcce2514dd0a6e672ea30dc1e8e88739bfd4e3a42db138f41dfc85c202e081fb10b224499237f925bc89360f4763858dce40fcc8c7642c901ca10e52872a46d701b601b6606d6070d8389c0e3c0def0e3e883ed8f2213920b220b7b043943de8537b38801dfcce3344fb027fc9bfa3d1e18ec87284395236b81b6606d6070f938910860059121ef229b92ac80f4744fd4dfd8b16816e810e405916c13090b2707865e40fd8ce13063b21ca10e548dae06d981b581bac06e835b10a6f44fb027fc8fc83d1e14de84302704a27d813fe4df91e8f0c764394236b80dac15e20e3d871f41e8ec96f45b7be7182b4cdf484fd4df9821c4df998f38cc75fd2423fc94e4273a1d7c1bd9354ecffa0b203c6a2d641d620802891b4537a32fd92d44bc142db1327c99824dbd446d0236c11bc0937024e03b981036081f049781da10b74075842908f66099ec16b242452231c0a843d9a0445230dc601a998a10b6a1cb91cbc8dae036c038dc1c3607190735937095ba406714954031d90af80afa168f05e04aed22ad925460bfb18ed0a2a9b7705ba0ef5091b465fb35b9093c052205250292c0a4c0744074581e241f1c07ce07d303e9c09300cda07cb216e81de6cda04537221cc1e768c370bfa300d8cf3d35c41e768c3721f7066782cfe40361571271f433cccd8602f0248856140a9e54398236b80bd80db606f501be0266a84e45630013289ae426ce080285e0471f238fd1b5c06d806f301bd80e5c0deb099aa139137f28c1a0325135d01334840c31d3101844c701648d33c29b913f40518839f0a6e42f0232fd9aa2863e032081908190e0cdb075583fa80fdc8cba42dd01cb91cbc878146d701b60359286d60381071f41e9689fa25feb35480a301eea9a7c29be12368a6e465fb34690b8c0b8e05c781d381fac85ba077db34d40f44cd3c5790a38fd0db0071c2478cd3a852b023c8284429b981fe05160f81040142462245d08f100e6186e40ff03e02667838fa4d214200a38f91c7e8dae036c01bd80e30071c027224cd59a44082b442f1b4094cb84018537248850e608db6037c0878814563dba9a004d03268703d281cf60f3a07a301e810b7407766504a10c20ecc30dc8b0c30a166740539855c4858e02dd039cc0efc0ef261650e9742dd0bdcc39d4136899f0888b074501d401d5405910439afc5a673933a2677c1cc91cce8dae06d981cb80e402f21242305ba073983be80efc0ef202c8821cd75dc16e83c0429bd12164cdc47eda231c998c3d981ff403dcd80968a7b5fbb4cc604398f6609994af080d3a13351995d1f4a177e8cbe6666217a00bd20ccf074f01645e4e416448b9aff7a1d2c0fd703e5016461f7c29bd14fe05420e658bc857ffc29bd08d40e7203b081da80ee20ecf42dd03abd0a422f1b1ecc03add99642f08995f0a6f453f815097e649c215e428e3e439021c851b5c0db306db01c040e14072e03760399c0e00499a24bfae628537229bd13ec0a8b053f01504150e09fe04ff813f80a004c884235039c80ec2076a03b883b3d1d6e85ba0757af6608097266e14dccc7b431f03aa80ee40fa607f583f6d1e9485ba03c02f6608097260214dccc2a263622e181d360ed603e603fa80fd487a142dd03be97b30404b028c07b682002246914dc85ba23d391f48985e4bfd2628a222c088c088e044781d101d2c8e7b4739a21cc7b300464602581a590e808d1e0294013080d5813a614dccc42079d81cf80f4087764908af6600e5cc04b06d703cdd1bfc0501201b2e768537221cc98084c3225e5330dc869e873c03c72f6608096b5e208008bbf42a482a581d1efefe0f120f8e21a78ef3839c01d681d940edb23cf075c8615030bc9840873803ad01d881d940ed6076d91e78c09c16e88f4e4c0d474d81f301fd407ea43d0a3be95e42bd98071f21c851b5c0db6036f01c040e5c070097b34bfd26031301d98100873980b0e8a97ef073e97ef088b97ef4c0045dfa17a00bd20591793d4bf7439e03a3e1d7c1d501e5e07d207df83fcc8f3c3d2e5e428e3e471fa1c851b5c06d806db01b781b9c0de6038081cb81c14070025f221d101d2c8e7b65ec8e73a5ef214880f120f8e03e711e7879dd2f149794cbd743e523ce97c103df45cc54bd203d023eb80f1c0fd7869f0a6e49e0ad06c825e0501173e03cdd5f3ab9da0ef4077e077501dd91de50e560860087303d02535c3bb429bd94a04b35421812ec515160a8704ff83d2c0f440f3b039f01d700f40887224b687768537a32fd97508cdb03f723d2d186e052004394a928537b2e7908d4076103b503b3d1d6e8c3702900c051994429bd97124b7445c303a680e9c0ed703c803e5c1f6407f107f581e89186e052004391126d7f460efb47e521649d78c29bd0a440744074583b180f120f8e03e601f381f4c0f96479da30dc0a404b7904390ef382e08ab898936bfa302c907c9a5b3230dc5e4298164c0981cf80e408db30376021c8876a077642e0845249e0c29bd96c0852025afa1ce01dad2d660f432d5a14de852025ac2c0501d2c07ea02c8cb45a5ab21646332c164414decb4d444581ce01d2c8e7b42900c8d9994d2d2d10e50ed6968a0f3a039f01d700f40b014966f4b3e448592d0060280e9774b14a510ed10da68e193316259d12ce510e41d6210e41cea966e08720ef90872191db3278537b2c8d0e8c0e8f076383b281f1c0fb207df03efc1f5c879e461b8148013fe323602c88d7a83bd4100112348a6f6582a11a811ac08d704930249c1ce4076103b501db00ee007710767a3add186e052004ff8c8d81d5e890e434e2346c0da2158402de0ab890b24cf5a14de8cbe657a218f80ccc0cce075501dc81f4c0feb07eda3d29186e052004ff81644646cc8ea14decae4256e214881d14076207cb81f480f948f3a461b8148013fe0591191b10f78779429bd0e700e9a03aa039ed0a4009ff02c8c5cd84638164487bc373921da929849594077c43d023f5c0fd40768074b83e580fdc1816237c0c7a07e3c29b995300f4b07a303cec0e7c075c03d083c180eec85c1254f230a85e428e3e471fa1c810e4287224a6ba36b80db00db306db01b701b9c06ee038081c280e5c0e6a06f581bf81cdc06ec06fb0399c0e000db708a48b92492fe0f3764cd2e769571216481e7eb1e725328bbb879b430dc95244a84474d83b580f99294a0bc08cbf4320819080cdc0eab077301e050cb885c1039725aed1b5c06d638fb091b653f129c91274073a42e0af738200a246d11b408de049b83b6c125e075842e0885b563d005921d9d4a6e253621f38646c1dfa0f1239c31dd54a6925320c8d98f6429b909f84a554a883855a52b0a6e98f407c99e622fef8ac242e180e9c0ed703f881fd80f448efb461b8ebc50b2431e81f9509f752e70a6e427e05441e6ccc8da332c1706270432f909b44a494667819a01d3c076c90134a25429103a1c1d14076003b103e5c0fa207d203e5221cc14dc8a6f42c88fe6187bc2f2147792dce41c7c87204390a14840b820dae06d9836d81b9c0701038501cb80dd8070008a4925fc0a301eca943e8e9a03b501e401f640feb92df040045dfb28410978097a073b03ac81e3e087305372164413f447ac4308014f1b62c16449414874403b083e381f4d25be92e7282292dcab0212348a6e4537b270513ec0a8b02a082a1c13fc04fe0439927ad09240e7203b883b3d2a6a271c4757a30bc5e4285c1071f24f051b5c0de603808d06c825f266e93d28746936d0a6e64ea218f81d4e0eaa07eda9c71185e2f214a9a838f90a30078046d703dcd0b8213c146f301c04192e08f280bb0400448d229b992de844604470223c1cfc88ca4695a1a591a360d1e035701ab014e40a7304f3226d8274c29b913f4087324be126e0936a863e03aa01dc64b7c1d181d8e07d8796d091a4537229bd933284920767a9c712a6a2f214757a38f90e4087214290817041b5c0db306db037380e02070a039701bb00e00114924bf8146075dcba49773429b914dec97e475383f6d4c84af21471f21c810e428dae06d9836d81b9c0701038501cb80dd807000a9a81e010a4205c108a4925fc0a303dce80b829be92de8a2a6717088b073903a3c1d5525be14dca95e5230829e844daf33608d40738076501dc810e7101229aebc860b82196049e0af2182f0232fd0b304946431f019040c84075403b883cbc0fa40fbf07f503fcc16de48040537b10101e968c370290027fc0cb88591072fb12641b66072a234f01fa10b240c7a463503d7d34e8151087630a6e4537b1f8d0c200c370615030bc5e428e3e471fa1c810e42872246d701b601b660db6036e037381c340e26071501c700dd80e2f06db924390a440e87074501d800ec40f9703e883ce916de087302c890f786e720ef2429084524922a8a9f056fa14f00d68929d423f0a6e43e4214600a2c07b247bba164a0a0c2efd197cc8ef42f502f580ccc0ea703b801dc81fd60f4a459782dbc10e605910537227e82a2021245064034bd0f00869106c502df80a2c05de47c3a2e9c195c090616cf48e345c303a680ed4079007d901fc40f448b6f2202312690b2312660800891a640e21028102c046a046b011b009240927073901d840ed80406048f83add165e0b6f22d881d9990ec087302c8829b914de89fa0a88054d41d5e852108a4922ed6a682bbe46b321ad11a360690036881b115de42efd0b2448a60233320ec1a568d2f511123ae91a36069102a9031a81b1606d106c509d3917ae8bbe467b82e58aa641160912c0401456fb21881ace86b4468f01a4060188d7b036202ce90bbc85c9242448828200a2a780aa4483d05df217790b920b9605d3921dc60188b7e244102b790ab80b1a45b3231ac09041aaa36c90d66435a2346c0d2006c106970a525119c8cf7022609d982c05219065f429bd13ec0a8b0543813f818e60c72063783ae90b2208730a9a854401d5ec824241da116090a8c0324d9e8baa25570cbe456fa35991ace86b4468d834780d2006d106bd81b10167485de45cb10e88200b211c15bea22206b3a23391a3c044c06bd82ce90b921b64441d8ab78200a2a780aa4483d05df217790b920ba70db226aac58d429b914e49b1a177e8cbe4233234ad1a5c8d2f51112346c0d20069102a901ab80d820d8b035a0362817ae8ade42ef288c0181e0c0b0b3285d8822e0d4d008cc8d2e511121a400aa406b448670400448d32039081004090223022380890092a074f039ed16de0a6e44fd47c1865f32015199e0f4645b7829b913f405910439bac28d3a480382c8c6afa3fd01e780f420f0605b781644893246ff224db46d85b791fd11e3e07d88fc905911fd4371a820022efd8fca47e4425e025e810e609ba46a7a1aa11a3606900368856100b22f25e10e6f2d210e7010e14dec79d44fb02a2c14fc05410543827fc09fc091a45b791f488fa08492075ba164410e69c9e1e748873794747cc475383d290b231eae0800891a63de210200812044604470112012540e9e073da164410e608cb638b054415dc51ee51fbe05918e550bbf63d9217a00bd20f4642c8821cde4e41644893246ff23d611ea921471c061e0c88734d5147a8224db711a3bab5ef85c303a680ed4079007cb83ec80fe20feb03d1221ce1d7d19890b6c479045c303fac16fc0efb42c8c5ca82f021bd9790037be4e8010064fea10060b224782429101d100ec2078907c701f300f9c0fa6224c9126c87bc0b7e1de74774423501ce00eb40762076503b581db60772224c9126c87bc0b7e0eb133b8080147674445839c80e780e8a074783a6c0ea00eaa224c9126c87bc0b7e0e750cbe638e91d748ea6866803b603d1910e60a6e44fd26a882002246914de880f049503a9c8946338b429091888739d1ca88e968ec707c583ef80f3cc6ff0439c701848d31d21124d167a8e764730239611d0910e63f9888090f3f479d11264893643de03bb2231e230c2a7c8e60472c239a03ce88932449b8d3d08731fcc11bfc48c289d20f100f06443986df5354432f9199d18ba0ed20f1f03ec01fd0484687a146c321b111a360690068d0362c0d69190a14de84da02900e96235cc346c1a35126e89362b6e0b940a9f0579235bd0d708d1b068f01b441b0e1584423f15846aa30bbf47ff82a7c8d3c8adf42f202f380c2886c9599c86ca820031aec5dfc359935224b5e14dc84fc0a8804b5c70aaee9e080285e0465fa1648782e33ea10ecb1b6d0e508729443f836b80db013354272238f80e640e27072d013200842083e0265017d17f58060e13ae26d910cf098fa0802891b42c90f05c67d4296c10ecab010524c2278039421ca538fa082b46d701b60266a84e4442d838f80e6406e103730386c1c4e0e5a10a6093ec4ea8bfac047baa391076c15240a942b6e8cca46ae2353acca46650087203bd03ba80efc0ef2224cc49b85dfa32f90bd40cce075381dc08c5a1e028d2e077a0775039cc1d5e077e0779112648d3ac51c89cd0a6e477baaf4809f81510096bba32820022469177e8cbe465fb1999102c08d6046b811b00924092603b601018121cc5b1034e234ed0d3c8766468d81a400d220694035881b441a5c06c406b50561057780bbe42ef282510b920b9602260164843b2866a4394233dc17540dae0399019c50c5239ef454f2c0b99c5b56f83a601da40fe9191212348a6f465f31901170c0b8702e201d301d360769076b03c7c0f9807d807ef81fd016de059102ee236190d888d1b0348034681b1606b4232101e850a404586077d2ccc5af548e548934d0e60b220a6f45dfa32f98c5885ea066703a9c1d54077003b903e981fd60b6f231681e010a42458622ce8f4a84392a308537b16ad12160b7222e51188d8c4885208c0715351d6f460502002246914dcc615420401024088c088e0224012501d3c0e7b421d2bcca30722efd197c85e8033403d190874a8c26bd4ab18224c8100110dc0867021d03c180f3c205e14de85208bb30400448d3176511ac08d7023601248124c076103b6010188b74c5b1021801d99121c869c469d234ed1a360d1e034801a500da20d7b069701b102b082bbc05df21779412885c902c901130437628ea19f5016010cbc8a9e0322059e8200317410e70075a03b103b281db6449919dc43dea2e0a10c06bd4891a424a01d11624410011d34076a03c803e5c1f6407f11518312659dc516e81234c5bb424a01d106652b12210e4d7aa0800891a446b011b0124c076103b6116c489d21d9a0b940a9f138222ce92b0892a91af5091a4537b166d08d404920493039c80ec2076a0757a148416de4586075ba726810e69c7214dec58f429090ed50ef40b6f0775039cc0efc0ef2224c9126a2025129d09b4458b05b7c585844581ce00e880e9a0739abfc22645137c8a52c56d22bc915f08aec879007cb83eca2b441cf01d140e8f8ad1075a03b103b2a2b4515bc8ae2aff0429103e3a2b441de81de515a20f122ff01dd50750076d81f380fe22ff00efd091b624c91579126e049c03ac3147089cc266b1d9d0bfe156f0401448da17818a60454842248225c1274081a228e113980e94859210dd8876567d41b6f4394a197917fc06d8070d8ab784639147089cc45414779a1f258a5471f614dcaff0077ba1648782e2c04147108765438c0728427e036b82a200df306fd84b5c75aae8720e9c0efb4e3eb147089cc0fca42c93af6a2669138089a6451247d901fc489320a6e44638544025ae04fc1c2abbc08200229b947b83ce11e6b9116c88224437453d110f4ac25143d0ea007ce89a9091b453731264895844ff449d01ce979de04e46280a8f7079c23cd7222dc43fa273113943a54246d14dc8cbf6279a292c149c44f1227301f250b241a74029e3b1ea264113ad47b83ce11e6b9116c88221510886f44e6077ba1648782e44e509c9440514dd05921e0b8871867d444ad266b44db1237091b42181133489b28937024e44c5a269913450ea007ce03f8913203bf43a281f2f133e893244ac8937052222640ef2839e01d680f12079007752f3bc266ac4ba09c907584b592f3bc1b9c86ea499aa13911b5c06dc071f01cc6256c100579e244ad439721cc51b5c06dc036b037580dd41149024630f2448bcb1642f043a3c1d940f8e07d90e9603bd5125d16de44a30851c4a284398e7ba250221cc79d5127910e63d1a8932449b44398f06980e040094ae8400868fa917da9742dbc891e8e9a03c803e5c1f6407f1220207a285dfa32f9880208c7223fa17a4187c0c3f0310819a01d3c0750076d81f380cc8376a0efd447a429101d100f1244041e770400448d311bd0810088b022302238111e0448024a01ce21f8429b97f30446b44fd272783bb3119d1e0c9b7d4e4f0a6e62021111188b64406079fa164834e81510096b8d4b870aaeef208008a6e45dfaf35c79c223dc055d0175088220adb456f21548154c0bd7460306d48102e845a023322c3914f40d764855b53785373102579ae3ce111ee110440a7910de08cc8da7422d03498102e86a149550400448d22efd6a5c35375e68236191b0e86c4468d834780d200d3e035b035d80d780d7b02ba056d488328ad6055d8157817ae881742fb096440b3c88ca4473a20c820022efd15b69553455303018102e845a20ad0a6e454f86ded15be8a7a108faf3057f5e361a14dca66b079facc740a79100a14dc89fa530d246179870400453722efd0a92054a054b02a5c0e8c0e8f076503e2c1f1c0fb603bd21e7927608a7a4e4f049057a10f96857343eb039d03bcd9a8c29bd09740442048da29bd197e997945250292c1d160a8f4c0d0853c70bc16e9b0cc132009a820ae87ac3613437b21be11b5d0f2a0dac8db246d7036cc0e5c0e6743190a6e42940733535f08c4a06259b3a8b43c032842d936c82722271d0992d07a16f70f02123685365474012c858bc32fd0ae0870e470fa1c411b5c0db306db01cc80e54073043470a6f4290814803bb46bfc513493a475aabb0209b4434f21d5afea0779c3ffc874ac3994537a345c2a6a1e0a87463fa80f050a2a21cfafea077dc38a858bd0e757f501d621ffe40b714c330e602a6a3bfe872c4351872b3fa80f03439145b78c28586a10d62871ebfa81dd70a6e4537a2dbc614285ba02c882db80e740ef60a880bc8124228541027f01cb91cbc8eee46d701b6049d22ec04735834ad0d2c8d2e4697a346c1a3c069003488349c1a6c0d3e06a381ab80d6c0d7606c581b201b3c06d106d581ae00d500d8a1136829c814e605161b9d21de180e20cae077bab748f0c429b9146c0ef61790a38f91b5c072e5d193fa91dfd15351dd7040142f02242c7fd04069219aa12f80980078643cd301a0868485c180890a6e428b1011111e40c970bfc814252cf632ea1e1e8a6f601b229ec14fc897214de85e0465fa3ffc8186c31b43208190819b6066e075583b981ff487ba468b8a61914dc85b605b7832e90fdc8516039721cc511e426580f8904014537a3ffc85ba0ea6076f81f400fbc0fe707f903dc985ce8a8602a302a384fe887324733a1cd11b5c0db3036e01b781b9c06ee0380838ac1b640dff06ed90ba085e4212c14c33010c0b6c0fda4479057755fc620c909150fff05db8c0241656a9866021816d81fb488f21fba848a82e14006853723ffc530cc04302db03f6911e40c97028b1091c7c3429bd1a2e426e42b490868197ec2a34615030bc855a42ca466f81d440edc07b854c3229b90b6c0b6f84992f21471f238fd0e40872146d701b601b660db6036f037381bcc070106f5838280dd80700857105b67fbd41cf14c3210050b6c42af440d8207c2d6488c7111541e94278c14e848da32fd0b8c0b8f03f903db95e428e3e46d701c620ae4231c08a0410205bf10a310b1c248620e790760530cc29742c9074a8537229bd80863fde428b02a2c14fc427342c901ef94cb23f1e14dcc289428b3fd38200a29bd839e41d814c3309ed1034081e02c882dbc7c3c8e9745459044ccbb429bd0b220b6f1f0f22a2c14fc054121388b98981923dae802040da207c8fc7a10f21638164c091b465fb089c84c8425445250149a0e24246d197e85c605c781fc81edca48f45b7816d81fac88f2064b900dd0b48af214d538718846382df814dcc24443a881db80f70c04303f62145811e40c9703e122418195c224219750a6e611c21d7983b0c0431790a1da10a2c0e3e464b83afd195cc03a14dc8a6f5247b010c7fbc851605458150418e6422a43a0a3a5d1d0cc010822540d560081012e075429bd0e900ecb07c781f680f68a48f42db02dbe092d072c118e0569210ca3e3e096c246d197ec20e42e302e3c0fe40f6e54c33010c820285b680c90a6f465fb080d19be075103b701eb909fc29866021816d9f38c1005839e41e04615030bc5e428e3e471fa1c810e428dae036c036cc1b6c06de06e7037980e020deb070501bb00e0040b720f4a206c103f054214dec1dc0537a4524530c859120219050109fcbaee816e0a6f60ec107591cfe84fe14c3216457e2c29bd82181d7a14dec0fa07a7213f8530c85912021ae05848da32fd149405268387091b465fa13c483708a4a029303e3c1f3c0f6654c33010c0b6c0f9644790325c2fe885085790a6a9c380c1781197ec17a42f88311819bc075103dc2231c2a2041ac461b3fe78537229bd530c85912021816d816dc24e90467258240fd88d2b434b234b91a5e88f2064b829c814e60516068d834780d2006911b9d2a5fd0f848d27069b034f81a8e06ae035b035d81b1606c806cf036ac0d7006a806c501840120c0cae2038832e97c3c8731454581b72029c246d0bc08cbf6090a30d818540c2f2096817d11c7c8e3f439021c851b5c06d806d9836d80dbc0dce06f301c040e300deb070501bb00e00415642e302e3c1edca9866021816d81fac88f2064b85a48200a231c829e881b040f902dc11145aca16fc04014537b05091034074142660a6190b22404317e2a3a5d0a8304be229305024fa89fc214dc8a6f54c32164480862ebb428b029f80a8241351f1c07b19ffbad06c3c60412f07bf232b8b74c23c8192e142a14de8748076581f680f68a9866021816d81f5ec05242a102a2df23c1005123688c7208890429104c093b040d02078816e0569202183a5d5580bca5111508f24ca7091b4537a12700ebcc0b7202d2150a0235040d0fb407b4605b904108087014a808429be81f88f6e54c3216da024c32b8120c26c716cf40d55155903dd4c346f74806abfee14de85b62008103b114fe054205458732c600c21c4600b1bf5a06d02dbc08028a6e4537a16445f8a8516053f03df9195c09061b0d26f744afc848a566b0215908d4100529cc2abf4479100c1e55c29bd8198298642c8816d816de2e6257e2b032c7b5c170a004c2a2c14fc0cae04830bfddf1bc29bd15163d8022930fff07e303fbc1d5c0f7647fda3ea81fee077407ff015a4816c85b6530d0a6e4537a14f014e40a73028b03e29118e298642c882db816de0fde4483023c87a641cb52051215081516fdb614de848a46e7236b8812484fe03d8293a45d808d2b4697a346c0d220d3e03688362a046429bd197ebda942bb0fa810a58f47614de84fe03d82dce949d237a44695a1a591a5c8d1b068f01a401a4e0d3606a381ab80d6c0d7606c581b201b3c0dab035c01aa044da40711eb207e98228101b908b85e0e177e8aea16cfacccd69d423c9e9945ff0537c29bd1ffe0796468b879a9790a3f591c7c8c970479036b80e3016926836142a5c988a7b36f30401448da209c082808da046d9004024541ba8245410050bc0854c02a70103817b627871f5f0c9704793e5ea01b8a61916de3f5a531640430ed10f1e45b7a986853f815081516114958030376d0db900ea11fe14420e686baa090420ae0b2889e211e4a616195cff9a0e5c8dae0399402f871f01cc90c6420e8db6c100512368cbf4dee8bfed2d461ac94397239790e608dae036c036d80de00dfe039b01c081cd60dbf17f18bd741114867142148a3c93d541cc91cce8dae06d981cb80e40bfee1b9c86ea46d701b701c7c07320398a18c8537af38d1516ff0e0802891b4537a2a384fe887324733a1cd11b5c0db3036e037381b640ddb0af13fec8200a246d1c7c87204391236b81b6606dc06e701bb01b6e09174246211d811de4eca0a3029ba0b84ff767f5abe76197e865e467902979193c88ee0d408b479ed50a6f8537a1781197e8622062301db81fee8d1702908ff2c31d429bd0bc08cbf462303bf91fee8d170290a97f839421ca91b5c0db3036b037582bc4114941bd1bd56c35091b4537a28ecf054164494441001123486d146d32369d1a3606900693034ac1a3e06a10233256fc119cbd21092d0d1b0d7905114e4e0cbb82f02313c0c52d01e0b74a61a0b22a77a14de8c97051f065e90be212282c8331d9aa68ff68807a1cc91cce8dae06d981bd80e40878a1dce8b761d5f0a6e479d227e91a4c10050e648dae0380814290a10883a0415a10a810ac0bb70399239991cce8dae036c036cc0e300e6f070501c701bfe3f7b1fbc0140960141a32197e867606770b4b865fa33fc19fc2daa0802891b4241012001056893e45cf8229d855429bd09680a7f025d025bc12e411494e65837591bae86ec46ed2376d1b5c06d806d9836d80db806e006e7037980df80701038c038ec1c940728073501bf80e380e6e06d9037fc1bee07341f6a82459086015e20e3e8164414dcbf404773a28dc75bc69d01ffe3f341f89afcac7e6207fc079583e7c0ff00ffb45b9a986853721d59146e39ee0bc0bf0945ef017b07e26bf2a47c5beb5920b829b97e4c8a370fa90cbf495281ff81fdc0f3314c32f6c10aec161c4200a32680a14883a1a0da20ad08ac062a0f1d283a4d57429b90f420f3a07a303d280f4c879e07830343c16e6f2e6080285e0465fafb6c0be88c9b0285214211074099602ff017f00c0005024415a272c79460c7645a5ac678108c08571f5a8172434e606715051016047dd207a103d322dcde5849c9d16e60ff603ff03fb81e66151003d821fa55a3816110228059102cf22eee0bc08cbf43110311817b40c3b18ed05e0465fa3ffc0904090614b0a140843660a0e42842265c09900c9a0d3a0fafd0c440c4607f922f7818ec863c45930c3b82f0232fd1ffe05f44338a32bc7d6c887314a387a494a3beb183ec03ed80fc48b73759f0fff03fe01d481dbc0f2b07cf83eec0ff007a447ff8a61916e60ffb5eca256dd0aec05ae28153e9e1f3a048a848da29bd197e8dce46e7a1ba11b5c06d806d9837581bfc0e37071f01cc80dc20dde038101c641cd60e170547af9d07cfa050856e8014090ce28a66049f2cc310ba0062a16dcb0ab82f0232fd19340c9b0338a17d10d04068405670b6a8537224180a2c3e2a0bc08bda07fba1fb17c7a3db944790325c7c8e3e5e46e72373d0dd48dae036c01b701bfc07020398bdf48200a1229091884821f2aa36b80dbc070113f8888a8200a1b581bfc082b441d8bf8d0e048e07436c01b701cbc0e36065d22d7c5a5429bd14fe11495803037590dd88dae06d981c041bfef7d214dc8a6f42a1029ec7c62f6e20a02be76091488ee13b1236b80dbc072e7c110a6f44790325c14ac3dc646eb21bb12d308dae06d981b781b9c0de6038081cb81bfe3e081a0d81408284c29b914debdb743a881db81fee8efe43f621f991a2e05211ef0a36b80dbc0dce037701c040e5c3dfa42a1029ec7b7484014483032b8301e848a465d211e00b40088a442b821580b688a2754b68e3a85372f7bd0dd88db306ff8f6e111e40c97065d21421195c140a0802891b48a4857757bc8848202400243c1114893e441b9b4b8245223c87b22b98a0dac0dd606ff045247b7288f2064b8f7187ba00508428122418195c048a465d21ba90db81cc612368702470321b601b660dcf06ef857750914bd1e2295091b4537229bd14ae093e4240012290dd486dc0398832e9195c05160f850a6e428c07b88537af6c00eb00782439d0345c1454baee08028a6f5ed4a10441d5c8d170290afc58200a246d14debd94468b814845d7688da046d8206c103e07685ecc02459111486de5ecb3ca586e72bfdd1b5c0e3e5e4307e943ba0f5e07ef4100512368a6f4477011e0127c8a660547a1c291c2e8dae06d981b58360c86e80415a2158aef437590dd88ddb46d7036cc0db80728039021238537229bd0b243d5d0515014580a300f8a47bb2241811e41cb51eb20122914fe054208a4a9e7952d88c6b526d0cbf46e72373d1b5c06d807358a4ade8ec246d14de8a86054502a38201e96fe4399239991cce873446d701b601b6606dc06e701bb80de20e2a038e0396c1b640ddb1ea18f478229472d60802891b4537a23b808f0090f049f220ad1766042905678a3c91634922705b5229980c6432ce08028a6f454302a38201e96fe43992399d396a8dae06d9812081b9c070106d9037fc5fc620ae1164044e102f292c1bad0b9f5c7f0671432c1e188533bcb38200a178179f204e444e3a50807a148dae036b037a858c021db0415a26cd08420c1e0ae50a6f46e701c601c76048c44b9025bc2d2aa58611e43cf910f121b591b648dae06d9837380dd8f3ce0dec86f846d7036d81bac06e908a4848c82c907d6839025354c0d41bd91bde86f846d7036cc1b6c0e3e039901ca80e6011410dfa8c768537a6f55843c35990d688d1b034801b11e5ac787815bc855e70b514ef0e6a3c9686c5a36391a36069006c301a801b4c90e225ae352e1a9a343985dfa9184663a247905df217793a8c8d1b06b324728a77b9ee896b8d845a1cc2efd153e0adb455d02aec41160bd742fb25b49c2a853bc39a8eb761f7cf2d2163cd82e0b22db5218ce0bb2032c0d0a879fa3d181e940eb70df3b1e88537a28f8192e2ae2432f215059ec41b79794236fe1d0e23491e750dae06db038f8cdf429bd09fc0bbf465f230f8187e0621705506a029d5091b42f0232fd78f48a4b052703a2c1d8c0f1607c783e981f4e3c7c42ca0ec781f2c8aaa056302ddc0ae0870e470fa36b81b660e3e0395168e9dd3895d879dc16480bc08cbf5e19a17c817cc063e032081908190c0cdb075583b98788abc5e4697aeb540d2207ee46c502ddc15540ac605df215c10b920e1e52bd0b4685372f11d0e50872a46d7036cc0dac0dd6072f8f1400f02851c0515019707ff429b92bc41149131f03ff978920a371e970a6f451fba978d470bb007afc29bd4aec36191d6e83d2d0f028ffe451f819710e5c873146d701b700dac0dd60375071f42292c032080285e05e0aa12f812fc097f03c901e60784a25761b0c83c1d1dd6bc1778333c1f5d6a83c7916ee0aaa05633c048233211605d800f0a4d4726f99079c29bd147e138a0decb3e81bdf040142f02ef710a980a9a02a701f680fc0040e020802f6c17be3c015df1aeb541f5e8b7702b821c3967d0387e67e4b6191d6e828a81dec8fc659f50ef8d75aa0faf5adca170467c8a97748ce01cc91ccc8cbb464b831a818f68dae036c032b818ac0de6037b037ac1366099a09c50466422c0de915d80340e47ab22e9d280cef0c0ad23bc010eca1ca10e528dae036c01c100e6407021de60ef34774e3b70778d20970e750401448da236811b6046e1d9607589dd3895d866141dda12163ba11dde21d381dae0feb1dd3b6d89dd30eed90ee43add12bb0ee883ba42efd197cbba71dd5231f818fe064005e302f2c0cc20cc713148f4a92bb0eb7477441e9a09b4ec761d543add12bb03ab92ff096561236bb4c1dc6a24ec1d542279113c0876567d407284394a1ca91b5c06d806d981c501c7c07320713837bddb6cedd11fd60a6e42f0228a876fa8a370517814680f4487c047b7222183bfa21731103168e87f7aebd80b843af14af10875c75aa1a8e17600f5a913c05788769a87666f86125a14dc8f4a451b07808200a246d14debb4e422481128112e3b5b074baeb5476b88a3f044304cd52baa8ba71a0737a49daa873e82f021700155405704db7a2b1c88f429b914540a37028c03ab90e8285c2431915e202df21d78200a246d11b408db02370127043b287284394a1ca91b5c06d806d981c100e64070203740ecb00eb0bb3003ae229b914540a37028c01dd10ebc85c2438b0a6f451f822180b7c5aca14dc8a6f465fa28a80a380519051701dd10ebc8ebf5494819c514ce0caa0a253ad575b90a6f5d610eb3c76208a8a1d022ec4876263add47d339ae83c4b9ae83c803fadd6ec246d14de8cbf5d780eb41171c05c803c803fac75ba36191cf703fbd1df68fca468b8164875e2bad50233211605d800f5a4635031e92bbe16320daca73646d7018c80e5031ea75bc3f5a12368a6f465fa292c149c078907d30d86473dc0ef343e4a164875ba0faa468b8eb7175aa0f9645bd2ae29c69b8e182332116075b02ec00f530c6a04f9a6f9863d434ad1a5e8d1b034883628fce4eb01d6743ef9b6a42efd197cbabc463f01900735c07fe5d628825c3c04eb0d4b68e916646c3f6e177e85e870a70bbf5d5ea17a9c61cdb51c61cea75757239ae73b50b2614710a5b02ac83a96078d2c79c2b7e04665d4c03ba97558295f0f1d091a5a0a81728177c8d86468d834f8092c8956045b024390f0888e60d4728818785ce9b5752a888605930a5b0229205be2c733a74750d31e805930a3882ac83a8d5d3a03bdd751429ba14dcba86077ba147035308b7b0fd31aa70e51227910eca1ca10e52872a5103036b80db00db3071f0379c1bde133542722877c2b14099a42ab0571904b21ca10e548dae06d9838f81bde83aa63d03a5d4695a34bd1a360691069f01b441b140bbe42ef29178735c3a5a5d238e9643f4c1199119c844c74af39ae746d32361f8f39f214df39ae020022efd4248889b040bade916f180426035022b6d0d200a9e05f70554d0c04e8060b24259572db0fcf42c90a38843b29c7d039421ca91b5c0db3071f037bc43d404e444e3a876cd074cbf5412e07801056a164851c421d9439421ca91b5c0db306f9837ec1c7c0def16020e8711a568d2f468d81a441b14228205df217793ec41df208cc88ce422c0113008008bbf44e58de916f18089b176001a81102e8eee434802118084c2c605079a554d3fc80adb44d501785d00c29bd0a400a3f65fb37a4469f2346c1abe0d8602aa22ef90b9215d7467b8e7d473e282b614deb9f103f4a2df984449d980b2428ea0b010400448d26f9473ceb1e70233256fdc6441001177e8817422701544119c8adb456fa34ad61720604068d81ac42b14100114de8bbf47ff812f012f4097b079701010101c05e405e703ccd6c320520061b83ba97384b9c3508fa2a7c0d88b1a315bf32360f1d0f1a5cbf01199119c891a444f0e58c092c8592045b0a38843b287844e3e81ca10e548dae06d9838f81bdeb1820800891a4537229bd177e865a06878847429de38551ca5a12f012f4097b079701010101c05e405e70d8641dd48a3f1cb7215d872fc0466446721160139c396d444f0e58c51bc8616030c812591c7e872042c9022d80db00db303c221bf81bec0c6a04e5865553a7434ad0d2c8d2f585c88f701a360d1e034881ac40d600d8a02b102ef90bbc8adb4fb105548ef48f1a82c90a38843b287284395236b81b660e3e06df037bdc5942469197c8d3e469fa1a85681c8d1b068f0349809580d5706c3034a81abc0da705df2e53c0cd49664033a04ea865f2175819f60cfa3b7d040045dfa32f971a60a2a1c70a31f818fe064005e301984198e38e343080e4ac08cc88ce5bd22226c1a7c8d3f440ba346c1a3c0426022d021281b0c0d7e0361016b05292177a080084014537234ad0d2c8d2f468d834780d220d3e035501ac41aec0d4a03560365c1b140bbe42ef229cc0a380a2f028d01e011f0e8f735c808205d082c390607e7ade4d172e0fdb597ba26ac605020ae1234855105cd02b6d40b0125a0800891a442301008131638f152da06b0117340fdb44e52125965ee88b312d80266d4ad424691ffe0fcf4313095e4092c84aa094e01648120c28e214930a5b038fa9d524248b8c9196f28f51c2d2849115bea2c84697234bd1a3606900348836780da00d8a1c6805de85dfa2f2c0bc2e29a14dc8bbf465f22f5d6ad80bf31c308cb7890106d08213022c815b684964d7e27008537a342c15140d170807a847429de07324733a36b81b6606de037b036c80e4028de1c2a82efd71248bcb05e701784714c32fd4e3e8139143c4133550edb860853722efd197c8611109222b7968da06964697234bd0c0c0d1e034801a440d9c06d006c5032dd177c8ce73a610401453722efd0bc0b87e4e3e8cbf5412e0780077502f5d70b48bea0423017d10888883a027121358145e1de208008a6e45dfa32f909c8a1e2099aa876c341c38605c2ea203817aea8f5109222b7d4590b56c0697234bd17e60d1b034801a441b3c06d006c5032dd0bbc867c2b830a6e47c5228ac7bb429b970b48a2f1e1d040045dfa205d17aea8f5486d0d8b4e690d8e8537a2efd197c8fff05e7817a40c3c0c3e061f818840ea00edb03ca01f380fb807f103fc23fcc0bc40bca0331019906c32373903bf2dda909b40a3f1bc88e0a5201e87324733a36b81b6606f606d901c8038fa28de16300ddcc7adc100114dc8fff1bf78e0211a5686964697234bd1a360d1e034801a441a340d3e035601ad00d940d8a040ba94141f96b7c31bc9a343c1fec861402c9030dc15bea5a305530fd785bd308282332233908b0089e048d229b96fe20496445b03d6d18d409ce1bd2257203c829cd447e5a36b81a1e0592039403fd9186e31ea0800960e0d410400453722118080437e3468783fd9186e0a6f5bcb2150816fcbffe14dca11d0a77827386ee60f5b5bd0a346c1a7c0d9e1bd221a591a5c8d2f468f01a400d220d4a035601b000da00d8a05df217790b9237c31be22114013ae89d64294098b9be10fcb8b0b8a6e8200a2469092c85ce425502eac18d405921471071f41056b7af4308030dc15be8ff642cd032dd6f10329a1236a96c063d24524127c87295105a229c11d606d80527958e848d223396f1853fa1a5622c84233257200c20045807e5a31a80b241e4149838c7a87fb230dc16fcc06a1234a5d4092d0a6f5bb983d6d0a6437880f8304004233223391164baf214dc8fff029e029cc14560a2f0a778ddf50c2886c94a7686ca82002849115be8696468f035280d5809d74275210604c5c29b949d22ec04695a1a591a360d1e108121ab0b0bc246d14dc8a6f47a3227e84e4e8610120babc851a2e05210390236cc0dd81510108e853bc42488ade4695a1a591a5e8d1b068f01a440d8206ac06c50177914e6051603e0add0c39968a660299024f91eb6893f42050400448da29bd441c2506040ba3dbd4b588a57392b24e9453304004537a2efd197c8fff04fb02a2c0a8c0a7e02a082a1c6e3485e802f4830f8187e06210667819a00ff089ff027f03d191eb6a4e9127c0bb01102e8d2b44598346d3d1c29bd1ffe371144bb81e280f18079644ff895d8783c29bd6cc089ff027f0dbe86e12852207cdb6f69b6a0cfc82a2036ff439e01d680f120790079383cbdb684db604aec0f4707a583cedb6b432f90cd20f1f03ec35f0848d229b9197cb6e345230291c0a48078807c58247809220cc6066501ea11e74a2c35147014f0685e8b026da833f20a880db6d0e78075a03c803cbdb66cdb606daea5761e9725760f45257603ae01cf9b66c1001177e854902a526a085372cfc80a78040045dfadb090978097a078329a6d0c2009ba46a7a53b43544da654aec0776479b2b9a91a568d2f468d81a441a7c06d106c502df8177c85de523207d881e7e87a042c90da8c5e4224b10910a1cb91cbc8dae036c01cc80e6c0e6b2c570cbf471f238fd0e408dae036c036cc1cd40e6e0733b00b9077a95d814dc8f3643d32b9a929de1cd4028d028bc1a568d2f479ba1e711a36069104830362c1b141ce1147a82ef90bbc8f3f5a3682b7d15bc85c905d3816480f408a9e02ae02de811e4048a4e5a837391b9e86e84374a36b80db00db306db038dc1c7c0736038c839ac0e540e4b05b5258ad16968cb2064d8c3b8537229bd1ffe0ffa075303b7c1e560f9f03e803eec0fbc0fe607f383fc81dfea57603d2227ec1ebca4e91760254401a568d2e4697a53bc1a36069003488362c0da00d8a05df217790b921f6205d383f6916f4362107fda146851ea0a2f07b922b7d15bc8f86447902a780ab809060245237391b9e8dae036c038dc0e320b6a45a5a327c0c8832de6c3c361a4a731c7d82f021380185c061a30210b7e602f0fff04858d8241f3e0fbb07f32a308272285304e3c2efd48c20a9f0e61a2b6d17d6cd7a1a7c06d1487135f91afe8d80c54608fb707dfb5ea829103e6c0fa4d79a1e2c0f2a079935e683c881f300fe00fea6b670a6f465f227d813fe35ef433483c7c0fb00fdf12bb07a19af6a54419b5c29b967ec8a361e7535e6429103e380f98a8c208028a6e4537a1781197eb5b344bb812f812fc04c003c501e300f22079203ca0d7016ac28a2a028c828b8146c051c030801e191e1e8f0743cd213890dec86f846d7036d80e0807320398032b851f0b41a0a2335b71e3d06f6437c236b81b6c07320398032fd0b7844ea6a9a079a4537228a99d7c246914dc8a6f465f2d5bd170c0b8a05c583a6c1dac0f1f03ec03ecc1fbe242346c32361d0d888d8a468d834780d200691068d0362c1af606ce035a034bc2a20358603f5228a814ec0a2e051b014701efe87a147f7230dc1a2e32bb44d38bb003d6429b914deb439430808e5451ea07a147f7214801a2e357403f221464145c07b647bfa32b80b24cff214dc8bbf5283a84b50a32d53a6a8a8f9707d92a30820022efd6a983551456fa2b790d200abe055f8347c1b1c90c608008a6e5a0a814f025ae352e056fa2b7968728aa606c5a205d1a36084e06c307e6848741a800d880da64b090beb4c8d051c14dd0d66435a2346c0d200d3e036881b112c241001177eb53942a4815281f160fb6056da35991a3606d10ac2336b9a9621d8951842ef90bbc85d668390d8b46c72346c0d200d8606d32bbc868fa40412c64246914dc8cbe551822918148e0524074501e200f8c0f9a048f01244198c0cca029e029b914de8bbf47ff828a814ec05190517028d80a380f77479d21f511a2e0c371a330d3d90aec344b46c32361d0d888d1b068f01a400d780d8b06bd81ad00d9424795a7ba1728153e0adb43020d06430a4ce243e541f2169d407ca5a1881ea15d8086964697a34780d2206c006c520c6820022efd6980869c469da1a791a360690034881a500d4c06ae03608362c0d980d2e0362035a86872846645df217796996840202130116815b685d842a902cc8428a96a608008bbf47ff8205d154c0adb430202c1c40ac89a6062f89e782002d1ec68dab4b3468d834ac0d480d5706cb01199119cb43e42132ebc82002349c1a6c06b606bb01af80d820d8b02ba0d24d692c8d2e4697a1a400d220d8a02ef2d274102e847e4553016a456dc1001177e884e0425023e82aa6b41d0bb1040042332d1b84674100114de890e42390205d690a05de46c521a441a5e0466445981ea1139cd1d2177ea5ac056da154816660bd74603830280b582e8708510a6f435a21a401a5c09ce176001ea10b2421d944d3814c818d427290e51084a5d7904005a1ca2b7d1b168aa6068d88b2040bc34690d1c8d1b068f034ac0d3806a406ab835981afe0d8606cb034a81a6e0d4e06af03668177c85de5a258173968900adf456f22cd845901f0e121d0576108f8ce8c3e541001177e8fff02e721199687c8604058381098134c99861ffe0adb5280015481316998a08008bbf456fa2b79154c0552040ba15805ebc3ddd134ecaee1a34868e4349288e81a360d1e0693035981b0c06c206c782b7d0bbc8550121985d8859509ffd46f413582fa4301882b42eb8aebca4dc200c192507842fac0bec1cc359ff859c834e234ed1a360690036881b102b087e721a7c86a1468d834981b0c0da70ac205de93ae05f482f0217f813b6315e13540c66027126c0108e42ae9045c1bd92b5437be43b2b3ea0394219711b5c06493c31153505372cc2914f4825e14dc8f1703ee03cf913f495da197e867145cf295083972397d1b5c0db3039901ca94a2416f023382977432f231ed0e5c862906d7032fd1c6e07320d6b0671872f259e828542efd197cb3cb42f501998199c0ea703b801e011f9e8b1f414704004537228a814ec0a7205398ced90a44074403b081e241f1c07cc03e701f251de68b1f198e8a77910dc0867102f0401453721781674684be04bf03bad0a320a2e051b01e191e0e8c97061b813890df097f906db01cc147c4cd740b220400448d2c7dc67380ef2660f0a6e428c828b8146c3393439c01d881d940ed6412f338b18d28ce390a9007c6412f3389474503a3d04bc24690928b1220800891a465f2cd9842108c3719b5882650a48078803e423ddd0f649ac0595da5721192e04c104cd8269c13560d2b587001ea11a3604e4468d01ab865fea14413cd040045dfa15240a940f8b2a812bd70dd2a1e71192e334e42de032b8601ebc860c082f5e66503356458f81f200fc80fab03a4a0ad99a9a1d3066623bea66523316664f0a6f461b81481809c10050bc0b33c42a6015380f688a2a064b82c9c0b78065e48ce01cb91cbc8dae036c01cc80e32a5c614deabd713150f37868d81a401a7c06d1036224648f190bd782a803128579c10010ed20f1f03ec0908d1b0c886e0433995784390e7384390eaf8200221c80efc0780077501de81dee843604330205d1a348d1f468d81a401b0c06a006d3246484390ef283ec3306874f0246914dc892a075381d590e928d0f3bd30a6f4297161a83d081e781d6ea77a1df4c7b20ed20f1f07ef81fd01fdca4234f1187e48ff104018ef4a0ad87738a8c03c1424690924076c0ee30766997a21cc95212399e12368a6f465facb1138fa843c043f81b591b5e8db2436d236dd1b5c06d806d9836d80db806e0037701bd80e140728070501bb00e00072208a48cb3514f60a670533019c5127c85d00477012a5659c1881115d062a60650a6f4547acb1912368a6f452b8410d4a341404120c1442138e86f6437c236b81b6c0dd603748452416f4603e0802891a4537229bd0bc08cbe591b0ca49148c052418b8a1cc91ccc8e6746d701b601b6606f6039401cb81c140db206ff81c80138e84e24260820e86180082b4280810a8144c8510432b014c80be887a842ff027dc62a431ee14dc8a6f591b8c67063c231d9593a2c9200e980769078f81f6048468d8646c5213f01a360691068d034bc5d80046643d6211600a641e2f5044016f0641a0dae61410400448d2c95108140816046b0235c0ed80770040383abd121c869c469d21a791a360d1e03488362c0d600d6a191b82efd633831d945f50c8d517ae857602aa02b6d0c082b7e08008bbf591b8c67063b2b24b42a4815280e8c550664742c481518323c8537a32fd131e06280271237bd1b66072a063b231a818ce1b5a4141323542de2c4d853723a9c54721e020b78651e0b82c0620802891b465fac83c138e86f646f7237bd0df08dae036c036cc1b6c06d606dd837581c8c0e6b070b81ca80e60065c432f232a80ce28c4e063b231ed161e058a188e018050994082b442fa2878120e28ec127d31a218fdb1fa8200a16f0359a8cae0a7301cb90e608dae06db037f80e0806f80271220e80992082b4280810a8513417057f8410011234b1f1446b0235c1d5e87664487254d0ae4429b963d8b1ed4753aa3996242a3083bf01e001ce60ef74ae4234ad1a5e8d1b0348834f80da2a5ca0b6c301802dd01df80f000e73075783be96684178163a009c7437b21be11b5c0db6071f01cc185ecc5640802891b4537a1781197e86d606eb037f80e080e3e0723877d00be88656147c239790e6086d806db01b841bbc0e6b037c013891074082b442b810a8183e9e554513218c414f60a7f0533014051416067156e9024f9098c05d02c3124234d0787e483482a37820022efd0a9407d82a910a6f42991c998200a29bd197e8c970324019280ce28caa0533878b51b5c06de06f301bd80e14072e04e3a138919769b94041d017041334b17d0415a11112030a9634467882d513b62a3e080285e0442b810a8144e8e0a4705a1b601b6c0e3f039206a14873c246914de8cbe465fa29180a483161464b819200ce28caa0533878b51b5c072e02de0cbb98ae0271d0df08db6039831578dca0af5c62ac8dae0397032b832e41b581c7c1c7d18a80ef282c906b003e441781197eb0f202fa21928627c8e5f4398236cc1b6c072a037c0271d09c484c902ff0c408206e31da14dc8cbf4900a197161a60caa0338a3138622409c7437b237b91bde8dae036c036cc0dac0dbb06eb039181cd6072a0f04231d90b240c6a02c502c3c0f9087a844fb8c4700c0284c135810401448da29bd0b42055a067b220ad0a5c085f4483893e8200a29bd620404e2437b237b91b5c06d80723039ac0c0285a10ff2233d908540a7b360d04014537229bd098204ca027e06b000f90859205cf078212a66a8f14394210a814f66c1e14dc8656187601971192e05190f650401439721cc11b5c0db6036b0391c0df020f244e3a13890ad0a56e080286f646f721be11b5c06d806db01b580e0407300415a197108f46e0e14de85e0465fa19796180065c4271232a80cac0dee4338a17d10db0052c0627039181cd6060142d0965f82f02325c099216bc0cb90a6f44d3814c827c434ad1a5e8d1b0348834f80da20d8a4b0920880910a1cc11b6c06f81854a10c17e2c22b811e612a609c889c750f10876c14dc85ba0777a28ac3bc416e83be417810dec072e02722197919768bff223f090b05b782dcc611a8a6f468b8403d1fbc8e674b7f236cc1b6471f614deb02f42bb0c2101fbcaff017fb8bfa10a84bffe6030307e43912535d0db80db738fb30274537a71f50878087f036b236bd1b6486da46d701b601b660db606e701c041c1c070a039301ca00de20e6e03760399c0e001149182083dd960aeb06018248a8f8537a32fd14f60a5a052d8a5850ce28bb30633b0198537229bd60920a8f580ea2418091488ee14b0aa63017660967463b2162863dc29b914de8a2b07c52241814cc048a447729618537a178111e41b794245229ec120c0502050721421098c04c9064d017d118ae82d618eca0bf43191018981603f1d589a3f7a604e9c7d57f801fa50b2489e214dc94d70cbc86c8841429b1c10f10271d1eeca1db05158f8a821b0219840bcbfc180bc56dcd894bfc15604bfdd7f4471f522d2399e0b82ab020b782ae24a732c5a85952728871f26e9865d45bd8910c2df8d6acb7497af432b8513c2df838f66b561954144614de872e472fa36b81b660dd6070b9cc48537a29fc22929ccb2d4705e0432f232ed192c447e1b9c86ea46d701b701c7c0732039892988e3ea1b591b648db746d7036cc0db8072837c5126f048ba12082504129625310401420e020e809148a0e448305028537a23c814ae2fd15790a38f90e408dae06d9837380e1406ec36f3091b4b7b050e02d46114a09150a6f4e658bc84244296a3072fa4524daac100514dc8a6f45b7816e85e40881a040f03a5d0e74af73426d0be595e428e3e471fa1c810e428dae036c036cc1b6c06de06e701c040e14072e07050399c0e002f9b17bea15080974088a0c4a2325c11e405084da28502865702418289429bd14f60a7f17490b931731429b914de96f60910a65e52870072e472fa1cc11b5c0db306db037f80e080e1706df8222909742f7d453d8625111e4167f424521430281429b914de8a8f57bc01458743432b8120c0512424522828280c1cf9186e16f60910a65e5496214380397239791b5c06d806ff01c101c6e0e47039901cd80e040e6b179d8bd717a8c19c50ca8a51e14de8cae0483014494afc850144dd8325c11e4050a42a1048a8537229bd0bc08cbf474321408145607414479059fd52eca92902a1026ec099206714245217d10ca806310adba16c060fc29b914de8a7b053f8bc9114de85e0465fa32b8120c0a670245219c511e4064802808289909ac05f44627031d919ec8b3f25490e864281059fccac454082f04baed1df487ea578d8bc5c3d0c30dc2dec14e60b51ac4f8537229bd09b42f08028c014580f6c8f7f464b832b8120c2ee6465d229fc14ccbb260bc0aeee4617830a80be88e3e471fa1c810e4494d746d701b601b6606dc06e701bb80e140e6a06f581bf81cdc06ec06fb0399c1b6e11495c9316f60910a65e54962072e46d701cc8589ab386195c0906176aa1cb91cbe873146d7036cc0db80dd606ff01c101c2e06ea08a48144936f214060bc08cba465da1928185405f4471fa535d0db00deb0705078c0513c246d0e5c873146d701b701bac06ea049f223b824541001119c846644598226c40bc178159a02e054617830a80be88e3e471fa1c810e42872246d701b601b660db6036e037380ddc0701038501cb00e5c0e6a0378837ac0dfc0e0a0384838a80e380e6e0376037d80e240e670380038bc1b6e2e2c57430ba303bb429bd197e8a670657019c50c9032ea14dc9ba5428b0325c56c01de208b4176214de91490a6bab9243c602e75453d86de40a022e7b5711ae62853726de40a020f375711828ac3ce429b914de8a8f5726014045cd00f37451581e71195c0906144d0466445b159d848dab984127c88ee0245224185c9c29ba0802891b4537a32fd14d6048004b3012c80ce2848a43240b74808f00aeb0415a215c245e86380635858c828b014603d8c325c11e4276d1975091b4537a32fd5c7c0a8f4535014d00ce2893e42e8023b9703c100514de8a7b0db1820ad0838048a448da29bd197eadcc0240024181396093e44d9014b8426e19c614dc87a043be22cbc22921ad557112b7700a303dae120c9d0e08028a6f465fa2a3d5c142e100415a10701074048a4240024180a6c8502066b01950141c0c9e1975040142410215c16cc85b4465728e88537229bd0a64b39e08029b6e09530a6f465fab7791c7c8e3f439021c85438c8dae036c036cc1b6c070a039401cb00e5c0709038e01bb01cce0e2f032f232ed2dec077c459784524359a0654065706ba8193c8cf2067782a3d18ec8c6a029b21200951cb3582d46b6c612368a6f465fa29ec14ae052c16dba24f90ce2848025510b9e03242132848da29bd14d60a67370d091b4537a32fd5b828a7b0535014d00ce2893e4324018a8b0d4246d14de8cbf4547a296814b6093e4dd086718d76811e85a5c246d14de8cbf4547a295c0a5878a614dc858116268b6400ef88eea03bd03bdd0eec998a0910a1cb91b5c09fa03990b24018ec8624022808489384896090695a1a595a3824e9068d834780d5c06b606c581ae015d4b36214dc914912588b4b555c492214a1c065e50e5c8e5e472fa36b80db00db306ff01cc80e040e171670869d05ada2d7716b9a3c190a303c2e08008bbf42a482a5892ecb5c45adc3cfe14dcad6e028c0f6a969bad678537a325c36f288f2132c829ecd72c29b9177e8cbe4233234ad0d2c8d2e468d834780d200d1a035701ad81b1606d1035c01aa015d42d44079b2114059b0862406258312818ec866a45eba18b0161e05880298827ad4d9604d10f390a6e45dfa89b45a6a8450166c229c814e60c4a114ca2f5d09d0099f13752d1c079b229b938488624063b22c3c0b1026cb028b0f4f87d701e810f1c0fc74537227e85a440c7b463d218900c58ab4259f4ad13094c249bd59c20f5754b9a34ad0d2c8d1b068f034f80d6c06b805752c678200a17810e648e664733a36b80db00db306e701cb80e380e2e0d6aa197919768b2f0655817d117f40c76463504a8d1eae842a10d816d58537211991a568696468d834781a3406ae035b0362c0da206b805750b3990e648dae0397032ed195c05161efd12984937a114059c00f5746352424966c2189018ec862c058781620206826cb1efd057a4b2f2c9d836b236c91b5c0db303970399c94c430dc0b022c4d09700b3190e4096f606d981df10dd8b15a2d462cc31661077c88a4ac54848d229b933141221562781cb91dd4077a077ba36b81bf607321648031d90c482b164e4a03bb913ee29734695a1a591a360d1e068d034f80d5c06b606c581b440d700aea163388e94092c8530022801001177e8cbe4579a15e90aa2055002e60205d17ae866a42690316c4f5c29b9177e85e0465f232fd0c580c670635018c80ce28eee42fa219c813ee297345f5034ad0d2c8d2e468d834780d200d1a069f01ab80d6c0d8b036401b440d7006b4057502f5d0cd485311633827ad18140c0f060705d402b7424692daa88b602a881138092c8b9a15e5040142f02271d09c889aa026a158695e92b27832f232ed0c1c576222921c7d30351c7d0d6aa49bc1b9c928349571c7d08a4997682c90876555c421c61258877c82002246908100409044581118111c088f0224024a81d1c0e9e04058123809202bd0461b8b0b90b6c0b6f02dd03a591ce694e60b7b071f4b49c2efd197c9a7415fb81d2511948d2b434b234b91a5e8d1b068f01a400d220d36035881b440d5806c0069d81ad01b14158405df217795810abbc05cb019a90b240baa12ca839cd2a708b36056da2b7d0c08158a197c85ce4675019d109dc31580802891b42c909edc43b2abd61446289e011540454049f25691469432f90aec08ca4695a34bd1a360691035701b441b141584108f82ef90bbc8e9642e6019a919f60cfa04f5016f023380e7e4a7305bd818d41221463b21cb9562c8dae06fd9c938593a90382c90a2311154045451390b2a13ffa9438537239ed57528b6f15e5027e95e0c1728153e0af246b7a1ae11a360d1e06c58359d13a4ad5c2b082bb811950adf42a92433865f22ef90bbc8b96257f0a6e47ff81a591a5ea222468f01a440aa406ac06cb83628177c8b960313029cd09dc3a590b780a6e42f02ad51185e0c2a02fa238f90e408dae06d981c600e50072e07338adc513f42b570ac201604570a0a6e4465a34bd44448a36028c01a44153c0e7343a023628192e08f215718bbe865f232fd16dc08cb4695a34bd1a36069103608362856ec0671467b819a90bb0445614dc8648065d232b80a2c1d0a0e9285920e4d0232d1a568696468d834780d5c06d103560ad7d0c5820dd463506b910c900cae19750a6e465f218f14e9c8624067b819a90a5484ee0da28d1b069588ca9571253980b240a6e43a4a54d41ce6997944fd0232d1a568696468d834780d5c0d8b036881ae014dc8bbf465f266282dec12214397236b81bf62b2c063b218903926057a4579a39f90b980550033522f5d0a620c5b13d5062c02c4031a8161e26cb35c91df41592231b958b41005226e16a90c87a31d90e5ca9e546d701cc8357684ca0d33882b879d210e8779410050bc08cbf557e8ab991b5c0e3e0c87a39790e6086d806db0379c0e320e4e037c0139143c405fe062ba26690c900cf3041f810845a5c1005197e9a440315032ed321e8e3e471fa1c811b5c06d806d981bd8337a8e2a03890399c138e885e042d02bac0ce286811637072e153d2192032f417245a5ca64c555eaad545372662818f68c7a555ea36b80e5c065e464b814607b74246d197ea157452501498b43429b908a021224695a1a591a360d1e035701ab014e40a730e66a13b1130c09b60b6a89eb848599798cbca66a8bfa417811c6e0e3e0910a39790db0071915592178117f40bfb33f705f4460b81830b45c246d14dc8cbf553aa2e180b8c05c8074d01da81f2e0fb2033601e8912dc2a9c42180a6cc33142a9154fd2a9654d9a71f41df685ba0a8820a58537213f05504aa9142c8aa778200a662818f68c7a46278a7951c7c8dae037b038980e5c04e44d38220f8156415fa1f948590153b8662818f6aa7a46d7038f8cebc17810dec0726339f1c7d14ef0efb9517210c0533a9c7d0a270a95012348a6e465f2a97c546c85220523014904502214803e4231ed09f804501091218910bec1001123488d6046b81d841d5ea28102dd01d99121c953442450400448d229b90810044604470223c08900744040308a044290059103a4a31ed119484fc031201a591a3c0d4a035601ae0427689d6429406bec4c5c13f00a78840e0d94185242ae8f8e03e603bcd0b2205ba0a882097822e17ea90aba100114dc852203a201d840f120f8e03e601f381f4c0f3b44b70a6890b2229b30294013f033140c7b463d218900c5829fe421b02198102e8d1a468fa346c0d200d5706ab0a8190dec86f846d7036d81c7c0730230709c742722266c098204ec427522278422a272a080285e054ee01f25189e29de0779aa7951c7c8e3f46d701b601b9c06f60397037ac138e84e4465da69c11834083f020606d21143e63a60bc0918342fa21cc118340db6037c09c782dd05441081c1140399aa1225274834ad0d2c8d2f468d834780d220d27069f0362c0da206ac06c50a72448c885ba1de704004200a2efd399a84ec426081310131404e4440ba5b5417ae86f84423013480ac0042846db020ad08f806e9023c1b4882f0269100cbc8cbb54caa38f91b5c06f603940271d09c88c7b463d23068131c0c560d33901894ce03d99192e21e24d5b865e879da157871f287191b5c0f66439717eb8210820fc5a3c86dd2b70572a0dac8db746d701b700e50072e039116bf89bd0cbf8200a246d08dc07584b3f875e82c8a576848da32fd0b8c0b8f07b72325d2bec1781197e862203e1218e9195c072a52d88cbb88ce0c7a864b819792cf614260b206a521b149192197e8c7b463d26e0081bc1b70383437590dd88ddb46d7036cc0db80728039001cd0f04436c937c677ca0802916c12370b7735530b1f4acd043441a704381dd7083a1057091a453723ffc1a7c06ae03660125918be842e0910850c0a110cbf54a2219c50e528629036c0389c57dc24690958176218ce71fa09c485040a2121c8197f21f00efa0a4ed1b5c0dc70394087dd367856421bac073210fba832cac8420e8266437591bae86ec46d701b601b660728073701c802c4218f2260e18f214de86294f150a6f429601924284437390dd08dae06d9838f80e64072a146f1e088200a11d80a108a0e4244272e509900b9f0415a12a508589e2214de91490e65a6b5514ae0b5a05ad82c69091088ef51b90dae06d981bd81b641c7d138f28de43d5281e14060a3783c1087324f12a815848da29bd151e8512452b90438537a345c186e1972177e8c2603088bd7824210c182f02a0110be8872945ff96568537a6a04d6bc38995042389e12368cbf43420259829b4246d129622ae1b6e950f436e01c880bc0861650010401448da1c810e448db3036e01bb01b6e082b4230093e8200a246d14de85e0465fa1ca10e528e5646d701b601b6c06d606dd837581be60714071f01cc81bf4070c0415a24f909cc100f145a218c818ce05f44338a263cd5b4100514de8cbf54552150814f60a5b0338a9d4d176c836612368a6f42f0213b9131e157602fa215a01634896604af012c4151e89bf10bf0401448da29bd18d4288e4394236b80dac0dd606fd820ad127c8460026a1bd6863ba1858f234a1fc501ea804431e231ed1b5c07204635018640df80db3106ea37d911e4100514de85e0465fa1ca10e528dae036c01b581bac0df306fd81c501c7c0732039b037781bf40e1b0713839ac505628391424231a850a804f044c70263c2aec082b42fa27f9d09f48616029f029a841c6067142c0233d941c885a2156f091b4537a32fd14f60a5a052d824f90ce2a75345db034290b622c6a080285e0465fa13984f2c96fb04ef219c5131c098f063382ed8105685f442b40b1a8200aa0cc09cc279644ef21180d81c100512368a6f4230811881056893e44c727898200a29bd14fe054204efa13c109cc898e0abb031a8f27c36b80db00729501f0e3e439021c891b5c0db3036e0371c0dd80db7500b0e67439a236cc0db80db206eda805871f01cc8201ea0120e508e5746d701b700dac0dd606e5077d1100417810c788c7b4304818642fa438f90e40872246d7036cc0db80dc70376036dc3be887de084293ee14dea76f197f0649141f083a0a15091b4537a17814e9227b3048da29bd0bc08cbf50eca850c0e5087294395236b80db00db3071f039ac1cbe05f4464b0197119540671429609d6041a42a3e14de85e043148313c41ba27c613b3217d114ce0caa071fa732d0db00e6e4f530a6f465fa30a80cac21d94394239591b5c0db6039901cd80e180671453389ea4547c37594e788dae061521e08617817d14eaa8e3e4296036b8151e8e6a053309d6049f4246d14de8a7b052b83429176c24fa08008d1a03570205d133c13d21bac8ddb46d701b700e500e6a039a08288f064246d14de87284394a36b80db00dd606f9837e8127c84e6052d09df829620a2852d04f0857b858c8479029bd1a2e0c9702e082d290e308719438d238d91b5c06d806db01b701bfc0dcf072f01bd01c0e048a465d213300a12850e0a05068a034406718537a2a3d0a108a1a0a05062c0635027a873f41781197e8c4f03149b72848da37581bfc0704049f21405060432fd0ce28c9e0653865c8314819240ba233da41ba842a22921222197e86f003990259d176c19c60bc08cbf42fa2842936ac1c820e14870c46d7036d81c7c0e564e590deb0705078c0288411a108d2845e0229082b86eb21bb11b5c0db3039401c81396417810dac8db746d701b700e50072202fa230bc189e31ee0bc0a1d9461785f486d7211c913c23188537a9c711a2e2722495287fe920b829b9146e07e2077383ccd2bb4100112348a6e535421028102c046a046b011b01ce4076103b501db00ee0077102030247c2a6a0eaf429e26fd8537228a8146e26ad1dcf211f42e502a7c2198361e1a560d860f9f08ce937d84a94773c29b914de8bbf429089ab90b300a720539814581d7ca6db46138154844440adf4233235991ace8d6b468d834781a4c06aa0356035ec0d52059e44c382fbc09d489ba427909ca936301779174e0b7e0657024181976872e46d701c581c6e0b2f16cf0bbf465f288c0175484da16fc0cae048302da9374e32ee177e8d864362236291a360690034881a500d5c0d8b035401ad01a5e226d05eba90cc119c8466456f222e9181e0c0b04f3a273c4dd43b3d14dc8516028c03af94cb23aee08008bbf534da15240a9407d807db03ef815b68d66468d81b442b0853be0800891a4537229bd177ea642425e025ec0e78075a03c483c7c0f200f26079383cb81e5e040402f2099110cb40a2a029e029cc0a2c0a36028c03c391dd48f0b532c81e394cc00f1a5335236191b148d1b0348834f81a5e08ce423322278092ca66b445b013f83c2416492cac3ffc177c85de45cb07d891a360d5706cb018982754317cedf4847d4ca48d874dea03478398686ce4c8d05c1448d0dae036e037580dd411490483048a908fa1728153e0d8746c5234780d22069906bd834bc167c95bf08e90cbe46730c8b8537228dc799c98f10c7c0fea07f9a48f8537a148432e42efd197ca58e463f031fc0c800666075501dc81f4c0feb03fd02f1817960661066385440420698a6147c89ce08008a6e43c0228a80a2c0a37028c03e1d0ffc8f7352fd22118080404004a77897fc4b88a60a05df2361d1b148d1e034881ac01af60d2f0adf8233908cca598021325aa8200a1724172e0fdb42e085398192e215b4415a6fe54af672620954129c05bf032b8120c890e0800891a52f3a96d029de1cd4040ba2a984b3c25ed12ea012594b4434fa1b0e8d8a468f01a441af60d2f4b3f04004200a3f6d0b8214e6064b823c837f2872e4398a36b80db81cd406eb01ba8102e9149020b05b0024542469177c85de45d582eb8095804664695a1a591a360d1e035881b000ac405ce45530adb820022469092c8d3e469fa57f51a360d1e022d0109810940d8606bf01b080b5805d80bbd211f4950a50783000ab686d98e5f82af02eb815b69e2a0bb90abf02af05d882aa0adb8200234680d7c0817447d02afc2d6493e4537c346c1a560d7a12c888ce844d02e5c11ce08ce459d24a7834b42469094404a016770b7e10e3092c444fa564208008aa60417859e9253095852bb434691a3e8d1b0348036181b4c0bbe522f05de85df2177912348cbe45d502eaca8ec52c8f2ac19790b488e5e436c0719848d21288128c13b20800a40912b3a8e5448468d864362236291a3606900348834680d680d2f11628817924684009242a8e5448468d864f10a4798537a2efd197c861e061f030fc0c400621066781d401db607ce03f88940d4aa084fe124d0f5b8200294144a8a8d86468d834681a7c0817448d259114a586c0a0800891a45372947d254a0ff64b6a83d6d4a54252c024b234f91a7e8d1b068f034ac1acc0d2a0dbd8233911748426056da2bbc0a782efa474a889f2123091a4256017710b940c6a07eba31e92a6a0a2a03bf217050a44905d14dc84664695a1a591a360d1e035c08e9442040f5b4635031e90e50872a46d7036cc1c7c0732072f89424146c1dfa14de852149570a9f447704c23937044e0848a40c87e5a93e127a431a8af0c10011a560d6604672106056dc17810c002ade0a428be6130c089b0467259644eb4100114dea4e0427f03d6d49d2081744cf022cc09e89a8608cd091a468d2347d1a360690069581a80119c94ff08cd0a6e520b2100114dc8a6f52670205d1a348d1b06ab854d439a8877e429d0148409d49a8c45bf21c5848da29b914de8a2a053901458146c0518114901f050efc8f6f47ada14c818d40c7a4394239591b5c0db606eb037cc1bf6070c08a482a3d14ac0a5704e59be9839421ca91b5c0db303990397c16fc4a62123488ce423322269106429bd177e8cbe5244890bd09fc2495461f01880199e0f5b5098a6a512ca896d5445b01544dcf4923d48468d8a42c901a4444bc1f920800a40911ea8205d1a3ea45f423b061e03f8092140b241f9a48c2226d123c891fd1a7ca47c489124645237a1b450aa20d1b06b30adf85dfa36190d888d1b0348034680d681e32056fa15405ebc100148c886d146d32346c0d200d4f06af835981a3e245c102f091a465f25610e5143639395686903579091a49658cbe82002246914dc8bbf465f22b7d15bc85600427826e90a780bf602ef22ef917ae8d8e4e5581a400aa88da62597040045dfa34f90d408d1b03480353c1acc0d1f06c70205d44da0adf456f21580109e8d2e2b082435177d0aa715bf15840a9085de85dfa89b513742f5d154e205e483e8d1a468fa346c0d200d2b06c3036984846211d51d195848e390c76848d232f9170e05c40bb90400453729054482e2409040ba8f55146e3fba14dc8a371fed065a11ed290254820240a119d0696468f01ae04262844e02a8a08f8227213191fea8e5444da8d8b46c72346c0d200d860350036982b081fe9177d0400448d232f947dc8b8702e2017710d888d8a434801a440d680d2f056fa10604674100114dc8bbf429e0849129de0d2b46972888915bc8d1b034802a9c106c0d8b035402f5d181e26ea1a569a9141590400440ba8f410f9807ce11d088b211a360d8b0368a35785dfa32f9471ca39511d0a30f80c40062111d1a34ad0d2c8d2e4697a346c1a3c069003488349c1a7c06ac035c01ad01b1423b4456b016481f968450411f0adb42c9024691f96a3a5024b222c81234951005df2177915de09570214226dc4eb4227c173415ea0b2421221f97091a5136a362d1b1c9bb5468d81a401a560d8606d3023392b08793212348cbe45c3817101fbe05dc508b226d820022469197ca2c8468d81ab81b1606d102c908de846ae8b8702e201f910bb886c44b2221a40084c06b415bd0400453722efd197c8c3e061f81884199e0750076d81fc41f96a359056fa2b79153e0426042783f5d09e805bc07ada31a814540516051b05bd8233807c143bf25a4d18ec994738f10a6e429e14ef820022efd2b0821244a77834b944448ade43480213c0ac006a805eba2fd84dd4246914dc8a6f465f224ac0a440a460523814901d14076003b101e201f160f9707cd03e6c0fa207d2048f01244198c0cca113aa15d81454053c028b028dc146c051807bba1f511de487b2468b889240b240591116008b0c45f207ca5186289b51b168d1b06ab8365914f429bd09741c7b1096077d42b208e3e4390236b81b660dc7037621f7820028c18102e8aa611110226c4674100108042292116421ea11a3606c106c581b200d9822f044c38154917c41705140c100115bea22206b5a11991a4c084b035489ba85dfa3ffc17ae8560026802b791ace86b446b5a34780d200d26034c835ec0d8006ce069701b100d5215c5064582ef90bbc89ba4318017390bb084c106350182118f48b4f039421ca542328dae036c02a781c7c0e464431040046958359808cc842615bd0a6f427f08a643d442efd1a34868e43492346c1a3c0d2606b3035fc1b0c06c206c782ef90bbca26d02e722b7d15bc855205eba2af8f1241708453e95e2436b236c91b6e8dae06d981b700e5c0e670391218c90cf219a85dfa3ffc09b820f645f58626820028a48102ea20e444d81ab1211e233a133c08b3023326a184f34100144da859106c5a363d1a360d2606958355c0d2404665107227682de08520438c0c7a5111959083992850d1b5c0cab29631b4a0e1d0db7480a21f084598817913607c891368adf82de046702dec12215090872e8f0f0bd7910d0bbf8537229bd0b200a2a028b028dc146c051807bba1f511de487b2468b8892512ec34bd091488bd0914246d14de8cae048302df81976872e472fa1cc51b5c0db3036e037581c2e06ea08a481229151e847641a505b605b781f29195c09060479032ed0e5c873146d701b701bac06ea395f04e62df705ca0b390bbf468d21a491a360d2606b30363c44600bd746139e5e83091ce485dfa34ad1a5ca222468d81a400aa00d1a06c581ad017ae86123c651a9934fb0bbf4695a34b91a36069006c581ad015be8c2703090bd785dfa1781130e04c205eba1ec90c0405f4462783258300c2618113613a6116e125a0e548db306f781391098213aa0e50872a46d7036cc1c7c0def43fd040150fe891b8ab221e28f1f011a508d0845e045f0513c415c100512369e3e0ac6811a508d0a130127d06d646d9236b81b6607280733959090b984de51b5c07320ac821ca91b660def099aa853027241ca10ecc1005155604ca10d585718200a5ff82f0431e9429c31ee080285e0439421ca91b5c0db3036b038f81c3e0ae7457322aac0aac05f442b3082b863d240d863dc86a865fc86ec18f68728439524bd81b5c0db30f2e01cc81cbe863222560c4f03148837463d4178118f48c7b460b9bd78200a108411de283a082c20ae0802933542722132010bc20ae1c7c872046d7036cc0e50072e0733831e918f6865e465da33bc889410051c7c8720499313158200a86211b5c0dd6039904524431887304398a4c191b6c06dc038801ba897c41781197e865e50bf8cbb82f021c380e5c0ae745732197919768bfe060d85f4864b019248fdc59644ebc1001086285ba080286f603870271d15ce8ae6442f15a5836b236dd1b5c06dc0391137984350817865fa2edc42900c7a463da69f50e5c8e5e46d701b601c7c0732038c81c782b201a8502d2233cc5d3429bd0f0085210ca0981790a4031e934fa872e46d7038f80e6441160c4884ee1b6666160c520c4f41bb040142f021320099255ca225616a9497b1e5c86038bd7845996ff82f021cc91cce8dae06d981ca00e40111e18f70400448d21118111e275e0c6813e217ae866a46c721a406d3418a467b416487e5c1148117620ae163e0a9f255f07324733a36b81b660dce06d9071ec211241b20b22830e0e6856420b2057221b5c07322a3705ca058f8bbe82c89cd486f9837ecda1c23bc415c16710b3c8b9708e91e211b0d091a453721a391a3e8d1e0348035780d400496445b014c04f5c79742f044f903f143ce80f42079e03bb2164429de821e12348a6e469f01ab8092c8530045b09ea848da2edc15f68afe44a785d2848d232f90a4813aa18d427ca0c640656183f0a670ce31b8a0f0e07a684a71b648215010a4860c5590ae54178113be84f0427322658814422a8254c32fd115405d1106c0671823d082b897d931e82f0232fd18ce063236e5042e16351b6b1068a1b600df40dfa3c69086f102f0a66127d0a6f465fa38580e520a8f46838c76872ba1b706e5410a8445421c83c967d820b9c2efa0b24063218ef14ef056f27c2c56fc23fc28941bd80df807280272213b93f141c7d4273236c91b6637da197e86d646d9236b81b66072807338407463b4826477bc34ad1a5e8d1b0348834f81b1415700bbd04304131055815f70872412f0b9e2cbf1b1c09c906f646f7236b80db00df306fd01398277421c80b221e4b410f0c5602ca0c7b848d229b9119c88ca44fb9e4785dfa32f9187c062015e70bbf465f21900597416f0b7b4100112348a6e45dfa3ffc3ec09fe0056da181040868402102a8818d1a568d2e4697a346c0d200691028e028d80d6206d1069d81b281b14061445df217790bc40bc60a90815890b520bab0f19890e82002246914dc8a76023322339105e089a024b2255809586a7a175c0bab0ac5200912350a6e469f234fd1a360d1e069581a701b0c06b202ef229d808008466446722c1c105e056242d4890e90160100114dc8bbf47ff88064177c8d864362236291a3606900348834680d940d2f0a9a829d80a380466430a210980bc8205e08008a6e45dfa3ffc1a7c86a0500ba346c0d2009f7069581b241a3e046642130205d0a380a3602f206148537228d9003c100112348a6e469f234fd1a360d1e0695836181a5405de453b01199084c04ac058388ba82002246914dc8bbf47ff829d80a3805190e6a07fa50d20069a069d81b280c2885e205e301790102e884e02130243908cc84a10695a34bd11d48d1b034887d88d46c34b80d88539e1236893e445f9f968200a20ec0888953a10570a6e45dfa2fb815ac1f870fe7215443fa28d86468d8346814ec046644672227cfd6c29b9177c8aef3ae10400448d229b93f3204fc0e6a01199119c889e0fd682ef90bbc94e44acc012b01a7c8d3f43502346c1a3c0690034e0357c1a6e0554428e028d8172c0b360aa9a5531121c884a35470400448d229b9177e8fff06c321b111a360690069f01b28092c953504590205d179c051c0c290bbe4fb105de859b0bbe8200229b9083075c212368a6f42f021b581bac0dfb071f024f92aec05f4429a0319827d41bd80df81b2909c50400448d229b9177e8d2b434b234b91a5e8d1b068f01a400d22051c0517028d81a6c0d3e0358034ec1b14155345df2177917940bcb05e70301c3ec41d4602aa278800804090e44ab811f9092c8b9b31a70b9705cb1cf582002246914dc8ade456fa7bf83e861f2942a902a9c3e1a8d2b434b234b91a5e8d1b068f01a400d220519068d01a641a760d8a040ba2ef9109c090e425088ea853722a7c0aa21f3d053b1f0b85778bbe8200229b91a5686964697234bd1a360d1e034801a440a320d1a034c834ec1b14081745df22138173408ea121d0400453727c243e1a8d2b4697234bd1a3606900348829d8145c0d1a069b034ec1b1405de4f8a0205d3d6a084e121d0400448d210080834090e44ab816a423f429b909f804004e6a1f008200229b91a7c86a0468d81a401a560d1f053b011993cbe233a0800891a453722efd197c84bc04bd025ec1e4c0f2e0202020380bc80bce0f3a029d814e40a73028e028b80a321e850f6a234f91a7e86a1468d834781a4c0d2b06af836181a6e0da7023321551177c85de459b02e5809581aa30cd5091a465f23ffc3d5c84860f5aa36191b0e8d8a468d834780d2206b1035f036780d5806b006cb834bc3c408466423882ccc092c84ea445b812b00c4c85624330019405abc2ef90bbc8b360a72215510d2c8d1e0d61091a448727a8c177c85de4a722255c0b520d2b4a9c2346c69b42469197c8fff06c32361d1b148d1b068f01a440d280d36035701b300d600d7b0367034bc0aa8846644ab0125908fc8b97055d016a011748b3b44f3a322d0cc0317e12348a9f0f30a36191b0e8d8a468d834780d220d3e034c834bc08cc88ce444f8125911d46a921234869c469d234ed1a360d1e0348034f80d6206d1035801b10177c85de4f30854840aa8856245cb90558e718748c2ef41098f26c154056fc17d11c7c872046d7036cc0e500e670807863c8537a37f80e080a27428a228e8280c13e908c220ae0830205e09442efa0d68952b034801b102ef412b045d417810c788c774807a1864db8c37cc1bf609cb13e7091b4537a12e012e624fa1bac8dda46d7036d80df80df7027309df82380496820022c7ce6d47864200c37cc1bf66b1e1bfc07040280851185770b0a849f219c50ca805da1a150dae1b8f1e1e0bb10d864e97a346c6c5c100108341552163c0abb15bd0a6e428e028dc3bb4215826c429bd197e8732039b0403c0ce28c6705d90299c685429bd14ae08f30a150cbf48079a9b848ba5b10821c403c822c37380dd80e6702442403c0ce288ff0533824f914ae732e1c7c872246d701b70b8141781197e862206230c77883f10788200a21f8bfac1b591b648db746d7036cc0db80728073381c888124100112348a6e45dfa32f90b4c1dc6420401024088c088e0465234ad0d2c8d2e4697a346c1a3c069003488362c0da206ce035a01b401b141cd605df2177917ae85ca02e6018440cd4867c3a630400448d275510814081602030247c3b7a739a13ce22ea14dc8bbf465f27684177c8d8646c3a1b111a360d1e034801b041b1606ce035a01b4039ac0bd7430882b7915be8606055d82a7c196e85d8428d01980647429b9177e8cbe42e5017303ad485500577876210c220bd746c5a1b191b1c8d1b068f01a401a560d2a06d3023391194866a44fb8175845d42efd3ade0ade4ebd82f5d1b1686c6468d834781a5606b2046522c1c2b1429b9177e86060eb8a1a591a5c8d1e034801b380da074c614dc8a76119d0a6e435a21a4014ec0d2e119d1d65056fa1ad10d200d2e2b910bbf465f21844184c0bd746c5a1b191b1c8d1b068f01a401acc06b206d302b6d0cd485d60ac5040045dfa72ac3a88854902a502b6d1acc86b4468d81a400d880bbe42ef22e680b9873d614dc8bbf4e93874bc177c85de42e502e680b981cf5468d835981b360d9f0e6b02f5d0c220ade4303032dd0a34323a08008bbf46c321b111a360690068d01ad0e6ec1001177e880e05e71d09848d27444177c8d864362236291a3606900348834f80d6206b4069782b790ac48bae058386e2c24b42e680b981cf5468d834ac1acc1cf145778adf848d232f939ca8b9a02e60739939ea8d1b0695835981b0c1cf14b7c02bbc15b685624359234781a7e06d22593091a465f234f80da24b2612348a6e44672232913ee04ac024b2515d1a7e85d6068f1af98d0785de8d078bbe855f0ade85df251fc2ef41001177e9cd40a778735817ae8611056f22b7d0ac00551102f055006130adf868d2347d1a3606900695836180d4053a22b90845038570a6f471f21c811b5c0db3038501bb022922a3e08008bbf42e502a7c255e8bbe454b02ba91b0c8d1b0d6d05e0465fa2fe819de193a0e64873446d701b701b9c0ddb08a4848a853723dd90a383bbe12348cbe46c5a36391a36069006c301a801b4c0bbe42ef22e680b984b260b740b730f051ba60e091b9f14dd09fa14dd1b5908030401420e020ec5a5c12a849f428a808028a6f465fa5bd82442872e472f236b80db00df3039901cd80e321bc00415a1070107611a50338a29a80ca80bb21a150401443f9b578200a21d8087c20ae14de85210e39240c5383296f61d2d04014537a1781197e912b063d270f10e5c8e5e472fa1cc51b5c06d806d981b700dac0dd606f5037cc1bf6073606ef039381c2e06ea08a486f0010569bf2043f81070106e09cb02452711514f6067a027c227cd0ce28c5742c4817b01a148a1f1365091b4537a32fd151e9a8a0535024f90ce28cf3095305e0465fa6fd537f28e3e471fa1c8117f40cef06d701b601b66070a039301bf80dd81c2518af0d2b434b2346c1a3c06aa0356165788a49bf285372572108a00d2b434b2346c1a3c06aa03560272814e6275e14dc8a6f465fa18d020628671471f219e819de0dae038081cb837f20f3303ea03fd81fbc95c8427e011401a568696468d834780d5406ac04e50275913ae84c1029406fdc7bb429bd0a42197a0a3c08f20a150a6f465fa14848864246d14de8cbf4315019c514d40a8f452d02768127c846213e705901e7f1b010e511bd42df10db24d3a900f83970399c0e440a6f42901558871f21c811b5c0db303970399cd7542fe82fa414d027d46f08537c100112348d8646c52346c0d220d1a069f034bc119c846642270227c116e045a024b21e201f16205e2bc4852125c104014537a32fd10ac04290d57227c914d41b27139708b705d716158200224691b168d8e46c7a346c0d200d26069581a800d240466424b222c840bc38dd1b5c1cba14dc9b8903bb2146479bc17680c6857920a5013aa12348d2b434b2346c1a3c0d3e035c0125915e684a20af10a6f429005550ab245a3c3f4c39cd16ec1d5a09c484f8426309cb844f88ca8dc10a6e853721460146c3bbe127c850204798508850d8509851b828d83c1432fd19e60cef168d0a6e44fd0f06823321168d5ac246d14de851e047902a3d09148a572295067142fa25fe8733c6a8457f420dc0914842a10570a6f431a029a818ec8a8f472b236d8386416482c04100514de8cbf442b010a4355c89ef431a0272d14b619c610ac042913df043c1057062934ed0db3070b8a8f836e073483472347d1a3c069006bb835b80ae81612173e12a61b5c0e3e2b590a6f448b21510244c29bd14766612139613e214de8a3f35bf048216cd04014a6b85080d91c1cd10db8376e177e8cbe422d011991a568d1b06bb0362c0da20bd74335215840bac0c5a161d040044672211c465c31d909ec13ba0c5419c6091889174477114a8415a1b591b648dae06d9837380dd8577a14de86f6437c256011b5c0db604b901b581bac06e935ab05e0436b236c91b6e8dae06d981b700e500e6703910403cb62c36b81bfc07040280851084c7082b8459049686d70dfb86d706f6837b236b838242218d54c346c69f42efd17e4665e1a5422ea08008d2b4d632346c09886a3e1e668b761dd50fee45bb0efa83f122dd83bd41005084004210a150cbf432f232ed0c92448e2bea10020a0414220800891a4447039f920681d0a0e1c871046d7036d80dac0dd6037484524d6ac14b867b46af865fc1005123689174246212000904093e4475882b865fa197919768c8f2247072e48c2926f84e589ef8695a1a591a360d1e035501ab0d5fc1140b2dc2728274c1a001a0c16ca1b4c561214de85200272245052d0e1be214b613ba0800891a446721199089c089f045b90138200a10a410ac13ea10ae08371057162d4d531a9886d70e3e838724a0c807c2558487454e11754177a18f68e27436c072982ef224392c321b120ce28c670c7912830e5d15cd4b16a38f91b5c1c3a119c8466422716d5868d81b44ac24346840bc31a8b5f436282ef43d1909843dbe12368a6f4257012c0547c425035741781197e864a0324101e848da29bd129404a8151f0cbf432f232ed23068648034001c810ce28db31ccf04fc14dd0cbf468301a005b54197923068c970325038f91b5c0de6037b02668272432fd118e1a294d220197919769183464b819280d000e3e471fa36b80db00dcb037901bd80e140e1a038701c600e1213354805826ac2c5a0ab60d1f0246d197e95610b7b268040b8c0b8f168f072e4398236b81b6c06d6071f19ee8200a246d197e865e48c1a325c1c7c8e3f46d701b600dec071c099aa216c10bc19a842d002d99171c16f64cfa8f668d10238f91b5c0de6037b01cb809c8865e464b99ab82f02460d1cbc8730436c036d80e3206f8027224cd513560c1a02fa21928099206000cfd9a0b8b0595c8853723e1d14563dce14dc99f70b5d868141dde8a2e0f630a6e4d01014643bc428ac5374246d14de88f644970129809484a7e12368cbf42e302e3c5a3429b933ce3d9a33da1183439721cc11b5c0db6036b01be0ae5429b91c7c8dae037b04cd513560a2b0f7904014cda86735081819df46d702738cd241b581c7c19d94ae521be11b6c66fa33ae19b418ed05e04910a39790e6086d806db039380df00c5742ff04e48200a66f51b5c06d6071f020ad08f0198a063b26658337c8db6037c0393c2b94315e0e6048860bc086f603970669109c89335465da183880c46628ccc41ca50e5486d806d98379c1bde0e5f0272219790c94266a14dc85181e770e3e46d7037380904245a0e4c07280397031d90cbc864a18af06d646dba36b80db8072e0391122182c90c7a85fb0af382f0219280ab40c4f02ff018a00cbc8e5e436c036e80dc208af084507284395236b81b660e3e072f9221848309168200a38f90e448dae036e037381b6e0917424621204a444650432ec8eab2fe10a6e4537a1781197e99604311031180ea216bb032f2325c0f709966063b227fc0a303d1e0e50872a46d7036cc1bac06e82bbd0a6e4c0ba654c1d0c99540a1c0123111e40a2b0e830817468d8d1a853509f389270cbf865fa651c32928e3e46d701cb80cbc8cbb4324032a8338c50e0120c245e0e648e6746d7036cc0e5c07202d910401448da29bd0bc084b4053f815081516184944458112408940896073901cf01d140e8f074d81d400ea20eaa075582068103c189c039f262c82d52190f439721cc11b5c0db606ff01c100e6406f8027224cd5322484d602fa213240a0209060289232a8c7446334320a18f318ed05e0432f232ed2402864a0399217d11b5c060e037b1335865fa1cb91cbc873046d701b601b6c0dfe03990379c1bf406f80281019c509c8967f0b7d831384cd417812306872e4398236b81b6c0dea037c04cd518340c6a136705e0465fa5b210e5c873046d7036d81c6e0732037c019c5266a84d602fa2313818ec8c7b458781620195c090616d50bbf435e0362c0b2c0bd7455f10ec8900a1cb91cbc873046d701b601b6c0dea06fd837f80e6c0de7037c0140809c893354b3f862e50c680631136705e0463b227cc0bfc09b344cd22ec8b5741781197e8e3e471fa1c811b5c06d806d981bd80e5c0deb037f0399c266a865e465da18380c900671465501a0013e626ce14dc89fa0c49a38f91b5c072e032f2325c0a301d06287016a90910a1cb91cbc8dae036c037f80e080732070d81c641cd6184b0743261f519540906310105922b2109164289223c8280c32fd0ce28672032406128197c874a42c80114029f808730ae4234ad0d2c8d2f468d834780d220d1a035b0362c0d9006d1035601ae01b14158403352614c18ec8cf64316017240b020c6a05df22eed15d40e7f433e02bc90ad45d42197e86240627033cc20560ab603a0a23c85a5c1458537418a4b1141781197e97f00b5d845251bac86ec46eda36b81b6606dc039401c800e68120143110311863b43ffc1ff40ea603e803fc82d76182f0c0ba607c8a4c100514de8cbf454701a200d14067143992399d0e688dae06d981b701b9c0db206ed95ff83762376d1b6606dc0390169d871f24dd91b5c4cea2782579e1ffe0fda461b87a087ff81d71186e3b7e278217d21236891742462120411fe08ee0a48093e8200a17811b9c86e946d7036d80dac06f8099aa1391135604d62b0d0521028f0f7686d9872086570f0f8537a1484147e1e9a10ee20ae12368cbf452501498b4041781197e864103c0a5aec32f4325c32f4100112348a6e45dfa32f91a340d27069b034f81a8e06a60357035d81b1606c806cf01b441b56179146c3a34780d4406ac035c01b380da817a00bda012590a5209474bde019a90bac0531062f019f9161c89eb43030213c142c0bd744d32205d18945dba177e8c4b027622bd919d68a0705fb02cdc3234100114dc8bbf465f22eb80a6017004bd1819a90a540c4b027622bd9106c0bf6040ba2138b7442efd18bc17940cfd091a45dfa32f90b980b9a0b2f054840cd48496462f019f92e008b0e44f5a16a8b8242469197c96f84bc1a1750177685cc05cd059780cd48496462f019f9169c5c020800891a4537232f92ec695f345d7017582a4204964335259901896176e040ba26780b74043402af010a10a2c23ee080089860276235691ab686910693035180d740947420d0af6848d229b9197c97374298014e014be05310b2f012590ca2066a45dda312c2e900af642bd21608160c040045dfa2b5c0aa0055105eba205d09a4182208008bbf46b9235cd0d7486900348834981a960d4606d50356c128e8ceb4276217e8140e5c6a0800891a453722efd197c970f024b22e680a520bbb42eb019a91896171946b9235cd0d7486900348834981a960d4606d50356c128e8ceb4276217e8140c04191317040045dfa2bd90af4855002a882c1817ae8817426909eb85dfa32f9175c170045dda17300cd48c5e033f227ad161c8a1706078652837b036dcab4c2eb84adc105840bc29bd151c1168201f0a6f43150296c4efc1779175c5bae197e8e3e4390244dd1b5c0db303970399c1976865e432a110a85df253f42ef42418513c32f92dba144105dfa5b742b080bbb46c32346c1aec0d8b2dad0bbf4369236991a3c069006bb836382bfc2c3a0800891a445b022cc102e8d1a468fa346c0d200d2b035002339113e125a0bc08cbb4b5e865e88550c768200a1231122e88eb0240882b88c18c7a85930c7a8325019582fa410050e5c873146d701b700dac0dd6037504524affc1005123688da046d8916865fa31d90c54067146538d0a839421ca91b5c0db303990397c900c37591bb68dae036e01cb80e684a620e6848060bc08ae7457322ab8ae04375929208dae278704780a0709168af3a4885229294800e5d0b761def0c7b463d2313c8474246d197e8b8e05c785b286db07308537228d8146e05180779a3ea91ecc8c970479019790a108e5e436c070285dfa32f911968d2b434b2346c1a3c06ae035b0362c0d700aea0579215e90bf00c4b05eba19a9133e0c5b067d89eb848d229b9197c852902951453864d0cf68537214c00a62515e2b9084e9434b23478356427284ebc1b601cd633da14dc8bbf465f230f8187e062102280232d1a568696468d834780d5c06ac04f5214e04ebc10011b0c8d8a468d81a441a340d2f0465a1199089c0432102f0401448da2c982c5a9273038721c411b5c0db6036b037580dd24a2e164c572e0b201fa60bc08cbf4b10818e90c640c6702fa219c50c980b9e19ed05e0465fa313c0c5205f44338a2ec8adbc174067b41a4069dc22b8254c14a4113c275e177e8cbe461f818802c3410011b4c960943480226c1a3e205e1a5e86911b1504004368a36991a36069006958347c119688ce445995f489e3948983170bd78200234f90d408d1b0348034ac1a3e04664219021ac40bc29b9177e8cbe45dda17300cd48c5e0298827ad2068067e460706528a70850e02bc610060ca8342a28805226231a100618f48b1a4ae7072888a484f1c8b9c17812b7c56ca0e32071e28150bff0be9091a4ad70cbe82f022c5d0b188c1e0846817d115562bfa1b5c1c52164c15a305630ae6899aa55d8272429b908a004fc119d040045372205d08b45646145e329a159417d2113e233a1c3e871146d981b700e540df226a515920e550caf03188d0a820022efd152e2cba16ee0ae74200a2ddcad342e58172e514e0e1c8e1f46d7036cc0e64072a2b2113cb0557882b8230082b83872387d1b5c0db3039901ca8822c1199119c88b3044f0226c80e41b451b4e8d1b0693034ac0d4253921b6637be09f8119a18f6908d18f50dde09530a6f44b982298234c10050bc08ac702b2017d1099420ae14dc8cbe4343034383354246d0dec86f846d7036d81bac06e908a4824f90900245e080285e044c7826380be889ae10570d2b4697a346c0d2206d106c5054845df41005266a84e444d581320415c10050882087b1057091b4537a32fd176e0a4a05258126009340976151f0cbf432f24bbc221631da16fe539a177e8fff035a01b2815bc8adb45f7061485dfa32f917940bcb0cd5040045dfa15240e8c0ec707db03ef8a83454402a7605de436221a400d682b6e2a562b6e0dac8dae0dbd0a6e4487228b823f428d85374480869dc100514de882b436b236b80dbc072809e608878537235990d688d1b0348034f81a5c06c405df229d8a7242469197c8bae02eb01259173619aa164e41160dac8db246dba36b81b6606dc03940399c0e44100f29f9053c14dd06d646d9236dd1b5c0db3036e01ca01cce0722208b0a6e465f2513825cc53ee185e0c2a0be90db2105708b6044f049682eb145785931045853722b6d1acc86b4468d81a401a7c0d2e036202ef90bbc84fc29c90d66435a2346c0d200d3e069701b10177c94e40bbd0db7480a14e1848d2119929b6233a0dac8db246d7036cc0e5c0e67240304ac025104968a042534d0e4093c146d981bb08a4c29bd2864144d0a27051ed292014c144fb027fc0f3c8873056da1ad10d200d2e02c90233908a03eae1ffe05920a5c817790d888690035a01b28a424521d1a360d3e0368852c00fc4943822e70dae03970cbb8200a2469123685e0465f24a940f3c92be08b9a12001b9c8dcf4374a24f91b5c06d806db024fc0dac0e4e037c01259105684e445d7826380994066a42fa219c80c640c5718ed040146eb21bb11b5c0db306e7036c80918847810570fff06b301b2415b68ada4439851f430a436b86eb42eac1754515e14dc8906282b04014537229bd0bc0891746e72373d0dd086e94a1c036b80db00db306db01f890dac0e4e039501be010568592095281e7913fe1335427222638099405f4427e018c813540c7643d52315d0ce4440a12348cbe45cd01730092c866a4350a34986d3c114449f425b8537451000fc48a6e495281e7926748dae06eb04f1d0dd28db6037c141782e6066a8a1c0245d278e88fe06eb244741b5c072e24030dce4375236b80db80732039892018200a29bd1516114946eb21bb11bb68dae06d981b700dec072e06d901cd0240207e24a0a05068415c10050bc09335442f026b8242415ca14dc92a503cf24cd513560a2f1ef50a6e495281e7909c884c8028d0f6782ca02abc0ae48b5e065fa2edc8bfc29bd27f68a8b08a4a37590dd88ddb46d7036cc0db80728039001cd0822c4f0427b813f646d7037388b9c10050dac07320415a11e0091886e84374a1ba91b660db6036e01ca80df00731090081f8927c612a50f3d0a6f42f0227fc266a84e4463d213289a6c29bd27868dae06eb01cc8278e86e84375236cc0db8072a0398848040fc492a503cf227fc822c178115cc8ae742b31212848da245d091888fe222d0dce024109178200a246d1c7c87204391236b81b6606dc06e701bb01b6e09174246223b808f0093e447f082b853724b5c15b68430096084ea0273c896e26d70a6f4545845251bac86ec4439836b81b66079e439013798200a29bd0bc0887303cf227fc26ec137946d701b581bac07320415a4d600802891b4537a32fd122e848c441f823ac11de04e4449f237b91bde84b0036c036cc1c1e0e17039502a3d18f69024033d0a5e82f021bd80e504d4a08028e3e4391236b80db80dce037b036dc091884e4441f882b89b1a38f90e408dae06d981bb02292133a21470a6f42f024ccc10e6079e44ff8439826748dae06eb04d310dd086e946d9836d80e5406f8063da31e9266a84e442ff030682fa41005123689174246223f810b608df049f24cd521800def437c21f891b660db6039501cc0228231ea08028dce037b0245d10b60a6f44ff89c78537a17811516114946eb221cc1b5c079e437b01ca009c889c749618c7b86d7036cc1b9c070e037602b992292042e122f0401439421ca91b5c0db3036b037580dd00e1f26150401471f21c810e448dae06d981b701b9c070e0376036dc15ce882b48a492fc86d707288200a1cb90e60873146d7036d80db806d6038801ba882141080246410050dd00e1f048ba10b857341ca10e548dae06d9838f80e640e5f228306d646d9236dd1b5c0db3036e01cb81cce0722228306860687019a90da28d1b06b30adb836b236c91b6e8dae06d981b700e5c0e6703911298848d232f91acc86b4468d81a401a7c06d1036204b1c177c85de45cb82e58092c8baf0cd5091a4537225a812d6125a0bfc09ae0be912b502c90fab82eb066a8200a246d0e50872a46d7036cc0dac0dd60374128b8537225b80b94045005df24ab057941728177c8578484a8d8786b3219a91a361b46197e868006830b67851b8a6e863da2c3c0b102d9a1af68d1e1b0f0536151f0d1e1af706900d890401448da23bc08ec45b20bc0921e197f0401448da1cc91cce873446d7036cc0db80dce06d90376c122e848c48a5882b82db0464024d4126b093c121f86d707328200a38f90e40872246d7036cc0db80dce0376036dc8ba432fd22d0126f05b9844e83f14120815960917481f8ae68398a45f10db80482207b043024bb0a6f4545845251bac86ec46eda36b81b6606dc039401cb80e400734232904014537232fd24408429042b0215c08540b7305b7825b80fc48fae48ce049211c7c872046d7036cc0e5c0e672275091b465fa48850e5c8e5e4398a36b80db006dc06eb01bc01c6e0e470399039ac0dd4048a4477024f9244e06714324048a524540bb30537a259d16cc8a7b059f8cf6831210a282f024488912429bd14d605da12cf0a6f463b229f8860c47cc2f04486016de3eba0cbc8cbb432a032ac0ce28c8f0be90a6f48f6227fc0f3c920f0908918e855705f488fd047c0900c100514dc872e4398a36b80db806d60375020ad08f0048a4483014587bd41a4069741781197e865e465da19200c9411050ce305e043992399d1b5c0db3039701c800cbc8cbb4325111f865fa38f91b5c072e22750401465fa475d1c7c87204391236b81b6606dc038c01cb81cce0db70415a20ec08f00b7303f1244dd197691a52247040145372466c1056887f041d020ec08f0079e44fd02dcc12dc07e248ce0470d0e648dae039704514230631da0bc08cbf4822a16481f5691a24312040f0228a872e472f2397d0e628dae036c036cc0db80dd606f50391c0e320e4e070b81ba822b4048a42fa22b38234a11630ce30cbf4324033cc5a5c1781197e8c7648a0a319c0c64462e228032fe0dac8db246d7036cc0e50072e073382dcc0fc4914508a08c768537a345c16e61f8a10f4044010570e5e4338a17d10db0064c0723060186d7037588a4c17810cbc8cbb4325110d85a3a2d290cf02e9a0802872e4398a36b80db806d606eb01ba8229c20ae0802891b448ba1231090008ee023c024f9105686ec46d98db28399244751b5c048006e70917848da1781090009060487824f922b405f44657915682f022fe8169685c921270a6f42f0217d118ae8c1f452d026bd14d42a3e123689174246223ac090024fa12368a6f44b7825c849f417810cbc8cbb45fd111f888a0cbf839421ca91b5c0db303990397c0cbc8cbb43241123865fa38f90e408dae06d981ca00e5c0e67063b219791976864822250cbf439421ca91b5c0db3071f01cc81cbe44320ca819c6189c05f446558c1f865585f4862785f4848da1cc90e688dae036e037381bb6441211dc24fa0b982eee197691110340067182f02197919768c8f060b85f4832f2442419de19c60bc0865e465da2fe8194e17d2127c88ee0919091a4537232f90c48062907d5a114015e68d6f435c2346c1a3c0d3e036881a581b0e066a4465a1a18116c0bbe45cd0496865f21af80da20b5645d5066a860f85f48537a1cc91ccc8e67439a236b80db00db3036e037380dec0728037881c801bb610d508688c7b8537a189021520c7a46858345c0a8007e242c890ca868f035ec59d4246d090409174244216d811be10c0049f211801766259e12348cbe449f811d811dc0f6747d7232280b3c8d7a46bda346c1a3c0d3e03688361c092c85de45df22ebc172c19aa1a36361a0c5017d2214485e04319017d10bfc04e40439879e85372178118d4063203d5217d113ee0c4f07d5a164008a008ce48480af3868f06b8868d8d2b8228015e1119c86b8468f0696831905f482f0232fd189e0629203d0401448da1cc90e688dae036e0371c1bb604684234a10b082cc10051cae9054436e010b01b9411a20802891b439421ca91cae8dae06d981b700dac0dd603740372883041005123687324733a1cd11b5c0db3036e0371c1b9c0db206ed811a108d2882b420f011440910895f127d08bb02442252c49f42c78585c2eac24b4246d0e50872a472ba36b81b6606dc06eb01ba01b9404884234211a5129608bb127d0c7b481e0c7a847f893e8415a123108402b9e0dd28db60e2106ea122f063202f0232fd0be88c4e063386718633818a4338c29b914be04ce13d705e0465fa31980c6805f4462706718537214a0098413b218cc17d20bc08618061585f482f0232fd18f68c7a4314018a80be886310ce30400448d21e780f42404e080285e044c70263c801c1b703914205d092c8d1f434806a08537a32fd0d120d160ce3040142f021391138e898e04c781350135405f44415a1c890db836de

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20150 24245 == neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20150 24245 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = true) (b28 : f 28 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 57, 73, 97, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b28 b36 b48 b103 b107
