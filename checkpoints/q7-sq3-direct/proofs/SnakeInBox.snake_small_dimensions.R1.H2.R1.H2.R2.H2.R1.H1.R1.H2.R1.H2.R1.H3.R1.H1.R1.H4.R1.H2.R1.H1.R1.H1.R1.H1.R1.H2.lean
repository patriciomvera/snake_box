import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 4496334851) (leaf 4496351235)))) (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938911367) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 26939175854093)))) (.fork (.fork (leaf 18143082831881) (.fork (leaf 26939175854089) (leaf 44531361898505))) (.fork (leaf 26939175837705) (.fork (leaf 44531361882121) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 6107144219) (leaf 6107160603))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 91277957943850287122169894)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64324987412501) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768159698950) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 137221566992414602499211398)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59929625501773)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 100949364644900102929465414)) (.fork (leaf 131406606491847) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 44535523155985) (leaf 44535388905489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 132506252353743) (.fork (leaf 132506252353737) (leaf 140243660158007591654981776)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397276985583665217688) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890961569) (.fork (leaf 123709890896033) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7718363235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 135805726941411) (leaf 131407143526599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 151729562424653919393857718))))) (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440164409)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023824991) (.fork (leaf 69827243728959) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4309253))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4260185) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4489661) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4538831)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4473317)))) (.fork (.fork (leaf 4407783) (leaf 4473319)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))))) (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 113261777895476))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 123157516910646)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14228611156) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16108052592) (leaf 1990763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))))) (.fork (.fork (.fork (leaf 38521847846) (leaf 38656098346)) (.fork (leaf 38790381618) (.fork (leaf 38924746820) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))) (.fork (leaf 39864483934) (.fork (leaf 4964915) (leaf 41478251061)))))) (.fork (.fork (.fork (.fork (leaf 5145195) (leaf 5227125)) (.fork (leaf 5309055) (.fork (leaf 5390985) (leaf 44968337983)))) (.fork (.fork (leaf 45773742657) (.fork (leaf 46579147331) (leaf 5702213))) (.fork (leaf 5767863) (.fork (leaf 5784249) (leaf 5849793))))) (.fork (.fork (.fork (leaf 48189956681) (leaf 5931723)) (.fork (leaf 48995361355) (.fork (leaf 5939787) (leaf 49800766029)))) (.fork (.fork (leaf 6161127) (.fork (leaf 51277341265) (leaf 6267475))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xab1c89af09fba1451add456fc424c1563909b004d9026d028fc145e0a36051d095310a2a8c7a137303e781cbc57ec2c1b23adec11d60cd0ebc0fa6b03b05156380a216cb0468afb070f83cbc0f500eee43b621ed10fb2d72302ea027d80af4b3220eb2581d43aa01d780e9cc64e1d8d0f9a2380a216cac20259b03d301455b008580f03b901df10ee8857a04fb45cd8473a14550c2ad80344fd827fc11ee079243d023b3913ecc2f28ca61f6aab0657ff03b4b55ec3b8414551ffe854e189fb5c8c13ec07ba4563090909c20317646eb21a381b2e06ce054d9323c9208857239f904014473a14551ffe860a2be7a206c081c0436043701bf01bfc0e0707070387c0e280715038c01c010e02d610455f8216caf9acb3302e2038598dc6c7074c87075803acd7ccabe58fffabe48776855f8216e51655c441f3457a8456302ea80e5c079503e501e94af7c089aae3f0572057715edd1e6c07ac07d3954003b741e98a9f257ae421481e58573e1d2a2708153f076bc1e5899e8ce12270801554a9f63b5e0f4c0f67442d82ba8ae9e07952ba321f280f2c040042ce35d750a540a56052b83d3c1eae07ae04030201c167c05a00767b1c850a88ab9f031f019b119b68652032d019980d120c7f0643012d00cb2066403280343c095008de42372231caec82f8742e205df9183e8dbf437021b850dc4868e068f81a440d2406b006b7835f81aec06a506b715c785726077e4787213817b7423990a2a84f8027b01df91e1c8458535d575547d383ebc96664a2c47bd217100ac553e60f984b33267a21588930a87c0947b040044732101008a204520477023bc0e680738aacf08e6428aa18510f2a571f457d815f80b000f2f07a701f480fac08ea0475830b80ed8d7232b960c5a54a2a04f603de23c595bee29244233046e8bbf236fd0dc2868e0348837580dec26d02ac387bc828aa29386274c284364907a5967b08e7428aa13e0485a4a0d44ab01418137e051113bca1395120e85e08c850fff42af02af8157e0f9a07b3a2ea80f4c54f92b7ea2bb8a95c88e7430aa27ec09fc09ff047b83c9da9dc3b3a8e8f29ee0a28851547ff01d281d1e0e7a03a0838dc1bf4074c03a4a3a1818f45499426c0136409b4567cad5708d604bb014510a2a8ffe2b6e15b2d1bee0e67463d1570509b004d92b3e5695828a2145516748ffe02d4016a41c5e0fbb463d1570509f404d8026c83bddacf856ae12cda965828ab5b2118f495320a2885156b5da136009b256be424e09b98ad728715ad310ffe038881c4ab5d557052a6495310a288515424e1570509b2567c2b5705ad09e5c855e03acd2ad87ffa1504157f5a7a0a2a871c074d03a581cf60e8706fd83a6d0e7c8e7e44fb017506274be820a2a849c2b4a95a310e2a0719038021c0579d357a20802881e040f81cd81cec073c439021c890ba949ea0a2a8b3a430ab5a090b5005a902f902f980fccd3afa7e50515427d01d6488403d6b07cd4452830501d600f4a07ca2b3b01e56b2b416710c288fff45d581758175e0714039a039ac1d7c0f3603d603e9c1f7e077943b721d2924a25653293d355dd1754057202bc01ed99b7a87c653a32113814be0c7b52c2855283bb3594c0e5d58c60a2a8fff42af02af8157e0f9a03ac93785ac20563e424e013e8ac185360270b8d6789e420f6a03d10b2f936d738ea0e380e9a074381d200e84074443a2b51b5175424242ab98c07415dd38e21ffe854e2b0195840ac28071c074d03a581cf60e8703a401d080e7c8744456302ea89c24242427080c5d936480dd643470365c0d9c0a9b26479514915dd53ee0a2a849c027d15832b03c100511ce881b0207483b8200a20780e6c0e7626e6441f9e0c93cb90eb21adda55b0541076ba239d0a2ad5f045270127009340937038e03a681d2c0e7b074381d200e840dfb0483b0a12352c2268ab9c0f9e07cd03a390a2a84fa2af2a100511ce881bab9107590200a239dabb64f2e440f81200a774d5d702aad44d82b115135abae8790a4e7527a4bbf236fd1b8c868e0693834fc1a4c3601524b057207cf03e681c3607a603accdbd8207010d810dc086f02408120898751b8e11cc8515430a21ff81ffe91e32ac922bec0afc0aff02c001c381c3e0e5f039881d681d6e0f2f07a701ea00fa40fa607d7023a811d60c2e0747a1270aaee857226d6a2bdc78788a5f03eca2afc9b5688560216040190c7c0671033b01a080aa285506ac8a43883cad58687ffa14c817de15aa27eea54c428aa31e80f94079508f1d5868220292483e601f380f4b55d20f60d57f074322bdeabd425d88e02885b03d0a2b1aab5414551d0c849c27972f5ac0abd0fda0eb155a61a368690469321a380d220d2706eb01bd81b8c5ed60af53cfa4dcc072eaacb085b05754e07828a3526511ac049807cf03ffdaa84527042af02af8157e0f9a03ff155481c5c0e6f03b001e701eb6ef8a0eb20e1b2aa4a1ca40f2007a903d123d1d2bce52961cbc0f962aa201e4864d0b2fa0f2c248c1eef057203ac84fdd1f34552a2a9601e98aa60552f03dd21cf01c6c07a003ed0967d158c1b2452124f4d842dcfa08df7a216c475e903e1ffe8abf37df05144305027ac1c3607a6072f153d0a4800f961344a2b381ece8515456302ea89e9a879615cf9384848b82424121013840aa160f7742f4138e0381eb207095002919904414510a2a855529a7353ec09f00ed743c0335450a02042a39c14e1215cf874a89c204e380200b4d7459d4145588688eda45271206533543ffd0abc0abe055f83e580f2d538a1674877252bc217a02d008dd646eba25b80d1c0d1f06df8ae511265529ca96e84292860a227818f68c7e432021909190e863e063f81904190c0644065f0333c0d0a0cce065d81a28198c067e0261014550b3886145344a2b38a93485c407b3b52d11eee877653778c7e0381e861a42d1213d816ee50f40f154d511344a2b3aa5743ddd1dae877666f50716c364938e21ece8f77476ba1dd99bd41c5b15cfce389344a226ca9360c7b0329021fc080088e647ffa101508741c5227ab063e791b177363e552ed09fbb4ed0a888875907ffa3e78a900855e055f02afc1f34548b4707cc4c828ab50b10938353c49669520d0e0807269e5d086626ea84b7ea36c3e681c3604014473a1455a8d25471440f8229c08a808ff024001c7179f8049c9ecf5278074381d200e84a97e9bea4dd523ac93cbaa16410050a2a85552a2883a39093804fa2956a207c1cac87225b00b373010cc0d3f4350a1a890d1c06910349036fc0dd806ca50c549049bc3054121b5210a41d1c8515424e013e81cbc443643d483bbd527c91fb4f010fff6a01150a10abc0abe07cd150e4a8748719073b52769a29d43886ffd2ea8473a1455a858849c1a9e24b34692e89f705d39127489a284816959071c03a401d081bf74bb212ec259b2a0383e689f90855503ac91c05a5a804292a0d01c700e840dfba5a304014473a14551674849c027d1127488ec840e0240810280e028709471b22b1866368b4604b714b9426041455167485a9074d213ea219414551674861547ffa1504157e53f142d4016a40be40be6038c839d81d3487e6424e013e9f36c3e68a7ae855503ac83a390a2a849c027d14f641c3604014473a112488a4881f047f8205808f807225b00a1cf11a7e85d4257f2b69838801cca9524100511ce851543ac94efd093804fa29e214f1889be840e0240812080e028e16471b2948531b4239d09014eea0ac43cfc070b03c9c1ef50fd20e380e8703a401d081bf74a46080288e7440f8229c08a808ff9ecf0572299f025d81f3453ad88430e9a457b87e687ffaf065157e3d640c2014e851f3c051569c0a12700eb2538ba73d0fff66aa2297e67b414514e8c8c7b4320218f80c820cd7034281a282ee653614278933d91ffe8a5f0543a14e41c36538a0eed0555a61f051547cb01e981eee878a42f40287812d6043e27df051447ffa1c701cf60e8703a401d081bf60e7e69422ae7c4e8c842c063da19010c7c0641032c032f80d0a0cbb0345013082ee653614277014685a0409e7039f221dc368092ee4eef33da0e320e9a592087b99332a1a440d5806c406c701b240dc24de004bfa12d812dc041042a0016a90a6c2a5a0a2a861553c021a441b6e06ec037b02f6d0bdc8bcf0312a315c18ac052842cd214442c9415780ac40b2f0563110850a28859c47ffb4c500e380e9a074b039ec1d0e0dfb03a221d151cfccdb05eb2061004e8c8c7b4320218f80c820cbe066b81a141976068a026105dcc99ec8a5f0bbda2a1d09dc051a1681014e8a5e21cfa1f3c075907cd03ddd1ece851442ce23ffd7ac8436a4c2009d1918f68640431f01904197c0cd7065d81a2809841773271e29e950f4c4cf642770146809e209e7052f8b29c150e8ed7429d021dc131ca4bb45af05a284cfd2e883a2292303a2c38f89e5c39ee12ec13f7470dd2d9859d235590d588d5b434701a441a4e0dbf0376036580b5491ae17b7075907cf03e680f2c52aaa58d051543a4213e92cac1455a59207ba43d101d1113ec39ba024e439b85631385c9be13cfe1ffebc19295da1578157c4dd525c233cb8985a07481246074487472100511ce8515424e14ab5103e08a7022a01200551a0e56443302b1a7b0c9c7c7ad60f6a88ed0fff455f8f5901cbc0f9603d352a283ed22bde31ad4a114e8c8c7b4320218f80c82067106538337ca51c08862948a15c89e9a856203e122bdc3a2d49e00e8ab9ba1d3708862945349e10af139160e8a856227a6a15c815cc4f280e8d46e661b50f58830803d61267b149e00e8a874642b14f28828aa25da6a9414550939137e1d3487c142b14f2e83d481ca488d43a1e0a2884982841a27ac1c36254c428ab499d18f44fde1f3c0f9a0473a18550ffc524142c0816080e64075c03d483ead1f5e0c3e292003da9158c05984b3601b711b7686de434701a440d240d1b06df81ba00d920dda082601455167489ba243ca524c50c44f4e17b7523f27ef0aea9e9908e7430ab470513f604fe04ff027fc0e4c0ea703c801e7811ee08fb08f194725133e4f4603c922b180fd88ff60b3601fe41e4e8fef28da81fd82ee651b704bb02ea80c288fff42a701124a3b8864a464b2325d0c98863e063f81904190c0c7b032d032e80cc206660346032b8197e0c9f03341430409844b4c03f4a1e51959e51e3185e03b3910ee4412137781869a1e80786426f025ac0fd487e847f501fd01fce0fe603f901fc40fe051e707e729e011fbc869107ef81a6410f63f3e2926885f068f2347cb4d41455149c04f8059ba3bed0b0845c8630308e6428a214550c28b1d56860a31ed0c7c065606679473509ec04f803c33101477dc3ffd61780ece443bd1ae83b9347006330885b03c922b182cd808861e4f0e5ea331064a464ba18f80c820c7b067d03368a1824b4aa185065268d98ca78344a1a290c7c0641032501900a182c75611cc851458eaa10a410ae50c153aba11080c80863e023c21904197c0a07065d81308131ca4bb425082edc87f8927c0bdd059c430a21ff823c650d944cf944010852085b042d0215ca1828c7b43202321d0c7c0641032201958197c0ccf0334819c40cec0cff03428329c19760cdf0345019f80984516e45ef817c00ec2059e059f81ee1172e060e42ba50ef8200a14551674977328af214b014b41ac903d131d6590820baa03b434225a23004f61e1f0759028ab42604a2a5156452706c9122409e020a2a861447ffb45089bea4a7b454d01ec910ee26ef1da112acd9046b1fa430d213e00a688c06077fa15d1eb3423990a2ad12245630909048b84ab3459b22cdda1b484f6027c016100d2206c903708153150c48a5e06eb21a381bd4464828933446008840efa62e40478a52003b590eca8574a20508e6428a214550c28d10d688c01da55a4884f822028efe8473214510c288fff443b89bbc0884061a423c22868140ec90e0a2a87884918013d812d62780569201a441abc06b404c31672845b817e456d49d307ac407ce25a513e650eb231d5464ba1904193e4b4c28778f67828a2c7d5143409bb4280b243856302ea80f4c0b3a5212091709c24479e4d9202cd9a1b48691035601b240dc2482e454ba1531096c0a7e19bb097f83763e91a868af59015d44f49477b33d350ac408860f81051543e714289149c04f6027c142ada19087a6a167051443c423bf9142e50be28608221a7ccc100110ae042a080b08e6428a231ed0c80863e03208333c194e068a1921a14089eac2b18532e0baa03ac9384c9ede857404430f7683a801dd11dce0ac614cb82ea89c260eeb42ba4f6fa84814279158c43249beb4f6f42ba01d64a1228429284bd09585d50f67844313c2c7bbc1dd11dd6a99705d54f41a71dcf998200a2ce90a580a5a0d6481e891754054946c7a1b250d1c069106a3ce14828aa1ff81ffc29692836a2f780e30073a03b081e781ebc0faf03f003f191f7487e544dd025d88d14cf3e442d82b183dc44fdd4a988f9e0200214559f2e4fb042148216810ae042a0202a31ed0c8086424643a18f80c820c860322019580cb00cbe06638333c19de0d070653832ec0d140cc6033f13f210aaa11e307cd01d64a0708ac60d64839581ed4079203dd21c244b3609f6044301dd14f008691035286c915de4100516748886026113f78a054852c052d01ca40f2007a903d8af91c6c728f920a2ad01427cf94071a0408772476721e49174e09f662d30515679f2966c13ed107e0f40077c43dd21cf00ee0a4240d920966e482423990a28859c430a23ff81ffe88771377811080c34847842420281c4976898e4e3982edc177405a242fd012a50b7009e6022c1172109c48584026f22bac14344f6f67f493fc00f40073c12cdc79e828ab3fa10f24879445d3827d83ac817ba0e64c9c2080288e7428ab3cf9114e045604078205808f84dcc9edd04014473214510a2a859c47ffa10381c6ccaa644fb01750088404784503892ed38e60bb705dd01c310bdc85a242dc1d64a6fa81d6423c60f9a27de83d1c0e580f7a0793838589e7c1f0a080288e75d7013ec9081c04820407023d80e128e3642ea32808b360395a785d0fc49f46888626fa93ea81f353e660a2a8a4f026e01d64893e076a43b43d1e891983e680eb209768dc90eda4777a3da90fb4996245d3c819a6fa92d3a61ecf59010b643f127c0048cc9f1a855502b103e680f2d30f69f084f88075711b919790f47263aa8759237232f21b59c14511efcb1d567b84b3f98cc33de90e2a4f7942b1022187bf41d667b6c3e680a28851567b6a3a9c1d3c84dc261eb3d1109e8dace1cbd3d3613ed16920a28bd64042d84ea08e0284f47a2d072c662c210a411be8d3f4e1406a1859d2185511be8d3f4350a1a890d1c06910349036fc0dd00dbb037601b2820980b3645eda2a5d18ce0b7f0bd34f4727ef0514424c0f5900a28885b9d6f4f2d9c79085b1eb24a7187cf03e680eb31b6e0a2acf3b16750e9b428aa27d80ba9165a9c268a4e0d922351d0d4ab373647da1a380d220b46053583558634813029bf814560aaa4eeb456713c789e423a3a2ba615e3260b02f6d179c05e50b7a9748828aa12700af137ee0800851442ce212609e1c852a052b03d3c1dcccf111e94015109de21e8610b64f0b457707a1a7822216c4d124b4d1eb511d682b963ae007cd03da993449d307ac407ce08f183e781f344ef0277c32f211d4e0ec74577cc3d8da3931611d4e07725d7031b6d2751138215dc56fa0a2889eb25a509a2475c1316223c607a503e70239d0a2acea1424b0127009340937276c83a681d2c0e7b074381d200e8446b0120f4ebf6760a15047ac8085b1eb103e781f344eaf07ffb3b28151c8a5f220d88ebc3e4c1005167485c40cec11b6d127c093f075381d70b3d46fbd9d023e1a1f3c0f9a275a8572c1ed407a203c903aad9344f58813d7106a7ac8085b262c2f5881d4e4bc49857051444f593a9c1eccbd64042d861007ac5105e0800cea4273d077487ffa297c10b735520eb20f9e07cd13a189d0ebd64274b01e5098b0885b26fd874687ffa297c9d144e8f442d8f58873971a9a9bf64c2d074da1d200e84e6ea9aa8ce53442dcdfb9eb53d1ea73203e199d0216b4446b1c6c87b3a1dd9080085145e0c2126013d64e6c442b810a8080a8c7b4320218f80c820656033881a08194e0cdf054d1c1e828a335446330cdb61e88870d59a9e051c9a7905412728071b10c140afa436b236b90d1c069106df837a81b7606ec13351394c0f4807942f6b0fff452f86d166aa423580f4c4dbd53a3231ed0c80863e0320819c4194e0cdf0473338f10aaa0a9a03bb23e19089404411eb0047887bba22183bb413109a03345a0c2a8fff42a7017a09c4a8dbf437021b850d1c0d1f0348837581b3c0d9a037b0999517b48a9b02a44ced8200a239d1ffe854e08260c4f59a6c8dd643470365c0d9c0a9b18e4073fd24a4145509380af689a31b2466eb0aee95c50baa0a49a346d0d208d26434701a441a4e0dd6037b03718e90c14510b388fff424c027ac11b4cdfa4327219410ca2853051cf049c1eb5be8e828a2126013d6085b121608db83ff03ff82d541ab958d007dc83ff03d6d0a2a8ffe07ab33724743c351d0d4a8d4e434701a441a4e0dd60370837bca4cc1c826eb4100516748fff42a7012b012ae05aa4208214e014fc2a5a0e01373a11ce8515447f099bc0e38cdcc024e4dcb83b4ac90439f42ea872b513459b90395a18f4c906080288e7457b04b3489a288a7022a023fc0e5888660a41947283d283978080088e65e0ca21a80eb136c211cc8fff467da64150c82087627ad072e03e6136ae67b43a3d0af03e1e11cc8514430a23ffd14be4d8742bf02bfc0b0007d6061703a3d15ee07d966cda13666a841ff81ffecd8f1eb0a19b118fe06720677034180aa0856a45f785de83ff03ffd30808b8f067d218f80ce2068248f3079526b501d200e98074226be0f5884e984d540547267623724145109b004d9026d028f8147e0a3a2373333fd19f4863e066b82a390a8885c5135f01d150ac5342612ec46e643e7014519aa884d8026c828f8147e0a3a267fa33e90c7c0cd705472151152288ed75f3d098310ac40f969a0f3d6213a62426827d46a587ffa21dde65cc6610c948c96431f031fc18f6066e068302a6810fe040042ce21ff81ffe84054a35029980aa4a4f728d7064a464ba18f80c8206890687177b8200a239d1ffe854e1332ac5d90d220dd646eba1bb80d1c0d1f06cb81b381bd40d4f035881be0153631d118e4073fc0820890758e9853a10bc0058a062d22679123484e40c010515427d11a95528e85d205cf01a4421da06a5036001b641b6e06f64d490ed747bbb340c1cfc85e80db5cd008db581dd90bd1318e98c63a3a30803d3a466ba336d0c7c0c8603448343c2ef60e8e42bc0f8683e70100188324c7107bbb3365175533ae0bc013e04a890fff42a701da50ee89b6b0bbf22e781b7e86e04370a1a381a3e069106eb01b181b3406f6054da69084732239d0a2a861447ffa15389948076943ba26dac0bd046a54e950c5d909ec04f806eb21e211dfc868e257e2365c0c9c8c9e4328a2a6c0c7c0c7f0322073fc0ca40666067581a2419dc06880483af4d1090804784232932a1182c0c071344a15900c3488b702c28ad782ce2306d13ac85f867df1c5b0a9283ffd0a9c1b6b0a49857851bac86ec434701a441b2e0a9b26488c8dd63ba32315908a255c3b24145509f13222080288e742f40c72039fe04104e4f09078200a9a250f008776476ba5da90bf208b702f401939193cb1c8031f031fc08208c7b0337019640cc806720208872747a7a271a080088e6467d233ed0cfc863e0320819104d12864e032b0329c190e1b383657051547ffa153809f42947434881a941b3406ec037b0c6b2353c1451987a8496024c028ec147c254c62a23313989f039ee988a4c4a4394930b47a3c39789708bd6b1e8521d31e754100511ce881a0207012080e300e165e78cc39a60aa95311c3730e25736ae1a9794d0e20eb24c28439483d781e8ebd6a6616b2f1096923d6213a64c2b828ab166c743c25d88dcccb4a79e54c254cb130a6836e5308d9791306698343d6213a61305c0f80072c25c229485969529de96924c1703964b84872f0578cbbf52db44a9888e7428a22ce90c2acbf242c082c180e20075c03d483de932c486dc46dd21b790d1c0d1f0349036fc1b540dda132182f6d0bdc8eef42f282edc09b0319842d52c6d916ce21e453770401428a32f6509b004d9026d12d240eb24be5420701c050e00bce98d4b4bdc072f12e11478c95d30af182f6d30fe145429c1072907a3a9454773c3ffd7ac4274c25e5a383c0e520f474b7729454478c8ee745db8c661976ec6da1c372f160a2a952e1bf7051444f5813d23724397a5e0c145113d604f48db70fff65daa3ab94a2a23c643a822edc6330b1b663ad214c410fef44a96f24b8125c2225d88dcccb4a03d932e8d36488d474e95123ed0d1c0eea452f0375863309391636d0514428aa3ffd97164a834775221dc8f3ccab3444fa161009ec04f8064b24ebd0f128eff463f814048d32866a12fb01168116e14d2133e319865710325d1eec8641064fcb4c828aa1d150938fa3a0a2885154277116580f8489eb03a2a1271ec5c18552ba615e305eda5150179c062546f7a349c1a9c1b240c53a9c9828a23ff81ffe8718039d01d841ebc0faf07dd21f014a2a23c64ae98578c1dec8bb705eda515009b031985e8881794179c31bc032525d211dbe863e02c2021dc0cdc478a75c03c9e2cd81ee60ae81b2636690aea88350514426c0136409b40a3f0517828d814744b3d07cf03e680eb31c060802859c459d2185194e08baf2552a15549666484b9647059c430a22ba85f168bdf02f8017c4167e28db060da11b90d0a863e064d011004a9694d60eb24aa603cb03e781f344b0b439903bbd1ed48ac605d5065890db88dbb436f323d590f2868e034881a48151e0dbf0364837694314100511ce8449257ea203c102c047a023e01c810e448e56456302eaa4194c700447caede57ac100108dc88de42330119408b42687080b4ac503b221dd117544ae44d922351d0d4a8d4e434701a441a4e0dd60370837bc0bdcc92a17b74ae224830eeb8200b2b3c166c8b3742c4047588c908dea437b324610d1c069105358363c2d2e869002082524c14fc2a5e080286dc647ab21e50d1c0a6b05350346c08208a7e21db4ab942e202ea8173c05d20bbf243b40dc28691035281bd8364928323a54479e4d92016109564c9041daf31dc4bb5076964b10c5d991120dd646ed325490d1c069206f501b788c902cda9076239e080288e74d9d2337d0c820cfb2514929c42d540f9a23ac92a2c952c881b0240c838859d32a28951e85a9073b01ee52c201f062d540f9a25458397a541c1d723a343a9c0f20079e0793b29c40ac416510f254a29253885aa88eb24a77253d81d4064d03baa4a2a0eae03d9274aa49242ce917540b9e02e901ec91d566c62308128b20b388614651fa2eac0bac0714073583af81e6c07ac07d383efc0c2c076e43bcb297c537a1efa1ffe85552529a1710175407b64575123498ea2053102a3229da521423990a2a8fff58b4a2938948007b64575011005c5cae2a652123259386a0474021d014c522d4b8b95964b8aa158d241291dc8a5e947905c4945949fe42e202ea8943e4a29251601e881cac070903dc83db81ed40eab03c901ec92d54c9a215d4485523a8854685ef01c600e74076103cf03d781f5e07e003e02a6f477b410010b38861447ffb261917be05f003dc2306915d405310342b1d4451b6046e431f0151908404a16906c14560a2abe93459b22cdd09f04648077f325490ae8176a42fc8307d0ca286440d110401459d327b914b40e0f039481e400f520f5a07af03d7c1dce8768528a83d1d5f9f215e080288e7428ab27611036043604370120409040715038c01c640e028700639431b8d15d42f8b0523014901c2caa0a4c8704014473a1455089249b5440f023fc09000736039d039d8101e0816023d011f00e408722620fa29389380855517e783959158d20ca1ffe872c5e7e017a02ca2264348062395927948a5f02c40e5b859d218551ffec934249f1267d17bc05f205f383bdd0f728a5f05750be2c881807c843e0a23794c8688ae06eba5b502b8d25e90ac4498564a83257d932e87e017e78f6e828aac5a509f0498642ce218511ffe8bdf02f8017c40b3c07b84783a2ba80a620c1b4bb8a4e997e78f67828aa5aa91efc07c02181a2ba85bd0c40c027b011b908cc1e2611ce8515430aa3e6892d6858107d783bbd1ed4c43445750be2c149c0f7a42f4100c828ab253992a0c95f58b4a293892c4879e17e787928e9511e7992bac5da0ed28edf5f9f0fff46eb237690d1c069206f501b78166cc64824a92297c7b3c3d991f1ebf3e1dec2fcf0ee9494a03b901d918d1c3baa0a2aa53d43cf03b390f24b16945750b7a1881804f60237211983c343a9c0eb80ebf03b081d880ea08eab528a82ba85f163aba158c0f9a0b3601d6491ea1962247d924601f3c492092490b3a430aac4f40bc00bbf03b93da1877523c9c0ed4a2e49209491603b223b383648479e459b31920920c3b5a1bd4c8f90ded0796059d26c90166e8b366482124181dd6c64846f521a381b1e0dd60b4ba152516fe2f6e0ae8044039c10401428ab21cd8f00c6a544270217c096c0a4662ff0d474352a1a380d220d8f034848ef836e236ed0d1c0691068d81b242926153290a08539243103e781f3448db4473a18550b020582038801cc80eb80faf242a83da9158c0baa243c8598a46021588158c4887643ea1d6491a085c407b3a2ba88ea22a3a9118851542ce2185117be05f002f882cfc1dbe87b86352a2ba814ec04f6060da9a943c641d6491588704039301e781d9c8772642a81e49175448b2189ea375990ee1bb21b7e8dc643470349c1b1e0d2627e948a9438c121563944145591208baa05cf017482efcc87d487681b850d2206a5037b1223c4a4a1b241f4ab221d166e8b36427c016108c90488b42ba05d5e43fd21ee446c1ce890aa395a0f9c48551ecf0f8f242a8f6682ba05d5e442d1d810f8121560a2ac87f427c11a940ed28edf5f170efe4783af8b877b121543ba459b090e81dda0db88dbb434701a441a36976e1dae88e742248c5d94cca8dd6434881a380d2006c9034d02a5d29268432042f811e808f8088f8f310401459d214b00f2007a907ad03d781ebe0ee743b432154359248410f45040045750b7a18818042008dd0401459d31d888ec0c83e4296029680f2007a907ad03d7c359207a24773a1da11754054949dfa6658473a1d64906e8481024101c540e331ca2906a3d9e09f07402158c0f9a02204827a3cc2c5d9111eb1c01bad0401434801b242926041042a6229ac7c349dd00884043e07cf481e87ffa15450aa4858405db91c7a40a265891db48eef45d501b710dbc868e0349036fe2e1c100111cc88e7428aa1855175447e744fd813f813fe0726047b83b390ee49d1c585e21798149c04f6027c01e191df6c7f2431f031ec0ca40661033a033e80d120405423c2104408b51f3e0ffc0fff433881a080aa28552527b816100bbc8b3745ab10ed82002239908844790421f019c50ce4863e063f831ec193406520330819d019f40689064f0101508f084110242022bc8f9e08ce08d908e7428aa1855175447b844fd813f813fe0726076721dc93a38b0bc42f101798149c0559458b82cd91b7490ed468f82efd126416710c28c79046732339d0c820c860647032bc0828b1c60487a16108f30479e077b0186918b60c0723d0216e00b44a54b44a789bb99b986c9121bc74a83648100c459ba2f3c0bcc90da1ffe854e022481c810e44b17663862c1c06ebc14551ffe855142a921610176e05ee46eb237690d1c069206a381b78166e8a4e220f9b248200a14558d4ab1765332a29180a480dd646eba37690d22068e068f81a480d2006c906f501ac40db006de0a4981041166e8b3642a622a5d08320a6b04ab848b635242ba88ea215122d540f9a23ac91d591bfe0eae4b360eab870781e892cb83d1e8e988719073b01f052be81ee608008cdb54baa32180ca091ce2d54474623a1a1c100f2496511e4f071007b5259447bd51ca08e7e07b2472b3268828aa2ea82ca20eea6181a1cb00ed49d2a18bb2293809f00dd646ed23bfd0d1c069206f501b78166e8b3642c2119202eae3dda0e1284014473a10d810dc070163860700828aa1ff80c9c0cd70338819e819fe06820342823790a880b9703d0a307d17544308427c01df92ed4045805f74705828aa2b181754317658b4a29180a48a82a0ffc0ffe07ffa1779289414510a2a859c47ff03ffd8dcc852902d081c141c9c0f1f07a703d3c0f5487b044dd027d80ba843082305a15e815ee07a1474322afc093045e6483111e312a62386e36f4145109b004d90380b1a943804100111cc886a2353215c81f2c0796028a3108511ac04982363a38e80e3c075103aa01d681d8cc6b302bd08ebc597c24131d5546bf51d781f283a18855e039701e5448206fbe1ffe873c03d881f641cee07e1079f91acc0f848abe0df7a902028a415883a189b2446a3a1a951a9c868e03488349c1bac06e106f797b5854db1d9a3450f9f84cfb1698200a239d0c2a8fff42a701895162c8b1f18ba2245c109ca82a11cc864a464b2325d0c7c0c7f032081948195c0c9f22e423c082b10578c2ba6248348e5051443cb119c5092c0498051f119fd1c9e0754078f01ea22a2518b80ba84679439803ad81e5d15120a2ac5e3438f039e913ec39ba1ec5a157a306c14510a2ac665424e0c010475e45a70743839e80ba8460b426cc54f828aa3ffd8cb2855e055f02afc68a63acd45d38cc146a7cbbc20803051443d3118d109b004d92328214551db4c64b1ddf464c6324a14558c963a7e0e9d192613ec05d4627f05d48c8308e7430aa16200b120625458f89078244099e828aa27d8883e3d8f5cdd02b188c6e88d6076bab3203bb50e1c88441cfa7ad7114a8c5c05d4231803e5a305c38e80ea318b215f6075a8c1904004473214510a2a859c47ffa3e588c18893b024f01c78737409f602ea01d597b1ec60d446b118400e9c8877044fa1929192c863e063f81948197f0ff60988088616640e9fa1fb0e7a82ea010010a28851542ce23ff81ffec5e34295029580e0a0e0e072701ca00f1c0f4e03d522cf80b4039ba04dd027d81e8c8abe22f7a125809303d8f61fb0e86a2f30f63d158c07a162f3a1904192e0ca7482507fe57d90515424e08ebc743414550b38861447ff03ffd8b9885d605d7818600c320e26038a01cd01cd60fb644dd027d8737407be455f10e140f6c8ac68b2d11e3070d8145513ed170a0a288fff443b011600a04243e1bb4c4f6080288e747ff1168908a00df7039281cc41cce873a04078205808f4454421f89107d8b4e088603962f3f065f839b15c5ead1300dd8b6010348a0b3828aa1270475e1c721cac8ac64b3304004473221a88adc36c422b801e562cd41271eb5c95318a88459542af0d8e5ec7c95318b22c3f15cdd07c0a2a78f63d0ac40ac60b5521f000ed4c5715e888c6610c948c96431f031fc18f606520337019181a0c1b3a22bd90fd03a2c100111cc859c43ff03ffd10fe04410202ab98057e411e262d23baa1ffc39bb1ccd0fff42aa82af88aca87381f3230fc4110c31690e43254c428ab15487b0e455822a211569093823af22a7a1d321f8cf63d158d155e0facf6ba8aaa43f11daf455044430cab877b413108a9f152e87e81d320a2a8496024d0ae05b1ccf63d158c454721fa4423846b022185f0e1dda0a288496024c028ec147c1b4443292329d0c7c0641066b833ec27ee84014473a3ffd8998450b42af02afc8a22c4d0227c1148889a288a7022a023fc09000736073b039590e788ba7713104014473a1455081c0481024101c540e32080e047b01c251c6c8e16624fa2e9c13ee04dc64910e9a03a103a581d0e0748073db4cca27f01d281d340742074b03a1c1bf60748073d81c700e8a8562137429c9a268113e089ea8719073b0f5ac3e0c37fc1c7c3d6b1d5d04014473a145589b644df4207010d810de0481024101c541c6c8e16624fa27dc0ac404dc02ea0e6c5410a8509279519d883793d6b1f4723de81e4f0fda080288e744538115011fe0480039b01cf179f805d471313d6b7d4d0714073581eb07ace1efa0b38861447ffa1554157c44bd42eb02ebc0e280e6b075f03e9c1f7e074a61c2c476828ab11cc8952074c074da3a680e840e960743837ec0e900e7b038e01d1187e20ba7056301cf909b809f67b1f104d03ac912890e320e7603dca2b19f5341455893a09ba8929071821f887008473a23fc09000736072b21cf16c028ac605d3b44c830ab1241188c071588ed04014473a14554b2a44764207010d810dc086f024081c6008140709471b30fc4158c0ba70380282150a441e3555c3274710d2205e606f31e349f5330fd9158c1e4a0a82446945ef01c600e74076103cf03ebc0e98c3f67ccf051561f890fe423c6442f427d0100516748f9a222482ce90c2ac45642d4017c817cc0719073b0f9b43f34397888a48e3642ea444ca21b21ea40fb4a93e42ea062f46ddc10051674c443449f024fc09400ea703ae01d89f66422188864443c470781ca40f2007a988774434887543f07d1d441f221b21c015f9c1c067d1cbe8487e10eef58b48eda859d216a052ca3bde0a2a8e9b474d01d081d2c0e8706fd839ec0e38073e44fb01750110c2f8c1cfd0e8e457b8f9f8200a207c0e40b13f0e4525a41d8f1840882f2de86206247387ffb103c151cbd3a4298bd12830a2130863e0c8260b388fff5e9b05468327219410c7c0c86067d0336c3080f4ea4ee80442023c2140808b0324358e30286830d4c7c44c741ab00dc213fe098319d814a52f9014cc42b18209a051544dd03e6a1f841311ed4c10010b38c387449d812781c74075103aa01d680eacc3c021f0a17502efcafa2877b051461eda136009b20e9f53de874ea1e6023990a288fff42210221808f08e9f432929ef40c7c074e4325032f810ee9cf60a288fff4497821d8113e8c96463f832fc110c0e9f53de89d483a7410a4873643af4473a2f582efcc28146dfa1b850d1c0691035290ec5092442cd120f42d8215542988837a9c780d220d3706af01ad00d800db7037610e90110c3a7e11ce844921a40241d86888489048b0fb3958aaadd211ce85d40837b02fc4e3c06910613236dc1b76438b423c906d9163e0926024a100bc238c239d120ec07113e8434483ca81f321b750ddd0c7c0c7b032906d1063aa8c96463f819c808008fff422009dd086de10160a288fff4325019c44adc892f13ba069790a62154a8500860a217f81e9a1b4cf591f53c1cb81ece87a503e510c8c7ac83cf9444301dd90c288fff43e70fa9d08522746463da19010c7c0641065f032ec0d1404c213de83b5d10ee26ef0837a9e2d0c348691062d836dd3e2c239d4f16849113e7a7c58473a14551674861547ffa153820de869106af01ac80d7c06c006db836ec1b9e06ec037b014a1863c418202ccb045d0b14048a031a011c90bd886a242f0a1a4816d40d5a201d08860ee90514426c013641daea7bd0eed08e756920261c63244314448b812200b32bece58cb31a98473a1855099c84cc42f00189518d4059942450fb3908e4a98086030514426c013641dccb1691d9f0eea58b4876a98c90255d8cfc100511ce8514428aa2ce90b880bd62156211e4090842d2216f214a40a58052e072781ea01ebc0f4743d130acc7c3e84d8026c828f8147407685ed3814200f4885285ed1a5b506bfc5df91b7e8dc643470349c7a7e08e7428aa34fc1afc047242448528a1682393e166d0b30857c1ac921650615830aa14a42efc8dbf437021b850d1c0d1f0348834fc0db8069e06db0f92e0d141f2885660f77428a21f387c3e84d803d305df90eec94d952f108e653a3219010c820ca7023c211087bbc1e98853288e7428aa2e782efcc281437021b851a3e069106ef81be80d4a0907458f8289808d09dea0d1cf36a850e08e742e905df91b7e86e1437121a380d220692034e034fc1afc0d86036a01a940dec4253807d08e761418241d57361a9611ce8492136b177e83970100111ce8615612a214a41e9c0806040383d190f6085d42135906b9836c8926058f81250805e0470540a42518473a11e409080615605f3074911cc861547ffa31a820dec13b034883b3d10ee0442023c24019194c863e063f819c419d49d0e0f95094a1b4f092e0f9d092a20dec0bf03488309d0dec40380c4b404d120f0514459d307d909b004d9026d028f8842c8bd605cf017487c8e05aa46dfa1b810dc286e246e321a381a3e069103490349c0d380d3f06bf036180da80d3606b3836d81bbe06fa037b0369c1a4c285a028aa18550ba826bd43be21dc152f027c55278014a1186c06080284041e5809a31ae0f4c420060ff22c9c841e412c60e886158473a246c08f20494058f82498805e0471540a011c108524085601e01d9159101da60ef8b1690ee108e760fda11e60db418558106c0b720ebb069a042c239d0a2a861547ffa153883380f4703e129484837641c920eb1075c120e8d474352a35390d1c06910693835f81b5e06dc0378837bc0a50859946132309d532a062a162d40a5835108e7430ab0740120ec150431941a586a3a1a910d1c0d1f0378836d880e2309a11ce8515430aa11e4817e106f60db2309d0d220b1f036001bd84f8e420e7ad2f47211cec1a720d5906b90928106f4348835e80d8006d906dd81bd8801c166611ce89074c5e86a58473a11e4834840b7810b06154633102fc6134185518d504b211ce851542ccb045d091405104fc908e7428ab01888106c1816031a36fd0dc08dc643470347c1a4e0d3f06bf01b701b6c0d261f239061c0a508489830708e760c1016650914292508e53e4b0c2b412860b281ec420de86910360036dc1b9e06ec02c92239d0a2a8b3a430aa3ffd0a9c0c3606350319c0a5085ec4244814200bc2bdaa45b5010a44ea8403a0a2a8b3a430aa3ffd0a9c412b461b018c818ce0c2643792379947768d1f0348814201b9c06ec02f6217850b4b02fe82880c2742c9214550c2a86da46db21a381a3e0d7e06f58fb34294414550c2a86f146f321a380d220dea036009e4c312c185547888b3a42f0104a50d2206e106f303099184e85fc02d52164916fc2cec0db5412a20df3f334348836dc2c9410050a2a8b3a6060a14b00a5c05a505a701ec581ca40f342911045d0d220de6061330450613c18551b7606f64d9d0515430aa1a840d6c06b906d581bb80de03da3207e816650db886de434701a480dd00dea06ed018950c5005ec42f4a2878304c239d0914058a0238211c90c0290f50272a25ec12acfb4e0a2a861553f0100f90c4a869106f5236ac0ddc0de603470f68c184e8d7e81a70515430aa30d881a2409302cca36e91b768dbe468f81a441a4e0daa06ed837980d843da30613a14a1141c180611ce8515430aa31980a200c264378a37990de8868e03488349c1a760dbb06a30f4242ccd02f87f56fef27cd4100608028615605b90215814a8c661f350c26859d218550b140599436e236ed0dbc868e034881a481b7e0de606ed03099184e862802fe075042f64239d0a2ac09302cca1b711b768dbe434701a441a4e0d3b0350837980d840c2642942181809129f9211ce85154245012300a508d7e436021a380d220d3b035083798184c86064fc906154be986258473a241d1a8e86a44352a35390d1c0d1f03488349c0db806f1034f036d80dc20def2031901c0837d01a430ac10050c2a840c03d8a3099184ec06843190592830aa16650c52062548f028139f23977e8473a246c08f2402345eb017500f62177e45cf01b810dc2a6d6468f81a44124c046802490377c0df406080635c03e8473a14550c2a8b27058f81250124c05660312a14a108e0a81403150283c468a231a1b7610f30b330515601c014240bc08ece0a2a8615431502fe817f605284463235fd1a3e34ea0a2a8615469fa1a851a8c868e03488349c1bd406c0037a09f20312c239d0a2a861544bb0ffc00f749ac90837a1a441af406c0036c836ec0dec400e02cca2c7c092809260312ab14429442ce90c2a8fff42a7100044dac26d806132309d0c520625458b21814d65c239d0a2a861547ffa1538119e04921366814a121e68c264613a18b00c0a0b165ea382ffc50b4239911ce85155fc721a381a7e0d7e06d781b700de23fb01fd8841bd0d2206f61fe6210a44e8c88560238a11c918f686404e1882498092408ae031f019040b328528432b0329c0898058402803232859d218551ffe854e1fdd816657f788c264613a18a450268625458b2233c0c0a3d4f359708860ef908e7428aa1855163e04940493018950a50850913f6bdaa84430ee7828aa14440a50bfa803d30a51d0d22043e56bb08e7458f8249808e284291fd00b2244f7af6aa0a2a8b3a430aa2d380f628c2653f6a14180a12062546f5a1bd91a3e069106bb0377c0d6c2b920c1308e7428aa346c0d3406a9035501ab81acc06e806ef037a80df23f4344cf814447ec6896b04b70fdc9163e092603048fbc84f16847143d8a351964fe309a0c2abf69461b09c110d220de60837a1ec50c12309a0c2a862545e7831ad0f4c2c890c113ef34200a239d0a2a8615459382c7c124c09270312a26b909a885ea04c3213100a122fce4294210240f628d7f43602347c0d220d3a037c01a840d580c5a42382bff817f4231a11ce8b3a430aafcad163e04940493018957e6686911f99217a57e580b4e149289c8d35ec1e98837c14550c2a86c00376014a118ae17b27e322cea0a2a8b3a430aafbcd7df63f000837a1a440db20dbb06e781bb00b32bf1851e6a289818ac05ec42e005e98200a2ce90c2a8fff42a70112421e68c36058b2fc0c08900410424aa22fc08d00472425d2f574168c05e402f085ec8200a233c084c125608028515459d211240818fbda0a2a8b3a4224810b8524a844805a705ae825d4fbc50f4ca496080288e7428aa18551ffe854e02602fb391aae86ac46ad2347c0d220692036c01b001b7606a206f38166508e288cf0249014a10c580b16445f815b808208c270f6306ac0837a13010ed084297b5327540981062a0c4b0515430aaf5907d4e0ec742ea026e823be8d5646aba1ab11ab4868e068f81a440d240d6606f501ac41b760de70613a30997d5a05994319018950c50062a04cd0f6a474f418550c520625431883198135459f23080f87e0ffc3ea247e3a43203dcc1ff87d3c879c4864079289fba9c180a2a904d1f4b0fa4813743e65495310c81edd08e75ecb06158352bd319e968f6a837b0185547aa41660a2a87fe1f420f9b90eb807a903ea03ead0fb004fa79c907fe075381e401e6e079c479f0145509f4051544dd3cff828a214550b88184042e50f591135e04d8026c813e80ee4b1691d9d0f9e7ccf040142ea018494db0a6cd44233d5487cd0f985ed6cf98c28acf6a471fc13e81374f96a0ffc075907cda1e980a2a84fa08f1be4a8473a18550ba40b9e0bbf243b40dc086e1536b22cd91a3e06910493036d8241e8c6a0b250f7744430f9183bb417503d8c1748173c2947487681a440d4af4c20800851442ce23ff81ffe892e0497828dc36889abd0329232990c7c0c7f0322832f80ce20cef033d01a08735a8a7602a1014e8080a9c3102d1215d9645e0aaf02a8a93dc392a941e0a28bd641eb10a5297ac23dbb431f031ec0ca40689034606d102ee631d5464b2325d0c988c7f0320832180c8c0cae0339033f81a1c06681ef1228b8182e060c02200100111cc859c430a23ffd080a843a0298815150a74044202d1211e17bda041442d9212180bb83de50aa3040042ce218511ffe841205af0c7180aa4861a42ab02ab83184239934b8840047ffa21d834ae88e6428a216710c288fff4298815150a7405a25ee501051090c048502aa214850bb80b5b087a061a8200223990a28859c430a23ffd08240b5e02d80c7180aa88c1a430d2243818bc14860800851447ff03ffd0c940671033d095b9125c092f0d5e811005a0e10167b521db20a2a84fa03acbda883b82f41c7ffc1e99ecfc3ffd14be0ae6145dafb582c48117856fc18950bc816aa0a2a87fe1ec583dfd7b1208e7430aa41bd0d2206a506dd81bd8166c8b375253a12512544cdd50d2206e106f33d84828aa26e9254c26d8110c1dea1ffe8f3a1e838766859d2309d184cbd701ebc82cd9166eb24d46f521a381bac75120c2a86dc436f21a380d240dea06ed018950c5017ba0c2a8632031882cd920102f6e0f4cf59e2cd81e8a0800bd3e7a0d0f9e7acb05f918373d2f27ef067e53a7274c9e943d339e840fff87ffa297c0b0c154608028d3f435121a380d240d1b06ad0104112ae403a08028de7536c21a48109ea54208028dbf46e321a381a4e0d3f06930a495e7b42ce94d9a0c2742ff016a91b8cb188469383499492c12c18d6c167109508b3b249b059c47ffa151952288a8e453b91e198eb0c1e866baa1712b5436ec0deca5b20ac407597a0905154cb1249ed1b768526257d08e647ffa335d19b4863e032081948192e1b44022092058b3603db9e8543ffd320e8439021d021d810ee692a33b004bc54cf012c07a0a10020ce28672431f031fc0ca40c960da231988b36353c824527e485731908843bbc0a94cf0a698202c145509f409ba07cd0f3d5211e8d7e5e6e86c083ff039bd0ac41cb21eee87fe02b10f9b89c6847287cd0f3902bc6f33e0f4c0f9e07cd0145579cebce9027d01d080e90f3660a2a84fa1bf70796070d8f3650a2a996243a421b711b7689ba024e01a380d22106f46df977e828aa574c2bc6188c4c1e8293c09381b24473f25df8e9541455137404fa0bbf24a982b90100111cc872e1e22021a80a288fff43e50f15c0f2a3cb8428d027ac78328abf13a88227d4e98e7a278e83c1947ffaf2104d12bc8d431f019480cdc0ceb067d01a24153405640e8d823990b388fff423c26fb9091c091f048f022d814cc3c49423721614193c8651463f819100c8c06720677033d80d103bbb02b625ded0b448c1602dcb4278200223990c9c08de4237222d808b2083b024710128200223992ee686894345234590c7c06410322019380c800655046f211b91076048e5109051447ffa2afc113ea75113a601929192c8c975cf4218f818fe0641028e0281c0a020504065d019b80d120cbf033901a101a1c183b026102a684eee3b424875051447ffa24bc09303c19455f81e540800983b0da229d44531a8652441f120787ffa2998116c08de4a180ad6828a23ffd157c3c3a451d827ac113ea445783307b4457b0e8f9e0f0227d0c948c96464ba91140c7c0c7f0320831ec0ce40c9f070d01e541ece88e6430a23ffd15ec3c2242bf016001d1ebb4a0aa33c19446f29a2108b26cd20a28892e049781260782e0f67457b0e8e82002239910d404401e0881e55e05c23990c28857e02c00a4746d5690d64ea2e31211cc8514430a23ffd52d23a2144fd01468146e05160503814040a08254c5dcf21578157c0abf0df781ff877d03bef03b001e701eb60fbe1df307e487cd0d14c0f2c07591df4aef803ed4ef81a4bc1ff8693a3f1e0ffc3be00717039bc1f5632931edf0401428aa3ffd0a9c3acd45d38ef050e20073207bd265890f04bbb3436e236e91b7684f903470347c0d220d1b06df8361c0d920de60a06a309d105e0bff05ff05388407bbbf828aaeed5ddf4d510473cee8c0e5836396a7d0ffe07ffa2ee8129c0aa748f684148381213e5a9fc145516748f7a4cb121e090db88dbb427c81a380d220dbf0364837980a928c27453d96c58200a239d4918880f023d32fc844fa1929192c8c97431f031fc0c820c7b064d019480cc206660337019d019f406890323019a80ce40cf6064f8336875863b2b4df78100111cc851542ce218510ffc0fff5da0026ec768a8afb02bf02bf80b00070e070f81cc41d6e0f2f03d403e981f548fae047581ed10fb287815bda21545158c0ba7027c82edc1774363902d12d82c0b700e8f5da52ed6408d885680413053482ce2ed4d0a7805be05bd013a4467410011ffe855942f1020ec17ae84054eb2029987c3c100111bc846e4413020ec202c100111cc886a7445059c53720fff8200223990ffc04500228811480df80e3b03920393c0e600e6a073721ce40e548e77423602b18174e0e375b1cb60b87ff0eb30764286fc039201cc01ccc872a473baeb1072bcec7d37de95320b3887fe07ffaec504a988a9a1d8285aa80aa48bba1d7f85a283ff03ff808680df7037f038180e0c0e1e0388a389c0e2c8e2f038421c292d54923211cc87fe12a6211e12d543af75d7b01f980f6207da03d003b1c0fc887e2689d087e4bb3051543ff016e075c80f7e03e083ab81e8e0f7a0396038581e4e0f7f43d9217501374353e59b9a2e49d700eb790e2015cb1ed507040ae587928200a239d0ffc3ad3440d810380e2a0e2e438c823d80ba8e2f62b96299a47b703aac0f4407b91a9d353c87ff02bec1c3e0f2f03e821ed10fb287bc42bd2997828aa1ff81ffc3a271d5422bec1c3e0731075b83cbc0f5007d047d303ea91f5c07d943de21e056f68ba1702b1013e4176e15e30ae98e6e06c72e6de080088e6430a21ff81ffc0fff430d2316c7508845002288114808ec06fc071d81c901c9e07300733239a81cdc8739073ba395d08d80562071bae98815ee0e5a4af18574c14be39b809d7a1610b9ac3ffd74c23a7d054d0c7ec0b38ba661fff04004473216710ffc0ffe07ffa10d010d60df7037f038180e0c0e1e0388a389c0e2c8e2f038d21c290ac43a62070ba297c0aa48544454722ee8dd3c2bbdd25c1ff81ffc0fff42b90e9250a620a5f0df7210d01bee06fe070301c181c3c0711471381c591c5e071a43852385d0ac415e30b7aba2987ff03ffd747e13af454d02c3d159e0552426301050df74100111cc87fe07ff03ffd0868086b06fb81bf81c0c0706070f01c451c4e0716471781c690e14855142b10578c0b0815d31cdc17358200223990e5c086a1c6b0697047343ffd6c7c8541055f8e6f10ae43a0e5d0783868742cb9ca0fb30f9f52a622bdc0f2a3a1011f98e8e966085149ceb0e7787cfae72873ac0e1a12a6216711ffe8af703ca89d3073e6089f432523259192eb9e8431f031fc0c82066e065f819c819b432c945bb0151114be6d1a0a28851543ff0125809300e96073d83a5d0e8a89ba02b11c6c820023ffd0c948c96464ba18f818fe0641063d819b8197e0672066d0cb25151c85464298829dc202c100111cc851447ff0114408a40e66457b838dd0930146c11b519d8151d08e6428a218511ffc0fff42bf016000fa08aef057b83e1d1d1e8a5f024c1262839739a9872ba15882ba6e6c631202cea0c2a97354bb322f5d0c520bfe29c1051544fb0175013747baa1ffc0fff4336019e0d7ac14510a2a8b3a430aa1ff81ffc394242d4016a40be40be602fa018800c420622071781c641cec0f3b07d701690186e0fc747dda1f994e98395153f28e61109300e9a44fb8221871888ef742e2026dd4b2c23990a288515430a2227d0c948c96464ba19310c7c0c7f03208321818f60652065d019d00d120cae032c832fc19b4067903340221809840ef752fb0997d4dde098e4264226dc0a7438c0030d21284178c09f602ea011080c24a9655c11211e11bcc89e60348812a50f089751589f051547ffa15380f82856204fb01750137406124379237991a3e069106e701bb08ebc3e680eb204004473221a80f4c051543ff03ff871d88afb038801cc81e5c07d147d5a1f6972560f7a42b10658913ec09ba3dd30514428aae479092c0498149f21d211b7689f70348822181dde91e3528f08e6428aa2ce90c28889f4325232590c98863e063f8321818f60652065d019d00d120cae065f819a0110c04c2132fa3bbd4dde098e4264216e00a7409b7030d2c010178c293e422101b711b7684785c1121a380d2204ee06df837980b5485d00613a9efc17fc07c44bb80782820023ffd718285c41c6581e54113e864a464b2325d0c7c0c7f0320831ec0ce40cda1c67ae358110c265f429d0a2ac2a2c100111cc861447ffa15f80b0028ab0aa338c303ff01e804a421f920ffc38c303ec83cfc0f4007e45290a22193b741ff80ba83e6e1c36e2e633b020911c5d322c828aa26e813ece2666fd81002080288e743ff03ff870c688a7022a023fc0e4a07310733a39bd08f4047c039e29d307128072c42b10e260113e864a464b218f818fe066e065f819c8659285b811f28515c3dd27bf60a288515424b01261a5c414510a2a85551c43a12580930071c44fb811c1087c08860391226dd5b4c14550c28889f432523259192e864c431f031fc0c820c86063d81948197406740344832b8197e0cda033c819a0110c04c2132fa1c894dde098e4264214e8136e061a425082f18088438224277378c83ff03ff86fd407de43ec83cfc0f4007e453a60dfed110c08e6428aa18510ef889b71c0f0227d4bdca56a032523259192e864c429d018f818fe06410643031ec0ca40cba033a01a24195c0cbf033c819a0098426ef04c7213210c3484a105e30110808f0b82242770100134ae851447ff03ffd0a6226eb02a2215d909e00f1b44b58477d2cf406ac4348ac4f82002dc6108800412080b0514428aa16710c288496024c014800a301b4453b723a6d0ca48ca6432a219550c7c0c7f064301910197c0d1a032f0345809f42947591a813080d22043e02d129bbc56ba85b902dd09d6030d41f090ac415d30af18dfd5092c62f20a2a889f4325232590c7c0c7f0337019c81534631633b020916f730400428a2167127eeb6bc03ca8227d0c948c96464ba19310c7c0c7f03208321818f606480329032e80cc006610333019b80ce80ceb067b833e80d120646065701964197e0672067701a10193e065c066d019e40cd037a24cec0c9cc289a85a2427a0277c6f5037af4258825dd09440405453b9af78473218511ffe857e02c00aa6828aa3ff864588f2f03e823bb965241ef211cc88861916223a811d60440497304004473214510b3886145b9a213b80a3c0a2e1bbca221823c625f6026101689131c853a02508de310afc058009331a578200223994a988442023c2695d1ffc0fff4298812984dd605444b72815d911ac23af1627a1a441bcca22e11cc859c5b6202a684a98b2c942dc02cec6ec293d54200223990c288ffe07ffa11d010fe04054298893dc536a061a45e382c69a13c23990a2891e3026109bbc131c84c8425082edc6e8a84741ba9012a513cc17706dd10ffe07ffa14c4094c26eb14da85b94478c0b1a07bb2d09d3ac805e20bd904004473214511ffe8478448d8ae646e6c89e602b202fd80952853102090aed921fcdb816cd61d0a0b38b6dc08f1897d8098405a2537782639099085b805db8100111cc859c430a23ffd6e1c853a022001108080a85310209015150b72371842bf016002a8c23990a28861447ffa186908f0890f454f015650c5ccab6080088e6428aa3ffd6d88254c454d0dbc808f09bee448f012380a621266420901298536a05840236026ec6dc084ea03a123c9d2dae049c02b107ba459bc100111cc84740443a1008107604a94bb80dba108b011b20a2ab6e043a121dc91e4e879444fb87591321c1455478c3642424e07458200223990b38861447ffa22186d880a9a1964a110410fe3216023c210150a6213bd42a9293dc090c061a420a22f1c098a31c209a3051547ff03cbc0fa087bc42b1027d8137492560a2884960497024bc09300520028c028ec0f2adab20c948c97431f0190419f40cda0cec24c883e536a2820023ffd19f4867e431f019100ce20c87126e0551830a23ff81ffe9b4453a601949194c8ca7432a219550c7c0c7f0320832180c880cbe066b819c4199c0cea033e034680cc4065e0338034586cfc88860a0e2cb251534053114da893dc0c348bc7534f059c430a23ffd0984098e5377813210c348bb705dd0316c0b4485b8028aa478c6cd2b66243a1227dc20de9ac6211f051547ff01d250ef089f7167bac7f8837c10010b388b3a430aa3ffd478c3642429d02f1834bca76e42530209c0b7409bb0318291c0162e05580b6b815450b080599537121b710d22068e0370837981bd405aa517c8c27828aa3ba90e8a89f6591313f74200223996c70086a6c0536210a2b04004473214551ffc04500228811480df80e3b03920393c0e600e66473501ce40e548e774563015e8174e360a1b0f2d881149ccfba6c16361d1c6f248c1caf051547ffa1554157c089f432523259192e863e063f8190419f40cbf03390327c08d884ee04dd333f9b028515828a21455092c0498071ba27dc235a89b74f8535ff4a9904015ac808e7828a2d4ed19f48cfb433f218f80c820644032501958197c0ca706438d6f1092c092f024c014800a3016b41ae70d7986bc88f3b07d71b44875303adcda24d73d0aaa35dd456306b240f240f6a6baf35db5a6b07a29aecad7187b54d7500f240709072b0d4d43dd41e5436888f2f03eca2e9da8645aa9ae641e681f4c6d126b90079207b501e89a1c4d3586b8ab4cb0fb535bf0da2213f01c0e072514e48f26870f81cc41e5ece7a1ffe8795044fa1578157c043e1ad50d6a115f60e1f039883adc1e5e07a807d301ed10f789bef491907b94e5033ed87cd06fbc68a607591ac40d6856ac03daa6b3a870403930d2fc3c94d1396b34353a687104014473a1455174e358e1a66227dc689835401a67a229c08a811c20a2a8a4e0527812706958071c403b0515446b0d5f1148e052505270293c09340937180208ebc617ad13a11ce8515430aad4f16ac0354b427f027fc0f408f2745d38d5b80ee489b73a3b0400447323ffd0882087f023c21015367008af0487a2a7c099284a1025316e582002100511ce861542c102c1c0e2007320cb123de90db8868e068d81b3815748ab742f4014f81dde8410443f90e58200a239d689c8ba71aa10d4f9101e047a197e072c828aa27d80a2a89ba6959051544fb346283c9347d95dbb52c828aa1258149e049c11d78744828a214550930074444fb822180ee889b712cdac69828a2d295092c092f024c014800a3016b41a4e81d641f34351603c903da80f440709072b01ed00f2207ba593f2966da824d4480e780e3619208e9b85d381e5469a6b4d61a658d3040a2ab504470f81cc41d1e89f7124fa26dc8d6c2ce90c2886154da221949194c8654432aa18f818fe0c860322032f81a34065e068b06979110c27184261016e00990a6ef05db8186923c60c5b05e3017b91bac86ec46ed21a380d22069206df837a81bcc06de02d521895166c85fc058b818410c0418c21c1e072919208e879a6821ca40f205bba6996d30a0a2aa49f44dbb4a7838e34b28473a14550c2a8624038801cc808fc074844fb917c9a5f21c100e4c32410e8504014473a1455696a88a7022a01c7113ee344c08e105155a58227dc1bf629c90e8b11e31a560a724493e1d16080288e74407023d86490385a539211ad0e8b0fff43ca8d0d8113e8abe021f06fbc6938b3ed0f73075907cd0d14c692c07da03d0344e8473a14550c2ab47e4483027ec09fc09ff038201c9811ee08fb061d81e491e4e8ba71a118d140137410c80aac8550c3a3a1ee964c7342368f90f6a687134240200a239d68e4880f023d039590e588ba70a2bb248828aad1a1148e05250527812700934093711d4037ece9fc100511ce85155a1c22e9c65ea0515459d226e866ea8691034801ab00d9206e106f30524c184c84c142a622db9a20c1ca40f2023d30f6305154527ab8483dd21cf1954434fd0d428d46434701a441a4e0dea06dd81bd0166eb24d166d0401459d216a916fc05c105eda1525152e882f3bd50709072b327e832523259192e864c431f031fc0c820c86063d819481974066e0344832b8197ecfe60c2886890346253e99c80515828aa1498149c341e44fb07da8200a2ce9682e852c052d01ca40f20963e47ca07ba43ec81cf00f400e361a070c75453921f0a0c948c96464ba19310c7c0c7f03208321818f60652065d019b80d120cae065f819a80ce40d170340034380cd0ceea0cd40672068b81a001a1c0668196226fbc67da075967750b770b450a4f403b04014473a14551674861547ffa15380b5005f205f3018800c420622038c839d80b4805a6061b818780fcc8ba7030821bc50de48de646f3a1a381a3e069103490351c0dd00d8706e7036ec0dd806ca0d9201784166e8b3642f722f5d136e05e9458f01568120e8549454ba1624912c3e6808028515459d2ce9d0a580a5a070781ca40f2007a903d8a2e9c0a9286c951f281a4413741d3f66eb051559cb22bec1c3e0731079781f65174e09f6673b29c90f79051547ffa26e864f41d3f03de22af999fc14551ffeb30d42aa82af8660ece3e137496560800851559b281cf00f400e3604dd0966c670884f819a10785859d2cd990b7033730d920cdd50d220690035601b240dc214930260a153116dc16aa11ce8dbb49350b3a46a3a1a950d1c069106c7837580d2006e102f72524c0b5485b40a9908864cbf08e7428aa1855174e23e519a6a27ec09fc09ff038201c9811ee08fb061d830fc648209ba03a1276c9617a108f4ee7a1b0523887756664211e30200a239d668088a7022b0203c102c047a023e25998443013090f9474fc0b388b3a55f18ccac0b4485b80b4ba1a381b7e0dea02d527f7c166e8b365926a3799535a869105b501bb02f7416711ffe8b5605dd01325094205b114d6815510b08c8fa08028515440701028137409f63c8f0b3a4f1a21bc51bcc8de7434701a440d240dbf0376035680b5485ee45b5100e854d025d80a2aa9b219548cc110fb489ba04fb25958200a239d65f688ff0407811e80e58873c4a2bb2808200a239d0a2ab2c75978a1204101c08f6070b226e99404239d0a2a8615596d227ec09fc09ff047b823ec18760f274aac826e813ec32410f6d017b917b6a64315c207ba43ab2855a166d0400428aa1671491809ba04fb0c9043a7e2be307752cb2c64be85b802d12c8bc980c14510a32ca460b38b2131fff07a0071b0c9e83e1414550f240f6e075583da80f4407b90384839580f6807ba44dd0966c13ec1bef19560c9f94952055503a2222180ee8844257d30c5f0a43051545270293cebc42ea995341f091c6c92320ffc0e2e073781d800f380f5b07d583ef81efeb27a428a21ff80ae43281457706fa5145c05190bbd8f8e993d0f7f84dba5158200223990a28861447ffa286c0a1c0478430d22c3817760c4f58e321325154e8412637d07fe64fb32490a2b0d270de929c90f651be9457b0c90c74bc579c2bc614644348240dd0d2206a536490fff45dd02518264c3da90a2ab24103a42c90c0fb4857a04fb1d5394e4a574c2bc61b2449c997b5859b217b917b6855a3ab30b3a524601d15648607c2500e85a5d0d1c0dbf06f5016a93fbe0b37459b2c9351bcc869103761355830aa3099184e86324bef09f6059d27ba43dd49efd45a31dea828a227ad8cbc145509380af621910b3a42bd08074184c900c459ba2df8876c70a838b690960b388fff45dd29b68487847882b0870a990a43ffd1774094e0993040047ff03ffd157e089f52b50997d0c948c96464ba18f818fe0641063d832e8197e067902610263909440405453b9af5828a2c82c30a4716d8dfc1689249a5a7e08028b3a42082c6910a7c0b6e152d050e026809bbc30d42618a2741ab91abc8d5f434701a440d240dd60370837b8a4cc1a440bd006ec0bd9053137dd059c53868fff82ce22d5c16b4263e0a288c07050d04e982ba177b85039a5c82002c7b4083c259e080088e6428a21671180e0a1a0290a281c0a02047844dd8163009d48630441f816f12a5c158532e41a440d2014934f0131d105ed217813bccbf0460fc3ffd157c95ba177e095e133d08e7428aa18550a1005090483a1895088c05901575053e0222855c828a23ffd161c0505121f05be05bb85458347069a8a4984c082ce22d7cb5041855179c14e04312a2efc633237aa1ffe864a464b218f818fe066e033902a6828d4154a33b012f211ce8515424cb1a58473a185509280c6a144f0936120f0401459d21a400dc2c66e0ac23dae08028b3a468d836fc082084b90b5511ec0bdd146a113f17730a430b3a425c025bc631016aa09580bbf0260a35591aae868e068f81ab80d6209871335040146dfa37190d1c0d2706ab03498df8c23990ca469724cca8691035601b8412feb13d4256037590d1c912e4cca94d9627b04014224899950d22069003708104160c8313d421e0223d505414510a2a861547ff03ffd627ea942463d018e00c740fb607dd01c440e240e66073383ae80f30079903d501f400fa2062546f521bd90d1c069106ab099d048c0278043a4a3dad0852049804f582afc15d42de8420e0c0ad398c8ffa62740e5e5f9d0b3a45edac3a82f74100511ce851547ff03ffd092c0a4702928c459086804360437021bc09020482037e037f81c0e0e0e070f81c490e302a0a024e0990c1bf68e16455f0c46c0e12885b5fc10b3a4563074714ccaafc55ee10ffe1874210a4620a869107cba239d0a2a8937024e0c3e4620688ff038e2999510b60ac61cad06ac03709bf68473a18554f008691035286c9113fe0742585e0216c3c942ce90e64074853c02b44110b6069106ab23da90dd8068e0563017b917b68dbf05df817982d543e581ffc30e2439883cbc61421f4211ce8514428aa18551ffc0fff5854a13f013fe0e06039201c980ea40f1f03cca3cd80f3c08f7047d812700e84b0bc03c922afc617a89eb05750bf3c5bd08f27420e0990d0ac41c0f51ff2375d248250ee47501e8216748ac6123021a440d3206b20376084b117b68bbf02f3016a91b7e8dc643470349c1aac0d260a49ad1087ff0c2906138871e18508eba87ff011401cccb01c0d922c0d53a548ac6607904014473a14551ffc0fff42a701124607c8454022a837dc0e4a07280733a39ac0e74080f040b011e808f8049c038e2c0fd0c14304e4563099950d2206ac06bb81b840de026c10dfb2c17860c8088f183721a3848968bbf02f72375d54148d1f034c087a87ffa153808920d2f03580375810f42fe242f7213297e6c1a691a6c868e068f837581bd674860c2a8fff42a7011244c868dd7468f81a600d62087a17f1212b012f614e85249230d8607c3ffd08920e56455f8bf3c0e58a64342b1037590dd89c2a034701a441b7e069647e923a80e79301c181bb01a8d922c0740d4a869117fea78087ff0c06123046c911a8e86a54e9521a380d220ac606ab01b845fde9e021ffc0f1757442119808dc864e4328a18f80c880cfa034481a2030802fc151ef2b9f4a2b0515424caac987ff0c0590d2206a5600b0401435601b844f00aff142110bff547fc85e804ab8105412fca64144b701348177e20740bd91b241f2f051547ff01f450fb4849c11d7874884ab11df8200a239d0892049002110223d47fc869a44ab810540d1c06b05fc52fef0d92254c86a3a1a910d1c0d1f06b38bf9412fca641425b02efd152c2ce90958097b358b264145df899e8200a239d0a2a8ffe021b021b80e248714047b023e85414049c1321837ed1c2cafcf11d40e3685752f8b870dafbb859d22b185f8a264142d5225ec0bcc12a0135704ac05df8266d248417ba0b3886144603818100c348beb0b452fa054a3a1a440d80108f07cb2fa5828a291140a888cd7466da18f8190c0652067d01a241a1e1b441209261002ee60a3a4eef2d2456970b4d9524aad081b8d08e7430aabe3113f604fe04ff8423d1afc8d7f436021a381a3e069106b301ac40d5827805230050ec44228ffa1f2cbe1e0a2889eb145b8a2f54a5414515a48842916970bddc5f002cc15ef10ffe07ffa1578157e2cbe5332a3dad0d22b9565ee23a3a48c094934348834995a6c8d271b8d07585ecd069102f313d2828a21851145e0a360274a1385180e0bee0c350fff42a7011245dc08dbf437021b850dc48dc643470347c0d2206920693835f80da00dd6034f0359c1aec06f61332a35b81a4c2f2d0563abccc5e9226e65e71040044732145108080451022901cd00e700e5743952391d09e0046c579d22ba96fbcb79059fa39de0f2a07ca179a2bba83d0cbcb07b3c100511ceab93527822118092211a60bd0b3ae4c862f2842b902ba96f2c14515e422e0f03e12bc4509e009e65bc30401428a214550c2a89eb17888b95d08380410420a894450a220528428481895087ca002517a04400200214510c2aa577177a2bbad0c7c064a0327095b94b748442046f228d8194e9c80021f0190450000640143321895080aa20e454301898115e91665de4863e5dd7064e12dd2110808dc8ca6463f8326c467419492dd4100111cc851442ce23ff81ffe852a052b0295c5d901eaa080088e6428a216711ffc0fff569b21a440d2006b6035c835dc1b8e06e51759214a814ac0a570382839380f1c0f4e03d521e855d6689eb05750151119ae866c466da18f818fe0c860329019c80ca0046e446f2231c57260f0e4232811e110ecb1125c1e1ec21ffc2ddf57280ba745d402ea9175321f415caa1ef21ffc0711572a870a828a2ba6913d604f004f30b9892a7c15c815d42cfd4a830ffe07332b95472bc10050f2a2e64420e0104112ae082f04bf2990512d60bbf05b7a2fa85cf2ae88572a81ef80f80a3da1ffc0fb607dd03c5d08cc046e4327219450c7c0644067d01a240d1018400bb98c1f87ff03ffd5cc40fba03ef23c5d0bfc0bfe023301f151e0c846e452f822dc0c9c8c9e431f031fc19d60cee02b2056c972e095315caa2e0f0f850fff421c810e810ecaed61ffc2e57572a83ed81f74b7a20f7c07c05bd1040147ffa15380bd005625aeb0400428a216710c288ffe07ffa1f385c1c85d605d7818600c320e26039a018581f6cae1044f582ba8517a04401708ab8b90c948c96464ba18f818fe0641063d819c850cc840545432637828a295b9146c04420200223991ffe9c310e400b8690c7c0c7b03290101508f0853104578154911bc97550ce508e647ff03ffd0c9c0671033d02379154c8486161f28d20a8d07e1520c2cee82002100511cc851456f3a27ac15d42df70237211484dcc2df143ca8107014ec046602082255c12fc896b078b0a2dc517a151a0c9c8650431f0321819f40cdb486b08e6430a21e545bd0857e02c0023a811d60c2e5249297552292de556f2254c967e8f9f870d01cb80f9490620f0aa42d1e370ffe03da01e441ed687b8038401ed80e542d7b56e981ee937deb3ba0a2889eb16be0110008008401428a22ce95b40895f04b5825b8096c097b03c4216a908208b5605df81044105e267e45b7a10150c080bea063da31f90c808642431f031fc0c820c86032501960198e0685066701a28198c256e531d812a009d2977304dda28d813ac8c1b446b89c682002239911ce8514428aa1671167491df4250812b012ac05aa531023bf90b7005e60288814484e62090742420110808f086524653a18f80c82064a06638190019f6256e4202a1689146c045a4e4105725abf040147ffa15380f6496aa02f40990d36d60dd646eba1a381a3e0d97035882a6c5ad023fe4211010902ae4100512ae041504bf2990512dc0bbf0ded213484cdc1100088404004200a14555a9c896b025b025ec137e0410420881058080aa687077f21418272c10010802859c459d2477d12ae04ac04ab08ff90b548efe4212016e00bcc268705c3a10150c04045a046f2193951b6863e02fc13f883760b4190bcc096e02f62477d0bc009974ef30515430aa35590d58868e0348835981b7e0dea03762d19828aa18554f008691035a01bb00dec2d1046ab21a381b7e2d0642f3025b80bd885e0083ca9de50c4a8511502b040142602130537ec84b604ab8371908208d271a4d1c314ee506b2036001bb00dec9e0e0a2884f104f381d01485a39fe0c142ce316770b3d059eeac8959910ffe03a4ab3bd4a2c3ff84a2a05e81675a1d250d22a51e11ac2cc84a9911ec0bd90615437601bd80bd885e00312a41e5088ca00208028b3a52302a5fc0d220c26435901b000dd806f6139d8b32c0b548dbf46e321a381a4e0d5606930524c098084c1425b0255c208418550bcc06054e4b0514531b09734594a8429165f0b30109303a3a1d1c875859770fff455f02afc3d943d9d5954072e07bba1f281c3407a503ca81109621c10010c948c97431f0190418f60c9f0d6e0405828a213c013cc078a5216878093c021a440d4a06b2035a01b001b6e0dbb06e781bb00dec0df6139d814550c2aa97812c2214a10a12062545e782c7c0bd88c6b44cb8a06d0982a4391b7f27bd58d30fff563481cf910ee0400428a216711ffe8e8603a2a1d300e94073e426c8227d320a256a032523259192e968c431f031fc0c820bba063d81948195c067902d129be4d2bc14550c2a844914a3a1a441a6e0d5e035a01b001b6e06f614bc026180a50ac54461b02f3c500091f65428012d8447c18550c4aa7c5031509b60613c10010a288fff426c826390990841205db8243d0b080a9e4dc504860aa3040044732145157da1c3107bba1f300f9c25cc434881ab01bcc0c2745f50b028113e8a361610811e10ca48ca7431f01904198e0cd703200a205080aa89e5236817f80f00a641422d272482002b050080a8c7b4e39818f81f0c8cc71236817f80f00a641422c272487ffa10440a6208af11ff212d812fca539025089ca83c04100111cc8fff432523259192e863e063f8190418f6065206758191819dc0cda0202a11e143e00531045783e19082885fe0250a6418298822bc08288552527b9c8d82200f77866d01a00172c15161ffe8f67455f81e941eee87ce57c30ac613e0298a870d0100111cc851455df03b5d09b2256e4325232590c7c0c7f063d8194819740cae065f811e1140e26030d9c0997d2d1884c202dc02edc131c8f8653dfa1a4452f0260b022001e01094c10161ffe88771daf0429042d89e010d2225da45630f678573856c820021451080a9c31463da31f90c848c87448d824b80c7c0c7f0643019100c94064e066b832d8199c0cc6033f0225d5ae42cbc364886a54e9521a440dc25dfa0a2a849c11d78ae450ac41d16177e16aa485a09be4d830515452381494126e049c11d40ae100e900dfb038e0809073f414554c5818560a2a849c11d40742828aa291c0a4a0a4e049b8127047500595039f21c70364885d41091a3328473a14550c2a86a5035401bd856baa8000483a2c9c4ccc18960c2a8d3f4350a35190d1c06910693837a81b7606ec140001bd13fe4a001382423991674861547ff05ce4534c1abd021f02478091c2ac542b90ace10b5005a90310018840e320fbb43e0a1f99210a1ca042b102bdc15de05d40747274310f908bdb50f3a16501bac85390347299287cd010050a2a8b3a557b2ac99127c093f075381d700ea08eae4763a3a790ac405d404fb06fa9332cac8854e42b03071b2b1d828aa957d0f62849c11d78e8e828aa3ffd5606077c43e121f680e7805e802b106dac56161c6c446b0a4b109f416b4452f8600d32043ffd0a9c05940d9222ae90d4c8a9b43490d9b828aa2bdc55f41d0c452381494149c0e8e449ba3a88597815882d54a40f0e8b0ffe03890399c1d76079907ab01f440ef087de47bda3b6d0bd00514428aa3ff80ba809f6156e895dd0d22267403a4a11b909e009e64a9f0514428aa3ff8148e05251505017b1177e244b434703558559207494237213c013cc0f174783225ac12ac25fa11ce8515449b0448533a43ff8555a2ac007db81c49550c3e68080288e7428aaaa851036040e04378120409040e364380a38590e00856202ea027d8410a85254c6d0b3a430aa3ff80be40be607dda3bdd0f8287e642ea0990d4b2c1842080288e7428aa3ff85518881e040f823fc09000e67439e21c890e58872042ea027d84c86a6364523814955054a65c72b43ff855062a7b43c801ea41eac8ee747a3aa9f03d8c3ff81d4e075c075da1d411d5c8ec742ea251594e20a80c548eaa72153321f691ef485620f7499628473a185513f604fe03d023c9d1d9c877242b1017a00ba82a0a17b72a6303be2a6f43e14145554ba849c11d781d15537a39fa0a288b3a552583ba90ed485d412bba1a440d5806e106f3041bc184e8c2643a2a18084b122a2f5371056214e4a4e142448623a0a288b3a47ff01e640fa2077843ef23ded1db685d402f40a8a04a228691035601b841bcc106f0613a30990e92860212c483c5d09e009d644af812d112fc85b802db05aa828a214551ffc0a4702928a8280bd88bbf02f00912d0d1c0d560378830990c042a10150983c5d13ac89d744ef09bb830aa18183c3296261674895f025a226b90b7027ef1acf0dd646eba1a381a3e244b435882efca3cc18551ffc0fff42a706c5c3644259514f301e640ef087de47bda3b6d1ed685e805d382f6d4cca8dd6434881a381bcc0d97036701b68184c8a9b055d218c82c8ca6e853c09b244e9f81df148481eea11ce8515430aaa71953920eea43b521ec93a620ba712100241d48a00508059ba2cd90a50a08546350269c2eb88bdb468f8dd78ae984890290e92120f8494920f750ffe11f281e800ef887de43e121f680ac405e848e5166c1ed507924adf0f2783b8a94543c4c2d68264c167116f405ba0a8b059c43ff0173116762e6a08ca11e20de28de7434701a481a360d5a484b0b1a0c610c7b4320218f80c82064a065381104368898e20b3884bc44bd212c48fbc1ff8532e3dbe499095ba0aaa16aa2a5b061545fd080dd3dfc3ffd0a9c0d97036702a6c55dc1451125c126736890b3a434801ab00dc20de60a498130509808c2742db263d83470d3f8378a379d0d1c0692068d836fc1ab491760a2a8511028927fb84732145119b6a56a4643028e80ca0046e424728aa8473a1455529e18560ffc0ffe0b5c0a5083ee410050a2a8b3a430aa3ff80be40be6038c839d81f768e9a43f32184509380af706f3a9b614d9a86920423012d81ab41302166e8b365253a14440a2440aa151c8546429d25d283480a4953c041b440dd806f65275051547ff031e818ee1f7a11ce861542c0816082ccc18551ffc0fff42a7011240f3207d105638999417b685ee42f302f3c277c82421ffc292803ef215e03e4c3ff80af20af70f8b106208030aea028a2a474486aa8b95240a136526dc3ffd19ae866c431f031fc200c8672021d014c42a8c10010a288fff5483217143080867e53a62191009b20c87135d010150a6215120800859c47ffa2a390a8c8531132d2101516f40c7b4320218f80c820685034505dcc60f410050b38841c0208220b823bea64144b582d580f1284660237219390ca08651431f032180c880cfa03448336c0d10184002d125dcc0a8c8b7a183d0514464fa19450c820644064b81a204adc8a3f1837040042ce218511ffc0fff42a2214c4080a8c7e4643a31fc0c880cea033e019f830808bae05d7830bc0ab2844216370440022128aa829d029d932d490d54b76151a08008fff42e2861014d7c0cfa433f218f80c880cd70643815110a62695e080088e6466ba336d0c7c0c86063d819480ca00405423c222bc46f416711ffea88207c32297c512a256a1449a2dd82a241451146c90120b388fff53a6095b90b448c964d9a22d5d134c145113d609e6027803e7d0f009ac30f1504784457840585738f868200223991ffe847843292329d0c7c064103228190050cc8ae703e703b5d1f3e844007c3291b44f7e84054e1881e010b700531022d09ca5129e105208008fff4547291e126e42ce9158c0bdb42f7215310bcc4d3e0c7c0652368904014473a112450a6088f42082124540a410050844042508e308e7428aa3ffd0a9c047902488249c08882809141d21a381a7e06bc06bf036bc0db80470429421665162ca7bd02300a168200a145516748fff42a70346c0da40dbf037c810410acc0c6b540a21a810d428d1f0348836a80db00dce0360036ec0dd8052842cca17b1162c88bf140da2d9c0b6815c616748fff42a7016a90bc285c204cb11f693a4040187ffa15381a7e0daf036e01bc408e085994613a15b858b410051acc8d6743470347c1a7e0d1e0238a89fc238435780d6806c0037627cf93fd062586dba7c98613a2ce90c2a85fc0314818a00b3285ec42c9217981b6c85aa468f86e0830aa34fc0d7806f102382309d138e062a142d0442270f04014238211c9108c11aa0a2aa7d70294235fd0d848d1f069385d701b7c166611ce8515430aa18b00a140599486f890782460599828aa2f3c0a2427c642f6247f0294416493824309d0c5414a24eec145611cea704449305928563048d90d22976a167486e13abd05154837a1a440d4a06b2035a01b001b6e0dbb037601bd84b08a7a8028889b580a50a78342f3025b80bd88996135508e7428aa9e492c2495310af00af703ca838680e5c0f8647cfa9d1918f686404643a18f80c820644034281a280cfc9dde0a1414a20a2209260248814a14e08a62544cb24bc8238a9b581a7e86a2434701a481a360d5a4efb0b3a4bbf09cec2d541a400d5806e10200a2ce92efc70120c1031ae0a2a86c049cf0ae62ef70bcf028904d6822001108e18c14c40a8a8aaf127ba43b820021451125e0a370da221949194e8654431f01904190c0cbe066b819000cbc2746026106979131ca7184413814e82a2c2c5c3184100118f6083a080b0d5a48c884728503898e8c20219f9320a86440643a74687ffa64150874087634a50471420b0470820022158085810160800859c47ffa14a814ac0a574e15089f451b898e828aa1855177e04ac02f622f3c0c4a850902942269c8e6418551a8e8d4e43470349c1bac0def4e4b253c138d0fff4216014c44cd615162fce17b20942271a0d4484c043490d5a82fc09c6856310c886a3a1a950d1c069106ab06cf8837c16710ca48ca7432a218f80c820c86065f033ec0cbc26dc0b45124d02d122ee84c7c15450aa4858405dba6e283d126b248644239d0a2a86154352836ec0dec05994312a162821e68511120f08e647ff03ffd0a62053a02a2a15113080057653759a5c828a23ffd0a080bbb0991051447ffa281ce814574c244863520800886a11cd0bba0924098f86dd81bb00b3285ec458b817882acc13081ffe8bba04a7098f837a293cd366c36fd1b8c868e0693834fc1a4c9af60ac412242f6b137c0b3304014378a379d0de8868e03490349c1a360d5a06a301041086041820a2a896b050f09db853b26ba8200a950820c211c6080087fe07ffa9969171e0a860c20233e919f6867e431f019040c88067103410337c190e0405421d099ac367499b62716952e11ce8515430aa3ffd0a9c2697423c814440a508509058b01895163e166a11ce8615483ca241d186c058a02c9059a830aa5aa80f6485e80f6522f690b1c5f9e1ece8aee1f0d08e6463da19010c7c064103270329c11bc845808f1040042ce2104412ae04055320a321d16ac0644033f05a28200a1a400d5806e108311bf6872b22bd838e493dc0bbc154a155e95d211ce861542c0816082cd4142848d418550dd806f605eda17b9179e5f9e0a28859c52f40fff8e2d8524ce07c10010a28859c47ffa93940b44853005472335d0cd88cdb52b5218f818fe0c86051f831ec0ce40d0f060fa101516b6043a4c7905e802b10bdb931f8b3a92ac8401835601b8527f425b82d5498847ffc1451145e050c0e18889f821d0552830aa17a00ac41ee9059ba2f6d0dd893ca4348818a4b51c1ac80d6806c0037b098950a44051238590515430aa135949d414a249f8154a08028515459d21ab00dc2106f02d526fd90bcc096e04bf2255c47fc84221225a1a381afc0dd602942265c2f6429d87bbc14550c2a86c0037601bd80a5085ec4507a2ae828a216710c288fff42eb017600edc87be426c821dc0990973a4add06290c4b051447ffa136410ee0bba044fa19294bc0325a0a28859c47ffa1f840fca0770426c821dc320a089f42d121929192c8bba031f031fc19740cbf026124bb836493f492c505158200216711ffe8c7b067d0101514ce168a0b388fff42980150814ec96964b1a14560a2a8615435281ad00d800db706dd81bb00dec25844288814a10a12062545e7817b1132c513a14ec939611cc88e7428aa18550d4a06b4036001bb00dec0442023c210f8090809074288814a10a12062545e7817b1132c135a49ca168a1ffe8aef02bd03abd14be3aae1ffc07de43dd22b18e864175017541eea3c001e344f11a49f06f343ff80f5207d147b521f69158c754e1c1e23e40f630ac6123021a441b7695f21674896b060706fc84bf418f8338c239d0c2a89075288a41e5122e0c3602c90599859b22cdd20b28511494f05612bc304390e18a246d288c16710b448cfa431f019c449ee95261ffea412444fa10e8d2dc3ffd19ae8cda431f019040ca40c9712090227d255a087637dd0ffe07ab21ec51e8e8af702b11d0c82f40158817b69c0f4e8623759085c043003470346c20843ff81e2ea42d1e0d0ffe1f2f065a0333242e83ff03ffd0ce2068202ef24c982f40158855b410b8238c3ff80fbca5150f8506300c3525151eef04144332a3218647c145512ac1c8c4288a534822108ce828aa8ff9096c097e46aba1ab11a3e0691035881b000dd8107942f0014244a12470e0ac405e80db587c0d23942ce91ffc05d402e902e780fbc873c071b01ec40f8485aa42b115e382b1017a02ba62f6e161e15420a2a86b2036001bb020f285e00284813390bd889a70a510400447323ff808f08b0f4653a2b3c0c820414287105aa44b7097e855782a6914f48cde463f8cd6830a23ffd0aa48c4e0aa30d27021703518238c14550c2a896b050f014a1135c8509455d06590332245182942144483cc10011ffe8cfa433f218f80c880cd7064382a390a621016080087fe07ffa6101171e0cfa433f218f80c880cd7033881a08190e05de0202a10e80a6205444557855287ffa3259192e9950463f819040a620672032e0151512f4853a24810bcf0bd90fff443b84c887ffa1968485e9006464b2325d0a620c7f0320815150ce4065c029d0490012ee888612d524a511cf0c6a205510f3458f920f8837a41b50d220dbb059ba925c59b4239d246c8ba7088a81a44166e8b36482ca1250163e43ce2ba67baa120e843c08210b3a4a742491c0bc005aa491a85ee828aa578c2bce15d312422293c36489393293310372fdb14540aec85ee820023ffd19f4867e431f019100c940c87243905de0aa10400464f8336808dc84200a8d083b08dd15e30ae9988082ce22ddc0b7413a60a2a850604ab02ffc485a0c274378a1bc90d1c0d1f06b581ae0137e139a0d2006ac03708524cdfb41b71483c1b7a18fe90fe1ffc0fff466b819c40cf40544458782abc2a8c12a0270c1b793fbe10ed43490376901b42ce91acc0dbf02d52179812dc26ba0c948c97431f0190419f40cda486b0ffe07ffa19c819ec0b0f0aa30bf7183f068e1aad08770bbd0b37497a90ed82ce23ffd308005464547214e88f0c90587ffc12d0274c903028ac19390ca0863e0643033e819b61840151d1493098306a54e9521a440dc241321afc86c1434701a481b7e0dea06ed04130e90c15c80f2a904e113e843a0220100683ac241084732747c7ffc1e943a18856212050f7784b582878e46414510f9823f3451b028e8368e9ce0453b073c443ce846e48f70cdb8200a112408208d1b469321a381a4e069406ab0371810ce6fda08008fff4da3a297c36c8843a043b06af4477c8405464ba29d80c820cda43cf09f60a2b061543d126b24174e054946c7a1b250d1c069106f5036ec0dd81059459b22cdd0bdc8b1f25210fff42af02af8157e07a245d396ee8473a14550c2a8d4706f50241d144c18960ac415d30bdd062546f5a347c1b6c164a08f0846508d90fff444fa10e8d2f414550c2a86f146f321a380d220dea036010fd8613a31690de48d1f0df10515452381494149c049a049b81e9811cc8b3a430a23ffd0a9c234c457d815f815fc0aff02c00387c0e62075a079783d380fa407d60d922351d0d4a86a6434701a440d240d8606eb036980dc20d9b054d83f5d46da857a057782cbc0b28059603da215941f0e87ee47eda2afc1fb48a5f07fd81fb11ff407fc07fb81fe80ff00fee07f583f5914dc85d002da05ee87ffa8d9c0ed8a36042af02afce9fc8d8d1736201d42caa123859d216a90ba08cca0a28859c459d23ffd09b20877044fa1929192c863e063f833e80ce40aa645db82ee80b4485b802d521741183484390abc0562059782b18165c05d44681040147ffa15380ae097b615bd214310ac289294656232e119888cd446648e06039201d4913f410d00df80dfe4641232616750e1e039803ad9190411401bee071e46410b3a470701ca01e3e0f4f0d9221a950d2206e102d522efd182c89f81c360b3a5187a35591aae868e068f81ab81b7e06980358816a9177e212c44c3a267d171c2ce9460e05aa4370a1a440d4a22e4444322e385dfa2f88d92218551a8e8d4e43470349c1bac06f106f7817b1184e8c264318817f0312c10050c2a84ac04bf21305108e22a5434701ab80dd022e344cf8261c44988d1f06eb81bc80bd88c26431885e987bd1d2b8200a239d16748615514a22efc458a8d5646aba1ab11ab4868e068f81a440d240d4706f501ac40dd80de702f62309d184c85b602fe018c4133c8625421b01cc91534100511cea2b10613a1bc50de48de643470347c0d2206ae035881bb00bd8a2b5421b147991262261d134c04ac12fd0b3a42db08a7d156c2f3c312c10050982897e442388a950d1c0d4745010f9636490401422481a500d600867420a94798200a239d08920436040701028133c84c14358a219d1a3e1a56080288e7459d216a91b7e86e04370a1a381a3e069103580359c0d4a2280421b021b810de0701426b217a826743e5908a410582084239d1674861544ff81c100e4c079e0793a89940b548dbf4370237190d1c0d1f0693835580d600d67069307cc4f90431fc10ec058603390554828a22efc44988d1f03790309d17d40bfe02ff03bed0f2889e60573822dc11bc864e464f219410c7c0c7f0643031ec19d60cee066da1f0834c01ac50964239d0a28859c430aa3ffd43dc84fc04ff838180e080724039301d481e3e0f3603cf030fc1e4e8ece426c821dc113e9905032523259192e863e063f8190418f60cba0675832fc19dc0cda1104a2d580b44853a10f381e510bfc0c274378a379d0d1c0692068d835981ab404004200a1100080a8411020827c81080284b60f9684d48200211b911bc854442331c81820021451167485aa5048036fd0dc0868e068f837580de206e902f62309d0bd28bea04cf8130843e0079445ff83bed0a02098e42531a578200287b47ffc3e590f042b9c14be21e742b2029d8364e15b21ffe8ae7052f854487ffa297814be0ade0f890b3a50d7030990de286f246f3a1a381a3e069206a3836fc1bd406f80697035680b54a1144200a145116748614430aa3ffd08920e07038a01c60101c040a03802862c10ce04d9043b8227d0c948c964260a18f818fe04a102db025680d120cbf062d01c090c4a8501062d96a2828a22ce90c2a8fff50cc816a941200dbf4370a1a380d220dd6037881a940dec05ec4613a18c40c4a8bfa05fda17190c121a381a8e0dea10c30309d0de48de6468f81a440df006ec10c4284510802880e0205209b830aa31690a242ff80bfc2167070d9b24828a22ce90c2a8fff46eb01bc4184e8b6705ff017f80bf805ec4318818951bde8d2706a70859c36488434037e037f81c0e0e0e038021c0942ba1c320a288fff4228037dc0e3c0725039401c811c8c8e5b426c821dc13cc050105739f7f859d218550f240f6a1092a351d0d4a8d4e434701a441a4e0dd6037881b841bde0c274613216a916ce05fc103a85ec83cb03e581c360b3a430aa84bd16fc0605072f06c911a8e8d4e43470349c1bac06f106f7817b1184e86280c4b0c264378a1a3908ac10051ffe854e0224813391334841810f50e5603849b24859d2351d0d488d4e43470347c1a4e0dd6037881be81bde0c26508982df82f64351c1cbc6c920c2a85ea02f0018950c0a31ae080288e7459d23ffd3c928541055f87b603e3c1fac1065221bc0ba820e142dc02d18405aa0f44cb121b710dbc868e034901ab81bb41d0d130f0401459d21124403aa036440b037590dd8868e034881a680d5c0d6606f30223c130e8c2642f3017084d74100516748fff42a7011243fd29fb94fef86639177e196206eba1bb1403a8d1f03488203c0d3006b106f3021e8133c85b6184f04014473a8171086c04820407010280ba80b3a4224882144156a0b3434881bb017b685c005bf030991bce8692069703568f8242ce90892069603560379810ce04c042e10c26859d21124413605ee46eb21bb10d1c069106df81a580d580de602d52219c184e85b609830b3a42248824116d40b670613a379d0d240d2e06ad1e798ff50514859d218551ffe854e02d5236fd0d1c06e60378817850c50309e167486155035081d0331c0bdb42f7216a90bc00dbf4370a1a380d2206f1037b030990c62189616748dd646eba1a381a3e0dbf0358816a909988b6a099d0615501b237591bae86ec43470347c0d220dea035883798099c8c2642f02037859d27fb10b700b4605cd880b5409c996246dda1b790d22069206f303768f91c10050c2a8fff42a701124403a880f101b237591bae86ec43470347c0d220dea034c01ac41bcc087a0613a3099099c862803028625859d2185517b685ee42f202df80bc00c264eb306259011880a4403c8df7403b0514426c013640e4007644e989b24830aa3ffd0a9c0c3a08ee9962900c06c911a8e868e06eb01bc4e9b416711ffe8450038f01c940e500e6b039d01c8110ee089f4c82832590b448c7f029802ee80ce4055442c207fd817b68dd64376237690d1c0691034901b681bcc06de0613216610c0a164a167485e405bf030990de28de6434701a440db40dbb3af31fbc02ea1fe9827a1f5d828a27ee516ac1fdf0cb107ae036488df7039021364fec42ce91b7686de434881a481bcc0dda3db904014473a16711ffe9eb80d9221140114e0456038f01c940e500e6b039d01cb10e409e23443b87590113e9905072da325d0b448ae7052f819040a746c960ba81fb94fa59f688200a239d167485aa4876836fd32c4068e0f5c03758364888a7022b1e238473a1855120c04fc04ff838180e080724039301d481e3e0c3b061f83c9d0ba80514459d23ffd3e501f7e05eda37591bae86ec4eb201a381a3e069103ca236fc0d620de60573816a9184e8b6705ff016d81df6899a04f303b3909b208770280870d444fc100516749f4643470346c0d340d6606df81ba00b5485e94fb2813512ce28422026021ab11ab48691034901bb01bce7b721ffe854e02249f64825b1f598cc722efc1bae8d1f034c01ac410f4133a1ffe88770a26a6414cec410010802851447ffa104108221f4b07672136410ee089f4325218f818f6695e331c8bbf04af0375d2482266a16748fff42a7035580d6006e606eb01bc40bdc8c2745b3816a90bc286e046e32347c1a4e0d670374834980bd284014f96013512d348422098104b60200a104128766fc216749f214347037580de20bdb45bf0c26836d1f1f8443077282c91ecb859d27ba432c41eff45cd817943db48dd6437621a380d220d47036701a580d580de60613217080b821f0303cb0100508921b2444078205810ce1302080288e74437010e02ae417500f2c0b3a430aa3ffd0a9c1eea46eb2375d0dd89d6403470347c0d220dbf06f501b601bcc05aa4613a17f0a60c75d430ac2ce90db88dbb436f21a380d22069206df837981bb41eda02d521740184e8b670bdd0b9b02f28bdb82ca03e5816749ecb42e802e6c0b5486e1434881a941cbc0e1b03cb1b2483cb1ec68200a2ae9156c884e14ff0b3a4f52839781c361b2446a3a7ae10d1c0dd6037882f6d0bc80b7e0b998611859d218551a8e86a44352a74a80d1c0d1f0348837580de206e9037082f6d0bdc85e942d522d9c0c62184608028fff42a7011243cca0e1b0f48237590d1c069a06a381b141b2e06ce0d9222a6c102c1e67453f822390bd02ada08028b3a430aa112417b685ee42f402f383cf005aa4a2a02da80c4a8dea46f7a1a381a4e069406ab035383648880f040b0219c260c10051ffe854e022481b810dc28d1f0348834d80d8c0d9e03528366836488a9b040b022388f241b140d9c4792080288e742f282f6d1bac86ec434701a441a8e0d97036701a580d581e554437010e055d4100516748fff42a70112436488a9b040782058156c886705c304c08df78754ceadc2ce91c2c9e4045a3077a817b685e63c6b1e344378a37990d1c069106df837a80dd80bdb42f727448110c1c06167486154613a30993c5a0bdb4f0e05ee859d237590dd8868e034881b141b7e06c902d522dac8a7c2ce90c2a8bdb42f727860184e8c2645b3818a00c62537229b418961674861547ffa15380de286f246f321a381a3e069106df81ba01bd40daa036c036ec0b549d1205df02d9c0b6805e942b88319cea042ce9168c1dea05eda17b90bc80b7e061321bc50de48de643470347c0d2206da06df837a81b9c0dbb0e8d016482d3c16621674861547ffa15381bac8dd7437621a381a3e069106f50361c0d920de60613a30990c0a05c10312a152517f414e216748bdb42f722df83b2c9d65184d0401459d23ffd0a9c1d6405eda17b93b2c868e06ab01ac01b1e06e603788309d16ce05e142d5251000dc08dc6468f8349c0dd20d2602f4a1041292604b609810401459d23ffd0a9c1d8505eda17b93b2c868e0358036181b1e06e603788309d184c8b6705bf017850b5494400370214e01a3e054c42a4a1b180848150216748d1b06df8524c3b1805aa45b3816d0184e9d870a990b3a45bf82df8152e8c26436521a486f3c3ffd0a9c0dd646eba37690d1c0d1f034901b680db006de058b016482cc41e481cac07093a7f05ee4eb7a51510c500dbf4eb28c27859d2185517b685ee45e70538116ce06254613a37a90d1c1bc616748dd6437621a380d220dbf06f3016a90bfc309e1c3607963aa90b3a4aa2a2d9c16d405b42aed0e5e3a7f0b3a47b526589174e06dc46dda1b790d1c06910349036fc1bcc0dda0613a309917b685ee45b382df82d542c582cc46c911a8e86a5434701a441bac06f1037085d9c0c2a8bdb4613a30990c625cce167486a54e9521a440ba00b9b27a5072c36490d474352a35390d1c06910693837580dc20def05eda74482f74227d10ec69720bd012a009ad05862eb50b3a430aa66380b54920c05eda17b90bc85f9e1674861545e78179828a018960bcc2f6e0a289c6c426c0136409b40a3e0517828d814741cfd1d1d0586022e090f82830528858f0111855d41d601ffe87ce0da3a6fbd157e085b052f84fdd1f3c07a60e780f9f841d840082002145513ec05d403970386c1f2c0e5e03cb03b5d0eec87950e62a737c1eee883b02211c808473a14550bd01c2a05eda37591bb4868e03490346c1a8e06c10e6587201123604650483a1e290a100a1e0a510401420e011980820878a44ab9ca18200216710ffc046e4327232790ca0863e063f8321818f606610333033ac19dc0cdb034081590151c854445bb02e590b58056c445b022dc080a878044dd8108414ec0956027403ddd0f149c2a04b5897e83dca15e83f3410f0e35c100108028fff421c810e838d60405420e041082ce218510ffc0fff42a8a15490b0a05d605af05de828aa141812ac052846bf21b010d1c069106df81ab02efc25fa104c1016080088e64e398101510ae08b6046f21939193c863e063f81948195c6fae11cc8c7b4320218f80c82065606539beb8df31bef828aa6dac38540baa0a498255c2bc29bfe44bfa375d0a48096e068f86f690d6204d209990d1b4348234990d1c06910693837580dec0dc629330400428a216710ffc0fff42c3011643846975a046f218f8193c8c7b0337031fc080a9b3a0323032b80ce40cee068302998367084144553a2b690a0a05b00bbd0c964d9a231fc195c6ce2080088e647ffa10e810ec404a0c4a85e0099d0d56435621a380d220dbf06f501bb0bdac14510c9c0656046f21468d9c423990a28859c43ff03ffd08940441023c2161836708aa642a8a281c0a0a05ae0bbd0401459d217a017b68dd6437621a380d220d1b06df81ab0098084c144b7012d80b54895b0821099f0af0a37590dd8868e0348836fc0d580b3a42602130512dc04ac0b55041044ab84c18df60f9f820025110473415e87b3c6ce023c447f44bf41ff81ede857a0fc907fe07ffa2afc1f368795028a23ffd368a0e8e424c06f1114be6d1e11ce8515459d218551ffe854e06eb2375d0d1c0d1f06a38365c1b7e0dea035882a6c0b548aba45df82c780b1c1b4228f3075807cb0386c0f980400447321671374c84510229022980e700e77446d22bbc0c9c8c9e4328239690c7c0c7f0643033e819dc0cdb02b622a390a8885ac05bb05a287ffa6d910872043a043b021dc080088e64da3a2b381f3e8f9e072f01e580f4c0ed74dc9a19290c7c5112080288e7428aa18551ffe854e0bf7810f80eec85d40d2f03ddd0bd01b6b05eda37591bae868e068f8351c1b2e0dea069d0353c0d6206f8054d82ae9164c0b1e02c70241d0c4a850802f0031691234899e45fd8106823141b391b3c868e068f837580dc00deb2f6b040042ce23ffd113e9905032523259192e863e063f8190418f6066e0323019c819b40a8e42a222dd80f9c05a245ab82d680aa48a9a453b01015082888b607cfa2bbc7c34216c7474239931f81452120e850a0c4b0bba0254898e8200a2ce9127c093f097d059c4bab061487ffa21d80b0c0459121f0400447321929192e863e0320831ec0ca40c9f023c211b911bc8464045b0405822c88de866d05448473a6b2828ac10010a28859c4cec0695913d404f2027a06bc834bc6c222bc616aa0800851442ce23ff835d4855502b0815881ed699d80d2b227a809e404f40d790101518f68c7e431f031fc0cb00cb7066b833bc19ac1af74d7da2cec53d416710b4484aa02df097787ff03ffd0a8a8546452f85768473221f8270e04784329218f80cb00cd734f70514428aa3ff8359c1adf463d031dc1ef687de44f505b10d2ac100135b66b36158c1ee608c811ba0a288ffe0cec0695913d409df027a069781ef687c103e121d1515ee6ade34bc3dfa35729abd34af05fe0b55049a331f0ffe03d122b187ab41a44360416a90bcc26ba0c2a8c264613a1818181c16cd2d7708e6432021904194e69721ffc16aa1ef704004473a14510a2a8ffe0cec0695909dc04f2027a069781ef68e1607bd01cb01e4e0eae07a383bfd1dd4876a43e121e250e8a8506050f012700a508d7e46bfa1b010d1c0d1f03488346c1a8e06f906a781ac40d7006a10d3a218f80cb00cb7066b869ec080a8c7e463f81924110e891b0483a22ec1234975c459381818179e31ae08008fff441f010780a8a8977429804aa82002100511cc88e7463d81948080a8478420e0246c082089074257022f81234899e4238213952eb88b2702f502768635c239934b6044208f104004653a19040c800440080b1a4a4473211000884411e080088e6467da19f90c82064406538321ca214100111cc851442ce23ff81ffe99d80c8aa246c125c043e048f021f8123e048e0202a31ed18fc8640431f031fc0c82064e032c032dc199e0cd70677833581a34068a025e225e932a6192104af812840b4484aa42dc016f8096405bc05bd849d50a8a8546431b0297814be057202bb211b1115c19890d07a3ddd1ffc05621f2f19ea43ac865f0341410e433af0b3a430aa37591bae8dda43470347c0d240d6606df81ac41b5406de0cad2657832c419f20cfaa1764176c099b1dbd0b3a42d5267c0ae9c239d32ca1856080288e7422b01cf11cb685fe0ae308e7428aa3ff81ef687c243c4a38581ef4072c079383df81dd489ef050f0675d1bac9218434715cd88f5859c82002239911ce8514428aa167116748ffe07ffa64551236092e021f0247810fc091f02470101518f68c7e4320218f818fe0641032701960196e0ccf066b833bc19ac0d1a0345012f112f4992104af8128432a605a242dc016f80964054542a32297814be057202bb211b1115c19890cc603ded0f848789470b03de80e580f27075703d1c1dd4876a44f782878331c05aa4370a1a440d4a120f449b890785df817402f7464980eb2197c32e70515459d218550be40be605f383c690fcc87c842b8a27bc1b5496d80c250401428aa2ce914b40a5b0773a3c3d0bd00a1e251308e7430aa650921da0dbf437021a381a3e06b006b38656932bc19620caa227ec13fe04cc1d9d08e7430aa16040b041662080288e74437847d0380c14551ffc0778478ba17a0143c26ba1cbc578e0b388fff459d9917820023ffd0c948c9749fda18f80c820530063d8197019b405454202a108425e4100111cc859c459d23ffd123c087e048f8101518f68c7e4320218f818fe0641032c032dc199e0cd7066b034680d1404bc44bd26484324c05aa42dc19188c3f82f690bdc85e802e8077c82ce25dcc32348b3b02de02dec24ea12aa0b388fff42d1214c014f41516080088e642ce23ffd270e0478425e2194924ce863e02108259819ae486a14be2a3a0b3891eb31f508e6428a233e919f6863e032081928194e089f4497024bc23c4145131ec892e049798ed844fa1929192c863e063f819b819f40672054d18e7820022399270e0478425e21078933c1671113e944d032523259192e863e063f8190418f6066e032c834180cb8097a487f84935280c0b3b095504004c5e2215808580405463da19010c7c064103388337c1534044a028aa5df813740fff45eda17b9179c05e505db85610ba441a44837c14551ffe98a744dd05df817b685ee4a2a02f380bca05e80a7025d211dec8bbf02c205bd41dbe8f8f443b8297c9dec14511ffe988e4c2f216103128892f043b0227d0c948c96431f031fc0cdc0672054d02a99176e11e330830fff4a3504ef50a625072173605d00b550b3a4c448fff859d23ffd307a11e30c20a2edc30ba187a443b861fc0b5485e50bbf0bdb859d22d98177e0bdb42f407648473214511ffe986c431f019280ce2089f4497011e10ca88c86033802a68c30423990a288fff4329019b808f08a9a04970227d192c8c7f033902a990b0817b9166f051442ce22ce90c288fff4497821d8113e864a464b218f818fe066e067d01a240ce40a9a0553215490b080b0e0298018690b448c5b02dc05d2116cc16aa2efc17ba0b3885c505c785a2828aa26e8c0fc239927aa859c430a23ff81ffe86524653a19510c7c064106430335c0ce2067a067d819c01534141c429884ef50aa48c4e0587a2ee815cc05a242e28a8e8473214510c288ffe07ffa6009125c092f023c219490ca8863e06430335c0ce2067a033802a68112c141c429884ef50aa48c4e0587a2edc15cc05ee42e20a8e820023ffd2fe48876044fa19290c98863e0643031ec0d1206680bb985f0c277a8531260308e64bf7a5b3c32543ffd243650720a2a97e6429303d9d2098145427bb05e00c4b17e2428aa26e82efc5bea0a2885154a3203aa80f2207b8039505da00f7497d244f581d111374177e0bdaa4f5c837c1455167497bb4214826e82efc17b54a2a017b917b68dea4a7022da80d1c0d56098308e6428a218511ffe8b0e0487018690a1c14862f629754436e21a381bd45ed6106c29be0a2a861544dd05df8a4bc239d0a288515459d218551ecc89ba0bbf051500bdc8bdb4a7022da8179c05e502f402efc25ea17484312a1da5166c8dea46f5a2c780d1c0d1f083f04e951ade0d7e06bd81d110918048a029422738144e8efe44e7817e42ed48501045b81939193c863e063f819840cc804de09c50b3a42e902e782d5416710c288c1f460f22fbc0bec05a24603061a828a259ec30a431fc343414511ffe88760281016181174243e0a28849828fb176642e8120c8b9aa309d0de48de6468f81a441b760b3642c702c7811ce93a70c2b0514450381164b69c15d0a1a42ebc54d431fc64f42cdd166c858e2deb08e7428aa1494149c049a049b81399120e90e01adf08e7428aa2ce90c2a945402d52189525ea0def459ba349c0934093706a7090788f90c9687ffa227d088208772467172a03ac971c8473a14550c2a8a4f024d024dc0bdc890743141394828aa2f380b1c0bdb42cc2149809b80dba46dda347c0d220dce06f305b0c613c239d0a2a97060b8882cdd149c049a049b8309d120e90e00de30515430aa1b711b76868e0348837a81bcc06254613a1498a2a41455167486154b7d2293c166e86dc4347037a80c4a862802fe139b859d22f6d0bdc945405b394e082c4014550c2a93994312a1268163c4f0608028b3a4296029681c1e07a243d483d1d2bce152611ce8515430aa27ec13fc0efb43d021e5109f20bff02732309d0d708d1f0de5051544f7813e477d4347c6d542379121e8c9e463f8cae831f019489eac2ce91bd486f6434701a440de206e10613a2ff82d5444042ce42ce90c2a8fff42a7030d8179c0bd745b385e185fd8625850f811a024ac14550ffc0c7a031e07e487ff05abc0e928f6b42be07de8b5622bd80af43a6e0e888af70f7507fe0b5303dbd0ac41eca0ffc0ac602b00f7f86f30c278264a2eec30d415a429a42ee8264c18551ffe854e062b05e18224834d81ace59b60c2a86dc06eb051c4166c8bdb4633817a50c4a86e9468f8deb8473214510c948c96431f031fc0ca40cba065f811e109840a0709910bdb44d5237590d1c359a110c1d4218dc4e3a11ce8515452701268126e11df4483a43806ab410f826a4145508920a47024d0223c26a414510ffc05550ae5a26bc09b004d90b2e059451c7c0ea703ae03afc0ec087620b2a075083ff01ca40f2007a907ad03d6d1ebe0ee74ae982ea80bd02f6e080288e7428aa1ff81ffe854e022485841114e0454022a8115811fe0480039b039bd1cec080f040b011e808f807224390253602a4a0baa0af0a17a01bac8dd743470347c0d740dbf06ef01a600d620d8706d5021e82c428bbf0a3ca14900a4a052208e504af4a91c14551674861542d5253a128f08a7b04b7030d8245885880923a291c149c057044ed82fe8607c10051674861543ff057d10bb205da05db03ef91dbc8bda45d5037591bae86ec43470347c0d220d1b035881b242926054c454ba14f808208957020c899b87cf0239d0a2a87fe0aac857840f380fab0af18579c28c886904aeb10378473a14551b1e95cf290f08e74aec051585d502f6d0bdc85e8077781dc80ec885e005df94e08370a48910d22049a049b938c8473a14551bac9385434701268126e0d47120f08e7430aa56f90b020582039901d700f5207d403ec016610db895571b7708e7428aa18550ffc152d44fd827fc1c0c0726075383c7c0f200f2f079b03cdc0f388f3e047b830ec13740514459d23ffd175415430aa2a556417b685ee42f402edc0b680b6705b502efc2a608ece446b0126010ee157642ad0560c0a9884290a49a227d1a36864a464b21a380c7c0c7f036e019b80ce40598454d01610553414551b1e86c946cb21a380d220d27068d836ec1ab61493059b22938260c10050a2a8fff42a7055490a928406042f8363d0d9086c946cb21a381a3e0691069381b481a740daa036c036ec1ab604c14527013e0166e8461058b215982b8c37590dd8868e03488346c1b7e06c928c90515459d216d016d4054946c7a36590d1c0d27068d81aa81ab61493286f0b3a4aa085aa853d81794a16c10051ffe854e06dfa37190d1c0d2703580363c0dcc0dd60693017b9292605e1454ba51009ce414550e84849c272105154a4a22938149e049a024e024dc1cbc52fa1b1e94d60d930b3a430aa3ffd0a9c14e845a3053440a92950d05eda17b9179c055a05b38189525ea059846f521a380da80daf02b88b16859d218551ffe854e0224837591bae86ec46ed21a381a3e0691034901a681b2e06ce06ef037a80df20daa036c01ab00dbc0a9b0312a1638179c0c6b42cc22ae9162c888e42b8a16d80bfc11f344b58608859d2538017b68dd64347036fc282a8a7b0b550b3a430aa2f380bca062542d521bd90d221b860d288696434701a441b7e0dea03761499859d218551ffe854e02da029a80bdc8dd646eba37690d1c0d1f0349037a80db006de0312a2c580b1c1662080288e7459d21ff8120e8d474352a35390d1c0691069381a501aac0d8f06eb01a400dc20def0a528527d127c093f03b021020102e47ce08028b3a43ff014b014b414881eb707fe0a4d83f1c1f7c519221c80f9e030aa413017b6945405e7062587cd149289ea04018200a2ce90ffc14864296029680e520f5b47af8521c1754152628c24f460c2a944f461b947b8350a1a890d220692080e01b2854bc15d0116e237a0eb20e5e28cf04ac133d0b3a47ffa15380a7005aa453d8549843308df830aa1b701bac0b37462b05ee88fa889f85ab85de87ffa10e810ec5072244810370a3084ff8080293d4281b08e746c7a1b250d1c069106a3836ec166e8b3642c5142e828aa1ff8137439be16748bdb42f721794177c16aa1f3c5062087c135a1ffe8877044fa325d0c82065c04bd2251809444fee18f606520202a21f823c410052876054c441b8106426641005105c041509990640080b04c144bfa13d825d417e4116e08de456d2327918fe33ba163c241e08028fff42a702f6d1bac86ec434701a441a360d97036701b2415360a9742ae210c808441042080088e64220821fc80944f2827ce0759280f061547ffa15381b2e06ce06f502a6c27c02ada08028b3a42a622a5d0a7c0a7b203d13e827ef0400430a21ff81ffe843a0413812940944495216748ba605cf85aa82ce2192924e04fda19f4168a0ffc3e6e0b44863e19f50401454ba1525105e085f08210fff42a704a25135c8a9b46b3a347c366441309efc18551b7e86e1434701a440db806f62787058e0c4b051544dd0185517b685e505e701895260086910ded0ca702208478842f810c820841b842d5418551b1e86c9434701a441bd40dbb2787061546eb237690d1c069206f501b780c4a858e166d0b36486f0dea834886c985df06258473214511ffe93af02208227d125e04784329219510c7c0c860338819c097b43ffd0c948c96431f031fc0cdc067225ed0441270f06a406f5902a8473a3ffd0a9c090746a3a1a381b5e06dc058b0b37829f041082d5217945ebc239d0c2a858902c40241d0c4a8d4e46938def85db85ee89a684bb09c5431bc30d422fc20841a94483c18f8342c4b3426f6872921910cb74904128f8473a18551bac8dda434701a481a8e0dea036f102e82c506258200a239d0a2a8b3a430aa3ffd0a9c1358462381cd8168e061c087223df9258e911506eb2375d0dd889ee059ba2cd90d1c0d1f034882c781a360d3b06a38361c0db006c90975a241d20744b8a0f2c134e039610c8830aa2f6d0bdc9059463383158841c16d02d543978945c100511ce8515430aa2068081c086e021c0120409040715038c8203811ec0e16427d02ea810cc133145e7017942642130042f721a441b7606f609480b37830aa4b040ab88aba453d8163826420bdb45ed21744209890ed0370a2cdd0d220c56243b0b3a430aa37591bae86ec46ed21a381a3e06910349035ac1b7e0dea069d01ae00d4206c9036f041300b5486254239211c5166e854c48f4a18b00c5205880463243d416dc139a10fe1016167486c90370841300b5485ee497a816d0166c855a0a930a9a0aa30615436e21b790d1c069206f5037680c4a8bbe0bdd0e76219104014473a3ffd0a9c0410423504461091408bf162d05890203014f889143859080288e7428aa4a2d10dc086f021c023e80e0285e8096084a800ab884d645230287817544b2e0e64075c24f7101c434881a84223e11c61674861545a78311c0c3811c121c90615436724a646cf41a4491b4100511ce881f0453811500e6c07224396211c10bd00d3f4350a1a380d220dbf0376129a8200223990a288fff4201010e8113e892e04978221d08f08649463f8ca686b32359d0d1c0d1f06eb01b8020982f6e0d1c0d1f036e037581bd60b37459b22f690b1c0c560c4b08e6428a211e1125e4972206e1224250909ae42ae235a91a4e367e18f61016222a103a082602cd920508b1e0364a1a4482cc1a443764239d0c2a8581038801ea4222a2cde0a2886144290a18c0140c186a0800864a464ba18f80c820c7b032e0101512cc12f224bc329a08008fff421d0209c113e8551464b231fc339431fc0c92221e11cc8fff465ba19710c7c064103290325c902c15490aa28c4e0bbd051547ff03ed909381d2a0b388fff42d122a6816bc05b10aa505e5053d82e1d17b691ec0dc90dd7468f86b18200216710c288fff421d01294104e05a242eb02ebc2a9444a4865c37590d1c36fe0a2a89b7026e0764828aa1e21143c1dd20bc0267a08028fff42a704031152e854942c4020bc29c414550c2a86e14824a1a440c720c76037b06258202a10e844fc16890a60151611ce851546eb237690d1c069206a381b040dbc47ea11ce86a509018907859d22e9c173607a20b55063e0ca5063e066b8546844fa21d823c4239d0a2a86c006dd814a109182cde0d221ab2132c261a0d2236ee0a508b3742460907825285a285e789aa88e10c9f82f409ab88f891df863f8cbf822482ea810ce12fa190c1942116c2c3e0d1c375a171c05c90b450515430aa1b040dbc11c50a510a7f156f09ba0a2b0a9a154d05300b45060608d5051544dd097e86dd21b791a3e069206e7037680bc217ba0c2a8d4746a721a381a4e06dc06eb037bc166c904e17b70515426e11c3830aa18b018ae0b37480405ee83160b3783490dda82f0099a83208c978376246f80d22432e11ce8dd64376237690d1c069103490346c0d4206c9036f040e808e48b36459ba249886ec2dfc54bc239d1674861548be211f8230210cb4348836ec0dd406ec037b02cd9166e8b1e058f818950b100c5608c38413017ae85e945bf82d1823200a9748a60471834906a287ffa153820748431068da1a381b0c0d8f029c054986dfa37190d1c0d27069f83498864c239d225289260348836ec59b4239d0c2a914a4894a1a440d4a0dbb06e781bb00dec0b36459ba1608120e848a02c5018950b1c0c6708b0241311b7e8dc643470349c1a7e0d26081d04728200a2ce91ffe854e05eba1785168c05b408a7240e9108c0d1b468f21a381a3e0d8f0363015002a4c11c90a9886a2434906ca8473a2ce90c2a8fff42a70432d0d2206a506dd8373c0dd806f6059b22cdd0b04090742450162808e08625469fa1a8918ce068e03490346c1b7e06ca081d041300a988bd742da05e18200a1a400d4206c90370840e8209843420a70152a120e86910d4b0401469f01b240dc2104c054ba10a023541a400d42103a11bf0b3a436e236ed0dbc868e034881a481a360dbf036483768207410e4082602f6d0bdc854c454ba2dfc0b6843b60b8c05c80b45097a487d84bc8312a31a8294410010b38894702520101512cc168a09d826fe18bc306a0a2a8615436001bd80a50862c0c4b0b3a436e21b790d1c069206df8376821c816aa082210161674861542ec817685ed41a386a3c351d0d1c1b72080288e747ffa15380914090746a3a1a381b5e0b16456d822fc2198152a0a988a974239220d8085010420d2006a1081d04718473a14551674861547ffa153813740baa027d0219821188691035281b001b760dcf037601bd8166c8b3745eda17b90b040c5602ed0319c211e062542d4016900bc2909f0483a249809280471429421a89132e069206ad04c18473a3ffd0a9c048a02c4811c90d4086a2468f81a481b0e0d5a0365040390a9889570a7108e7428aa421c30ac1005167486c90837a14b02a6427ec09fc14a21dee85e80f8308e7430aa23ec163c07c10c4b0f6a07b701ee40f2407a220db08e7428aa18550d4a06c0037b0241d0c4a8508028905288200a1a40832c41a920b286910d210401428aa26e820b28691035081ab020c0842e021804108200a11c908e2900e426021068109e104211ce86154352836ec0dd806f60483a2cd9166e8bdb42c50319c312c13e828ac2ce90b9c05d10b5508e7481e0615823c210010ca48ca7431f01904196e064004bd212f1127410161b7e90330dc30401442f010c42084239d0c2a8d1b434821a380d2206dc035281bd8166c8b3742c702c780c4a858a120f0401459d22a5d0a988a7b029f040710d2206900370810410a6c16aa0c2a8dbb037601bd8166c8b3742c7015680c4a8c5617af04784202a329d0c8219020a2a84fa09830515463d02f6d166e8dda434906de82002239918f606520202a1e381e9c11e2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18511 22606 == neg 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18511 22606 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩, ⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩, ⟨(sz.holeEC 16 (by decide)), ⟨(sz.scInitC), (sz.scIncC 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 7 3 (by decide)), ⟨(sz.scIncC 8 4 (by decide)), (sz.scStep1C 9 (by decide))⟩⟩, ⟨(sz.scPropC 9 4 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 1 (by decide)), (sz.scPropC 11 4 (by decide))⟩, ⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scCapC 12 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| pos 107)) (b7 : f 7 = true) (b8 : f 8 = true) (b43 : f 43 = false) (b84 : f 84 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [15, 17, 86, 169, 214] := by
    by_contra hno
    have : (neg 7 ||| neg 8 ||| pos 43 ||| neg 84 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 15/2=7 by decide, show 15%2=1 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b7 : CertH5.Sinz.extAssign p w 7 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b43 b84 b107
