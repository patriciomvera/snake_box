import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 1187857) (leaf 44531361898509))) (.fork (leaf 44533509398537) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))) (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 83418980840616371656237074) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1237015) (.fork (leaf 30238650327047) (leaf 47830836371463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 101715094462601) (leaf 101715094446217)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 106113677910169) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 33538124849165))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 34637770743823)))))) (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))) (.fork (leaf 64325524299813) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 1499191) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))) (.fork (leaf 127008023044231) (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 113813212455051)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 130305886871749))) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 130306155323589)))))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 130305886822541)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 61028331806791))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)) (.fork (leaf 122609439695047) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341))))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327672045637)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 119311307530389) (leaf 121510330785941))) (.fork (leaf 117112149942421) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122610110881943) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426865737)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144474900589715786290544798) (leaf 144476007394360208863641758)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004481728715))) (.fork (leaf 1941613) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630434348) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 141303419347177))) (.fork (leaf 132507057856721) (.fork (leaf 149916247450678124604948656) (leaf 1990771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 135805189939383)))) (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393817) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238713) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607285))) (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 70927023824991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4276487) (leaf 4227341)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4243733) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4325721)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4211039))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4276581) (.fork (leaf 4227433) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4538761)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4407703) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4555241) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))))) (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 136351119769646))) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 16308928564) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))))) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39730249820)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599))))) (.fork (.fork (.fork (leaf 5456529) (.fork (leaf 5538459) (leaf 5620389))) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681)))) (.fork (.fork (leaf 48995361355) (.fork (leaf 49800766029) (leaf 50606170703))) (.fork (leaf 6185553) (.fork (leaf 113) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ad11b8c9ac47ae32ad116b8cc1c46ae30bf112b8cdb0472e31d3b14b8c2cec62e3173b10b8c2a747ce3162b1738c24ac6ce31d2b1338c256c74e31f7b1538c201c64e3083b1138c7fac78e30a191638c798468e31f411238cc2c470e326311438c24342ce930718ab5881c63ad63fb18b158bec6125637b185f589ec63a763bb18aad8aec611f633b1860388ec614323db185568b6c63cc235b19858896c6121a26309cd8c24ac2db529b185388c6c63b5621b192a882eaa7d630a711758c28ac6d6337310a9549ac614e23ab19a588aac617e232b19b6088ac63a763cb18b158b2c62bf628b09a58c7dac496308ab1c58c7fec51631d7d04b14c2c62b1a33309058c29c47e630cbb1798c5aec6e63162b1398c74ac76631d3b1598c2dac42a133318bd688cc6155a3d318e9d8b4c62e7635318b15894c63a5639318ed58a4c6197631318b7d884c660623e318ef68b8c62c7a3631854e82c8a4c6315911d18c2054546315d51918c5a44446315591e18c79a45f412c3186008d0c61942243185908575270630a5305194a0c613b215389818c5eb4406315911fe8c55a45fa3095d1be8c5a442ba927d19d688ef463e9a2bd186008cf4614e223d19b688f74617e22dd18ab58d74616d625d18b158e7463a5629d185f58c7463a7621d18a958fb46135a2ed184928c5826da336c11368c2be466c13ad184468f94255a3171d0bd64cb462f5a22d18ac88f34610ba2cd1862e8d346162624d18aea8e346148a16909468c2dc461a317930419483462e463f5185c98bd4618a637518bc989d4614a63b5184658ad462b963351841188d463a060ba29ea8c29c45aa31edb1aa8c276c4aa3162b1ca8c24ac52a31d3b18a8c75ac42a336c105f84f94618022e5185388d9465222265185808e94665222a519a288c94617e222518ab58f1462c562c518e9d8ea8268a317ad1228c552470a316cd1428cdb0460a317e11028ca6047f231d3b17c8c2cec6f23173b13c8c22ec7723162b15c8c24ac67231d2b11c8c22ac7b2315fb16c8c201c6b2314eb12c8c7fac7323165b14c8cda44632317c510c8c8f847d23085d1748c5c743bd93691860089a466cc23a918e848aa463e8217e89948c5eb4452315911e48c249459231fc51a48c56b4492329811c48c74ec5123162b1848c76ac41230c1b1f88c546c5e2315fb1b88c201c4e23171d1d88c77b45623085d1988c317446230b131e88c57545a2309631a88c5a444a23177d1c88c246416b1291186008c44614e221119af08f84617e22e118aa48d8466d82261194c08e8463a762a118b9d8c8462c5622118e958f04614562c118b358d0463fd6241186208e04654c22811857c8c046180220118bd68ff862fd22fe1864e8df863bda27e1862e8ef862baa2be18e9087ec267c317950e8448f86164a3de185898b786110a09629af0c30044bc317ad1cf0c55ac53c31d6b18f0c2dac43c31f6b1f70c58ac5dc3092b1b70c74ac4dc308ab1d70c2fac55c31d3b1970c301c45c3152b1e70c5aec59c31ffb1a70c2ab449c315ad1c70c310451c30acd1870c209441c309251fb0ca9845ec309631bb0c5fa44ec30b131db0c327456c3085d0ef64cd86180223618e9d8f5862e762d618b158d5863a56256185158e5863db629618ff58c586183221618ff48f98654c22e618460831026cc30c011330c5f8474c316c10e844a986180232618b10889862a4215d49e30c300458c31e6111a04d1862ad6246185b58e1862c5628618e958c18617d620618a9589d027f4331a11e104be8613860b129bd0c30044f4315911dd0c5b54574309d519d0c5c842d2123a18bd68f6862cf62da18b158d686197625a1853e877b273431edb14d0c988413b531a18e9d886863e763ea18b158ba862e5636a1865d89a862af622209d50c7d3415592aa1842282c92654317ad1150c2754794316d51650c22446943165d1250c7dd4102938a185388a2863a7630a18b3d88286135a3f218bfe8bc86159a372185ca89c862bba3b219e808ac86157633218b5d88c8612563d218e958b4862ab6352184ed89486180e392185fd8a48613aa31218b6a8848612c63e2184488b8863b12362194a0820524c43162b1d10c24ac5443167b1910c2aec44433d010bfe4f0863a9235409610c79f46843157d19e04908614e238218ab58a0861976302185f8880867a023fc18aa48bf062d9a37c18bfe89f06135a3bc18abd8af062e561f3a99e0c258c478309191ee0c291416b12dc18eb58d7063ed625c184958e706115629c184ed8c7063ff621c18b6a8fb063cfa2ec18f168258a6d8315491360c5b3413593ac186008ab0614e232c185c088b0629c23cc185708b306150234c19e8089306157638c184958a3062ab630c184ed8830662823f418f6a8bd06185a08149ba0c224c1745274186008ed063fd22b41860c8cd06118223418630831027a8308110e844b5063cfa09629aa0c7d34135925418e948e5062e520c8494a0c7dd41625314186008850614e23e418a708b90615c209d49b20c29c44c831fff1d20c751c5483176705f84c90614e2224184e78f1062e8e2c41847382fc2688330411220c7cdc70831f171420cd604116d30418bd6881063a7a3f81861e8be0614ae37818b57877b24f030c011dc0c564457030bb119c0c21c447031d091ec0c54c45b0317410ab04d6062f5a2581841e8e60613ba1dec94c0c32ec630316bb10c0c58ac7d031d2b1740c74ec6d030b6b1340c2fec5c013a8184008aa0618e232818e6b88a063f9e3c818b378b20639be27009a40c2ef44903157d1c40c5a642ced288184008c20618e220818fff8fc062cae2f0185678dc063d5e270185b88ec063a022b0185198cc0614a60c529180c590c3ad93d018bd68b4062bba3c009a80c59ec4a03157b1c80c58ac5203172b1880c55ac420315fb1f00c7cec5c030a711b00c56b44c031dad1d00c2b34540316cd1900c258c4403152d05f84f006187a1dec9600c200468030c711200c2e4c700308331400c740460031d4f1000c7ebc16e1) (ReplayFast.packedGroup 6 0x3f398ae48bce619323739999c87a624e730a5b1d9cc5cac5673157b0bfe4cce664721e18919cc2fc47a7316cd0ed64b4e6188235398b30894e610ca0a949c9cc238452730ae11f1c4c4e62c56167a909cc55f4190d3e398fa68b8e62f4a36398ed6898e6489209549d1cc21845473166106204c8e62b0a2608911cc26dc78730add05f74b0e63ffe3439865b890e615ba1eee9c1cc7d34507331a10ed64c0e610e220398fd88ff6619a22fd98b688df6617e227d98b188310277b30bf115ecc258c67b31f6b11ecc22ac3ff53dd99d6c8b7663e9a1dac9aeccc3a44bb335691cecccea453b30c1918ecc286443b33f691f6cc74ac5db3166b1b6cc21c44db32f590fd84eb6618022ad98e9d8cb662e7622d98b158f3663a562cd985158d3662cd624d98ff58e366675228d984388c3663f6220d9860c8fd6614322f598b608dd663e420c4093acc306476b30a7115acc2fac66b3081b11acc58ac7ab3172b16acc55ac6ab31e6b12acc2fc472b30cd104384a5663d0a0b7098acc7e6c42b30c5b1f2cc58ac5cb31d2b1b2cc28ac4cb31feb192c4e96661d22a599ab48c96667520a18912cc300478b317ad162cc5ffc68b30cc9122cc2b2470b3380905eb4a1663a561f5a982cc562417e1205984468a3a27f3333a9060c4be663e9a37998bd289e662f6a3b998ed68ae6610763399849582cea47330a4d0ed64f666171a2d998be78a3a26b3315bd0bd6496663e9a39998abd8a66657821dac98ccc78443cb1219985d68fa662eba2e998a6e875b26d3317d9134cc7f64753309c9154cc2d4465330a19114cc21c47933081b164cc5cac3cd5349985c589266109638998bc98a2663ca6309985b9882663ae63f198b6c85f625e33179305c54dc66175a271985ae8ec6611ba1d6c958cc228418813319863888c662e463d1985e28b4663c0a351984828946616e2391985d18a4662a2231198409884662f223e19858c859625c333bc90b914d8663a560b6a930cc2fac7433162b0afd4a86614e232198ab5888662bf63c1997008b0662e7634198e95890662cd638198fd88a06610e230198f188806611a20bf09ff4c5eb45fd32a691bf4c28644fd30c191df4c7cac57d3172919f4c2da447d308ab1ef4c26ec3bd92de984008d7a6175a25e985ae8e7a611ba29e98f508c7a62b4221e98eb68fba63a022ee986258dba62aa609529374c7d6c75d3162b1574c74ac65d3156b1174c57ec79d3173b17004b3a616b634e98e9d893a6152a38e98b2a876b251d335010bfe4c3a63fd620e98e958fda612f617fc97b4c258c6ed31ded13b4c2fec76d31d2b0b5d4ada6180233698bd688da619923d6985648e0225ad315110bc84d5a6145625698b158b6a272d3080114b4c31c462d30bd510b4ccf247cd30a511734c59446cd31d111334c740474d31ee105b84a9a66752326993d48300244d32aa104b14f1a610022c6986388d1a616c224698bb085e4270d30a711434c5fe460d31ff90592481a6108a3fa98b6182c4a5f531fd105104dea62a220b7093d4c286477530c1915d4c2ca46b5133a9860088ea63f423da98530831025b53167b0bfe4d6a63ad20c4092d4c300473530a7114d4c271c63531de710d4c2b5c7d53082f1754c79bc6d530adf1354c56dc75530bf11554c55ac65530b6b1154c58ac79531d2b1654c2fac6953152b1254c2864715332090ff44a2a6180230a98bd6882a63ffe3f2986528bca62d4a372984aa826ba4e5317231d94c2e4c56530c531994cab24465317931e94c294c5a530c4315144d4a614e2252985f58e4a63fd629298b158c4a63a5621298ab58f8a62e7621509714c2f2417d1362985d1898a611263a29848282f12545308cb1914c572c44530ba31e14c224c75912c298a9483102685308011214c2f042e2138298b918a0a62ee630298fb9880a62f263fc984298bf26119637c984e589f2618463bc98f898dd0257931e111ee44cf2617aa23c98488829427b9317ff16e4c2ecc6b931e7312e4c5d2c571139c984008a726175a31c98629887263d663ec98fc58bb263a0236c985f489b2610521d6c9d64c740c14452ac985c98cb2641a222c98bc98f3263e262cc984658308a69930bd51264c559471933b491464c244461930a511064c74547e931dd317a4c294c3be537498b61821e24e931fa10bf44ed2610022b4986388cd2617aa23498ab28f5263a2a2d4984f98d5263be625498bc98e52614a6294985c98c526106621498ee98f9263a022e4985b88d9263dc216509324ce12474930a511524c7acc64930a530ee9489262f4a1f149e24c24c42be92c4985d88d1266b121fb09224ce6c416753849856e877a2509317ff1824c2acc40931eb31fc4c5e4c5f130a531bc4c76cc4f130a731dc4c752c57133e0919c4c586447130c591ec4c29645b131d850f7e4d626180225898fa08e6261362298986208c6262b5a21899384828aa7d1315fb1744c201c441136898ad689a263f623a898b9d8aa263a56166a9944c5754451330891e44c7434591309311a44c56b449131f891c44c74ec5113162b0e754c22676122089840a8fc2615622f0984ad8dc262b5a27098b15874ea761315d51584c7e24661308151184c5bac7a131d2b0ead4b4262eca1d6c9a84c58ac4a1315fb04b14e4263b66290985398c4262c320c589084c74ac2df53e0986388b8263ba6360985198e8224c1315e105b84e82616e22a098af085e4264130921062048826162609629e04c5ffc581327f11a04cfe842a5d24098f94877b2701317fd1404c7fa46013097b1004c74ac3fd53ff18ea4826b25fe30c191bf8c23043fd127f186008efc614e22bf18bd68cfc62ffe23f19fd08f7c6104e2df1850b8d7c617be25f19ea88e7c64fa229f196188c7c63e9a21f190588fbc67d622ef186208dbc6536226f198188ebc63bda2af18f948cbc62cca22f19db88f3c6124a2cf185128d3c6135a24f18e9d8e3c6167628f18b158c3c6125620f18ab58fdc629d62f7185f88ddc62fc2277184e88742276e30c0115b8c29c466e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9af14eac83a463ab1f5b10eac30047dab152b176ac59ac6dab2565136ac310475ab1661156ac2a5465ab1ec1043848b5656aa3cd58fc38b3562f2e34d58fa789356530a30149c6ac284414a128d586008c356197620d584dd8fd562c562f5584558dd5618d6275585ad8ed563e5637e495aac300466ab0a7111aace4e47c293d5585d68b55617d235558ef489556179239558ed4875b252ab1e7d18aac5ff442ab167b1f2ac55ec5cab162b1b2ac5cac4cab151b1d2ac57ec54ab1f3b192ac5d6444ab09631e2ac744c2b592c5584008d15618a624558f598e1563f162855958a8c1564332205585f48fe563bd22f958ee48c6526f2b080113cac20cc772b0a3315cacd454672b2de511cac5e4c7b2b0a5316cac5d746b2b1dc912cac2acc732b0c5314cac77a4632b1fa90e80486564d2a3e9585298ba561466369599f28f2524d2b1eb31d4ac7e2c552b2b15194ac8664452b1da90ef44f2563ba62c9585198d2562a1624959b728e2562a2228958ee98c2563ce620958e798fc562a162f158ae58dc567c122715970c8ec562b0a2fa4958ac2eb4662b1eb3118ac7e2c7a2b2199168acb8a43ad9351585d6894561466391596f28a45614a6311585e4884563f161d6c9f0ac30045c2b17ad1b0ac88544c2b0ca51d0ac2a94542b0a6f190ac2dbc4d7122159acc8f05614e22c1593f28d056602a24158e958e0562e76281591cc8aa12602b0c01100ac54ac7fcb166b17f2c7d6c6fcb2565169c49f962ffe3be58a6b8af9651d20bd699f2c31c447cb0c491ef2c292416e12de584198d796146625e58bc98e79614a629e585598c7963f1621e590cc82fa27dcb17a5054a4bb9612263fa49b72c31c44dcb17ff1d72c7ffc55cb3e091972c2dc445cb0b111e72c578475092ce5853c8d3962d0a24e584d48e3963bd228e585598c3962f2620e584b98fd962ee62f65856c82ae26ecb1793055949d963bf63b659adc8ad9612563365858488d96188a3d658e8d8b5967c1235658508875624acb327906004e5961802296585388c5963a7621658b9d8f9966f722e658b158d9963a56266585688e99611a22a6585158c9962ad622658b358f19618822c6585f88d19610c224658b1887ec270cb3dd9043b4a1967a8a28e89832ccea440cb1ed104384fe963a7615ac97d2c31c46f4b172313d2c5ffc774b1fff15d2c2f14674b090511d2c78147b4b0ba316d2c2dc46b4b151112d2c5e44734b0a5114d2c2c64634b17d510d2c5bf42cb13ea58fff8ba9658721e9e9b52c5efc4d4b0add0b0f4ea962e562aa58f8d82762654b17911152c2c447d093ca59792829c2594b0c711a52c5c8c494b17ff1c52c7ffc514b0ba31852c5ef4414b0b851f92c98242d312f2585228dc96188a272584b18ec9617e22b2585668cc9611a23d409192c20047a4b09a11b5c4b4963bda352592b4832ea4a4b29850b354e4962ffe29258fff8c4965c4a2125858f8f896690a0c9e9712c5ffc6c4b2a251312c591c744b1f4f12224a89614e232258bff88896504a3c2584f88b0962be234258413890962a4e38258abe8c812504b17ff1812c9d14404b35c51fe2c7e8c5f8b08631be2c2b344f8b1dad1de2c5cec578b1d2b19e2c5bec478b2dc51ee2ca3a43b7d2dc5857182c8a6b8b17ff12e2ced14738b152f14e2c2f7c638b17b710e2c76fc7d8b2ac51762c58ac6d8b156b1362c57ec758b3ad917004ab1614e232c5863588b163a763cc58e7d8b3162b5a34c58e9189316122638c584b18a31617f630c59adc883163a563f458ac48bd162a56374599d487ec24e8b22590f8b4ed16688a2b459ea28cd16728a23459eec82cda7a8b0a7116a2c29346a8b09b712a2ceb643b59394594c08a51614fa31458bd6885163bda3e4596428b9162c5636458ab5899162bf63a4597008a91612c632458b9d889163a863c458e958b1162df61d229a22cf76418ed244585378e1163ede284596bc85ff2608b273905924811676721f3a9fc2c56b45f0b1dad1bc2c24b44f0b1e2d1dc2c2b34570b35b904b14ce16164623858e918f6163d062d858ef68d6163a86367892c2c99e4730b16fb14c2c74ac630b173b16ec486163c320c989f42c5ffc5d0b1fff1b42c274c4d0b090b1d42c5f542ca12a8585b58ca162e7626809142c57ec790b162b1642c74ec5bb134858ea3892162d9e38858f4f8a21667f232049842c244c7af120859d0282c8a7e0b08011782c2eb46e0b1f5d1382c7374760b17a11582c75b4660b0b8b1182c312c7a0b17931682c554c6a0b09d31282c2acc720b1fb31482c254c620b1ee91082c56a47c0b1d011702c27846c0b17911302c5e6411313a058bd68a816153a08fc9902cfda4440b1d2b1e02c5bec580b0b231a02c5ff4480b0a711c02c79ec500b157b1802cb3e4400b092b1ffcc5cac5ff31ee31bfcc766c4ff31f3b1dfcc321457f315090ed64cfe614e223f99fb48f7e63a562df98b7d8d7e6164625f98bfe8e7e62cf629f98abd8c7e659f221f98b158fbe62e562ef98b828dbe63dc626f98ab58ebe62bf62af98f9d8cbe617e222f984b18f3e62a5a15ac967cc59ec69f3097b127cc55ec71f3162b147cc74ac61f3172b107cc57ec7ef316fb17bcc296c6ef31f3b13bcc2c8c76f30b2515bcc56b466f31dad11bcc744c7af316e304b14b5e612f635799a80895e63a5639798b7d899e252f317ff18bcc84e4104d21798bff8f9e617be2e798abe853da6cf30a8304b1499e62f5a3a7985018a9e6164617be993cc218444f30c951e3cc22843f612c79866882fc268f31d3b123cc22ec70f3162b143cc22ac60f315fb103cc596c7f73096317dcc7c14164937b9860089ee63a763bb98b9d8aee62c5633b98e9588ee614563db98b358b6e6747208709adcc29c44b7315fb1cdcc7fec5373162b18dcc22ac43731d3b1f5cc7dac46712eb98b6682fc26d7316a10e8049ae62e2a3ab9937482d6a55731789195cc744c457336411e5cc7b3412c52cb985388d2e63bc624b98a848e2e612c628b98a968d902617316bb0ef6482e618e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x395d8ee18a5766f2a315d85bb8857612fa3e5d85d68b9762f5a365d8fff899766f3a3a5d9ce48a9763ada325d9dce8897617523c5d8ad48b17617da345d8ad6891763f1e385d8bfb8a176601a305d8e9d881762f0a3f9d842e8be762c563e889bcec5eb44f3b159d14064ee7610022b9d85d68ce763ffe239d9ce48f6763ada2d9d86108d6762a3a259d8e8e8e6761446299d848a8c676101a219d85ea8fa762a3e2e9d86168247a6d3b1fff134ece0b4753b329d0f4f4aa767f9a3d00994ec7ffc453b16e91e4ec7364593b23ed1a4ec2094493b3af51c4ec55ac513b1d6b184ec5dac413b1f6b1f8ec58ac5e3b092b1b8ec5cac4e3b08ab1d8ec74ec563b1d1b198ec301c463b161b1e8ec7fec5a3b301d1a8ec247c4a3b311d1c8ec258c523b1e2d1c764c4762f5a211d8fff8f8762e3a2e1d84be8d87613c6261d98068e87616ee2a1d848c8c876155a221d852e8f07658aa2c1d85ac8d07614a6241d8bfb8e0762b96281d959a8fcb2603b1fff100ec2f547fdb387517f6c85d46fdb0b7713f6c547c77db33ed15f6c25f412c533ed85168e3b247db1fff1ef6cd9b45bdb091f1af6c2f544bdb38751cf6c85d453db0b7718f6c547c43db3f6d1f76c5f145ddb1f051b76c5c144ddb22ed1d76c58b455db0a2d1976caf646c8122ed8ad68f3b63a762ced9a3c8d3b62c5624ed84038e3b62f5a28ed85898c3b62e3a20ed842e8c0327edb1fff17b6c8c346edb15ad13b6c74ec76db08bb15b6c58ac66db08ab11b6c57ec7adb165b16b6c2c946adb097d12b6c258c72db0a4514b6c211462db17f710b6c7e3c7cdb0b111736c26a44c91366d9196899b6125a3a6d8f168a9b66a1a326d8bd6889b63ffe3c6d97968b1b6615a346d8b15891b62ad6386d8a6d8a1b63db6306d8afd881b66c823fad84ca8beb652ea37ad8ed689eb616763bad845d8aeb6125633ad845588eb629d63dad8b2d8b6b655a235ad8592896b6601a39ad85428a6b618ba31ad8f6a886b612fa3ead85088bab616ee36ad962a89ab614a63aad8ee98aab639e632ad8ae588ab62f223cad970c8b2b62dc234ad85e2892b63a1238ad86028a2b611a2088e9856c74ec415b09e30ed64fcb65c32362c9796c778c6e5b08851396c76b4765b36411596c74ec665b162b0ab548cb62f5a3d2d8ad68b4b63a76352d8b15894b629b6392d8f6d8a4b61976312d84ca884b65d223e2d8bd68b8b618ba16d49b16c5c8c4c5b1fff1d16c78b4545b0c2d1916c258c445b151f1e16c558c585b080d1a16c2e8c485b0c4306114e0b62f5a282d8fee8c0b63dba202d8ef68ff3619762fcd8b5d8df362c5627cd8e958ef363f362bcd8e9d8cf3616d623cd85fd8f73675ea2dcd8ad68d7363b5a25cd965c8e7364dea0b2494e6c5eb4639b1fff10e6c24947d9b1fc51766ca3346d9b1e9f1366c7f74759b1edd1566c77b4659b0cbb1166c5aec799b162b1666c74ac699b1d3b1266c2dac719b0bfb10fa4a3363ffe30cd8ee1883365e9a3f4d857c832da5e9b17ad1ba6c7ffc4e9b16e91da6c7364569b380d19a6c5674469b0a5d1ea6c31745a9b085d1aa6cd8344a9b224d1ca6c56b4529b1d3b18a6c58ac429b14db1f26c7b6c5c9b3e891b26c26544c9b097d1d26c5b54549b0b771926ce1d4123d224d84008f1362e462c4d8fff8d1362b22244d97868e136123e284d84968c1363c5a204d86168fe362a3e2f8d84068de366a1a278d8ab18ee3613c62b8d84be8ce363b5a238d85bb8f6363a762d8d962a8d6362c56258d85298e6363b56298d860d8c6362a36218d8a6d8fa363db62e8d8ee98da362b96268d848c8ea36132a2a8d970c8ca361746228d85ac8f2363daa2c8d86218d2362d22248d85088e2361846288d8ee08c2362f22208d84658fc3613c22ab49786c7ffc6e1b0bd51386ce1d4761b21751586c2ddc661b151f1186c25f47a1b162d1686c28b46a1b09631286c57ec721b1ffb1486c58ac621b08ab1086c74ec7c1b1f6b1706ce0d43b59360d85d6898363ffe3a0d99f28a8361466320d96f28883629f23c0d85298b036111e340d8fc5890363f921d6c9c06c5eb4501b171d1806c5eb4401b1f3d1ffac77b45feb0bbb1bfac58ac197527f58fff8efd63dde2bf5997a8cfd66b0223f5865d8f7d62d762df58b158d7d63a5625f58e9d8e7d616d629f585fd8c7d675ea21f58ad68fbd63b5a2ef584668dbd6486a0962937acaae414e13af58f248abd62a923640997ac9cd445eb1e491e7ac552459eb36411a7ac95a42ad524f58b158e3d63a761dac947ac300461eb1715107ac32547eeb0cc117bac218418813775970c8288a4eeb0c011dbac5eb456eb3c6119bac2a5446eb0c951ebac25745aeb09e51abac20644aeb09c106204e5d613ca0c4094bac24b462eb1e2d115c485d62aca3e7584068b9d6699236758e88899d6179a2db49d3ac5eb454eb1ded193ac31f47c692275962a8f1d6432a2c7585298d1d61766247586398861270eb3795143acd6d458a930758bc9881d614a63fb585c98bed6106637b58ee98e5a24f6b2e1905e24eed618022bb58ac88ced62eb223b585ac8f6d616421e9096dac7ffc536935b599248a2d24b6b1f5d1cdac73743ad929b585288c6d613a621b58bc98fad63fe62eb585058dad62d2a1754935ac7ffc756b17a1115a4aad63a0232b58bc982e4a456b33d50f774f2d62f5a2cb59fb48d2d63a5624b58b3e8c2e2716b162d1b204a2d618e230b585ea882d614a23f358b288bcd63a2226089b9ac5e4c13e527359f1a8ecd64a6a17fc959ac232c666b16cb119ac5e4c7a6b1e53169ac2e2c6a6b09b31eaa494d62af639358b958a4d63e7631358466876b2426b210904bd4f8d62ffa2e358b3d8d8d62af626358b158e8d62e562a358ab58c8d62bf622358f9d8f0d612c62c358ad68d0d63b5a24358a968e0d6199a3640941ac23444f0130359aec83002406b20e90b7d4ff562f5a2fd58e918df56164627d58ba18ef562d062bd584c18bda267ab17ff11eac7ffc7bab22d516eac327c6bab1d4712eac795c73ab) (ReplayFast.packedGroup 6 0x2b9384e48ce4e552623938ee08f64e18822d9385158d64e2a5625938f958e64e2c5629938e958c64e115621938e7d8fa4e17f62e9384dd8da4e3a46269396c282c8a75271d4304b14aa4e10023293863888a4e2e463c938fff8b24e3a02349385348924e18d238938ed28a24e162230938b428824e14a23f1384e98bc4e2ba6371385e989c4e2f263b1384298ac4e3ca63313841988c4e3b663d1385398b44e3fe6351385058944e3d96391384a58a44e15e631138b4a8844e6fc63e1385e28b84e48263613858e8984e3ec63a1385d18a84e2dfa3213846a8884e2cb23c138fe68b04e2c3234138f0282dc2482717231c09c5ffc50271fff1809c238c4027087d1ff1c5c645fc721a505d14df8e2e4627e391f18ef8e17462be38b7e8cf8e3fc608d491f1c5c8c7bc70b6316f1c758c163935e38ee98978e146639689cf1c2e4c53c71f9318f1c5e4c43c708531f71c274c5dc708b31b71c29444dc733c91d71c2c4418d12ae38bd68cb8e17d622e3840d8f38e2c562ce38b958d38e197624e38afd8e38e3df628e38ef68c38e3a4620e385918fd8e3a862f6385718258a6ec70c7113b1c2eb476c71fff15b1c5ba466c73d8311b1c2fd47ac72f3d16b1c77546ac7093512b1c30d472c71eef14b1c247c62c7207d10b1c810c7cc730431731caf0c6cc73a231331c294c74c71dd31531c28cc64c71cf31131c572c78c716511631c294468c733c91231ce5a470c728b51431c744460c70b111031c2e4c7f471f9317d1c594c6f470b7113d1c5e4c7747085315d1c794c6747080911d1c7fc47b471ee116d1c2ccc6b470ab312d1c2dcc734716f314d1c27cc634708b310d1c75cc7d471de91751c2fa46d4709c91351ca28c75471d6d1551c59a46547151d1151cd28c79471e9f1651c2ff44e4534a3970c8928e178a38a3845c87f0a51470bad1851c7ffc41471fad1f91c75945e4717a91b91cd10c3c51272385d68ec8e3ffe2b238eb68cc8e2cd223238fe48f48e2e722d2384478d48e39f225238ac18e48e164629238e7d8c48e15f621238b158f88e12562e23858d8d88e1936262384ec874e2744708011511c2eb464470c531111c7acc78471df31611c77a468470be91211cff0c70471d6d1411ce72460471d1d1011c308412293fc384008bf0e3aca37c38fd489f0e122a3bc38ea0874025787080119e1c2eb447871fff1ee1c20145b8724c31ae1c294c4b870c531ce1c7acc53871de918e1c2fa443872ac31f61c223c5d8715051b61c2ddc4d870bc91d61c772459852ac384008cb0e175a22c38be48f30e3f922cc38e808d30e3f521d6c9261c31c471870bad1461c7ffc61871dd31061c28cc7e87165117a1c29446e87396913a1ca2d476871d1115a1c2e4c6687165311a1c2ddc7a870b7116a1c5e4c6a871e5312a1c541472871ff114a1c7b8462870ab310a1c2dcc7c8716f31721c27cc6c871d731321c223c74871de91521c2fa464871fc91121c75b478871d651621c5ea4688709151221c5b6470870ba51421c22d43fb1304392da82eb240870b8b1fc1c7e2c5f070c4b1bc1c5e4c4f070a531dc1c554c570709d319c1c28cc470709531cb44f60e3ffe2d8394c18d60e7bfa1e9e92c1c24d47307170d179e4a60e3ffe31839f018860e6d063e838f778ba0e127a3bfc9b41c2eb44d071fff1d41c9ff455071dd51941c30d44507091f1e41ce5f459070a531a41c774c49070a331c41ce5a451070b931841c254c410717931f81c554c5e070ab31b81c27cc4e070c4b1d81c2fa456071d151981c2c5446071d651e81c74743ad92d038ea0854526a0708011281c2eb472071da91481c56a462071d6d1081c20a43a013e0385d68b80e3ffe36038eae8980e77fa3a038e6e8a80e3eba32038eb68880e17163c038fc58b00e189634038bc98900e14a638038aa98a00e13a6300385198800e12a63ffd9cb48bff6123e37fd861a89ff63e1a2f3c9dfec7ffc57fb1eef19fec24d447fb1e8d197a4f7f653fa2dfd8eae8d7f6587225fd849a8e7f62e1a32f494fec31c463fb1fff10fecbef47dfb1dd5177ec24d46dfb0c35137ec7bbc75fb091f157ece1d465fb207d117ece5f479fb0a53167ec774c69fb0a33127ec572c71fb3e7d147ec594461fb0a51107ece5a47efb2e1917bec74446efb0b9313bec288c76fb0b7115bec5e4c66fb150311bec2c0c7afb1ee116bec2ccc6afb0ab312bec78a417d1397d8ef98a5f63a2a317d8eb2885f616ca39c89f3ec31c45cfb17231b3ec774c4cfb0a331d3ec73cc54fb15cb193ec594444fb0a511e3ecb86458fb0ba31a3ec744448fb0c231c3ec284c50fb0b71183ec20241789207d84658fef660ea0aca97dec22345e7937bd8bb185a624f7b15e50b6a4eef62f52240c95dec2f243ad933bd970c8308a477b0bad1edec232c5b7b16cb1adec5e4c4b7b1e531cdec2e2c537b09b3168a4c6f6131a1eee90dec2eb47d7b1723175ec2acc6d7b09b3135ec5e4c757b1e53155ec2e2c657b1ecb115ec5b2c797b1d6d165ecb864697b0ba3125ec540c144538bd85298a2f6144630bd8ae58b862417b0bd510ba4fcf62a0a0b24979ec7ffc6e7b27f5139ec2854767b3e3d159ec31e4667b32f5119ecaa747a7b0cb7169ec55e46a7b1e9f129eca774727b1d49149ec32ec627b16bb109ecfb746eb93e3d997a8b8f63ffe363d8eae898f6539a3a3d954e8a8f6196e323d8e6c888f66d3a3c3d84248b0f63b8a343d99f2890f61066383d85198a0f62f26303d8529880f615663fdd84f98bf76119637dd8fc589f763bd23bdd85f48af763ffe33dd966e88f767dba3ddd94ee8b7763d3e35dd9f2e897766f2a39dd8f8282dda53bb17ad18eec7f7443bb1edd0ef64fb7619762edd8b5d8db762c5626dd8e958eb763a762add85b58cb7617f622dd8ad68f37659721dac966ec5eb469bb1fff126ec957471bb1e9f146ec7f7461bb1edd106ec77b47ebb0cbb17aec5aec6ebb162b13aec74ac76bb1f9b15aec74ec66bb0b6b11aec2fec7abb0b2516aec56b46abb26f50ed6495763ffe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d6d154dc759465371d15114dc245479370c0d164dc2e9469370b4d124dc790471371d41144dc214461370b11104dc78647e370899178dc7ef46e372a1b138dc8c6c76371fc3158dc738c6637084305d148c6e2e463d1b8fff8b46e1206351b85e18946e6616391b84478a46e1606311b85d18846e17c63e1b8a7e8b86e12c6361b8f098986e119a3a1b8ae687ab2543715fb190dc2fec4437162b1e0dc74ac58370c6b1a0dc54ac4d15241b84068e06e417a281b8ab28c06e67ca201b8e8a8ffae6e6a083297f5c2eb46fd71fff13f5c7eb477d70bed15f5cc4ac67d7084911f5c31247bd70a4916f5c77146bd70cc512f5c7b1473d733e514f5c20cc63d70a3310f5c78cc7dd717931775c294c6dd715531375c2dcc75d709f31575c262c65d708cb1175c2f2c79d715731675c7e2c69d73a231275c772c71d70cb71475c2be461d73ad91075c8dac7ed7090317b5c7c0c6ed7091d13b5c223c76d70b1515b5ccc2c66d7080d0a8f48dae2f5a3d6b8b918b5ae3ffe356b8511895ae3f86396b86068a5ae101a316b85a6885ae2a3e3e6b9fd58b9ae6752366b9345899ae18d63a6b8f358a9ae2c56326b8b95889ae19763c6b840d8b1ae3bda346b860c891ae16d2386b8fc78a1ae1486306b85de881ae39c60ba29fd5c28ac5f57152b1bd5c58ac4f571d2b1dd5c31ac57571e5b19d5c7f6c47571d7b1ed5c2dac5b570bfb1ad5c862c4b570a611cd5c7994535722ab18d5c7b444357330b1f55c2ec45d571d831b55c24c44d5709631d55cd90455570a2d1955c33343d5922ab85d68f2ae3ffe2cab84478d2ae415624ab8e8e8e2ae185228ab848a8c2ae16ca28809055c5c8c7e571fff1795c223c6e5708391395c5f6476570b511595c5b6466570bb11195c290c7a5709311695c2e8c6a5736411295c558c72570ccd1495c5e0c2ce9312b8fff884ae40fa3e2b905e8b8ae2a3e362b9645898ae5c323a2b91158a8ae196e322b857c8f0aa445715791bb14f0ae3ffe2c2b8b748d0ae7596242b8b3c8e0ae12f2282b8fc78c0ae111e202b8ea48ff2e16622fcb98e58df2e3f6227cb85d88ef2e67522bcb84688cf2e145623cb8a958f72e2c562dcb8e958d72e3f3625cb85b58e72e164a29cb8fc28d90263970c6b10e5c79ac7d97162b1765c5cac6d970a2b1365c206c54d13acb86008ab2e2f5a32cb8b9188b2e3ffe3ccb9b858b32e144634cb8fe18932e446638cb9f798a32e3a9230cb95258832e2c563f4b85158bd2e1976374b99d489d2e4d163b4b8ef68ad2e14d6334b8f3588d2e12563d4b8b958b52e14f6354b840d8952e1432394b860c8a52e2ed2314b85b48852e18823e4b8fc78b92e2a52364b85218992e11fa3a4b8ab182e8a54970c711925c7e6c44970b251e25c2a1458970bbd1a25c8e2c48970b931c25c314c509717931825c294c409709d31fc5c53cc5f170a331bc5c59444f170a511dc5c2f1457171d1119c5c202416e1238b84008f62e6bc62d8b85298d62e11a6258b85258e62e6016298b858e8c62e3b4a1d0090c5c21c47d171fb11745c33446d1709311b2049a2e18023a8b99d48aa2e10e2328b8fd888a2e2da23c8b8e988310259171ecb1a45c572c49171dcb1c45c5e4c51170a531845c554c411709d31f85c314c5e171e331cb44dc2e3ffe270b84818ec2e3e062b0b84478cc2e3a92230b8f688f42e6c162d0b8b158d42e18d6250b844d8e42e10e2290b85d88c42e1672210b99d48f82e16622e0b9d5282caa6c170a2b1305c2c6c741733a91505c21c464170a6b1105c79ac7817092b1605c5cac68170c9b1205c206c70170b391405cffa413b1300b86388802e2e463ff38fff8bfce679237f385b289fce12223bf385108afce13a633f396da88fce2e123df384ba8b7ce2f2635f38ff9897ce141639f38ec58a7ce2d2a31f38416887ce2c261f549f79c20045de70c711b79c2eb44de71fff1d79c272455e7151d1979c747445e735b31e79c2e4c59e70c531a79c594c49e717931c79c294c51e71e531879c334c41e709d31fb9c2ccc5ee70b731bb9c53cc4ee70a331db9c572c56e71d7319b9c594446e70a511eb9ca2d45ae716e11ab9c59044ae70b111cb9c2ddc52e70a2918b9c778442e717f71f39c20245ce71ff11b39c7f644ce716d91d39c89cc54e71e9f1939c54f468e52273970c8f1ce3f862c738f9c82f1268e717ad1239c5be470e72ae31439c7fa460e715691039c77b47f670cbb17d9c5aec6f67162b13d9c74ac77671e1b15d9c7e6c67670b6b11d9c76647b673af516d9c2564164935b38400896ce3ffe39b39af18a6ce14a631b38ab9886ce11e63eb38ef98bace122a36b38ab289ace16ca3ab38a8f8aace3a0232b3861488ace111e3cb3856c8b2ce11f234b39c99892ce3a9238b398ac8a2ce3da230b38592882ce150a3f339e998bcce17623733863589cce3cd63b338b158acce2e563333851588cce103632589e99c7ffc5a670bd11a99c2cc44a670cb90fc74e4ce7a022933865d8c4ce2d76213384dd8f8ce2c562e338e958d8ce1156263386358e8ce16d62a338f958c8ce75ea30649119c7ffc78671ea91619ce78c686735e31219c294c70670cb31419c77cc60670a4b1019c7d2c7fa73ed317e9cf4046fa7153d13e9c32ec77a709bb15e9c7a7c67a7162b11e9c22ac7ba7080d16e9c2fac6ba71f2b12e9ccd4c73a733a914e9c2be463a72a9310e9c27242fd13ed384008bb4e3ffe36d3982989b4e3d3e3ad384068ab4e15f232d399a988b4e3a023cd385348b34e552634d38b9c8934e139238d386148a34e3fd230d384478834e17d63f538bf58bd4e3da237538b1589d4e12563b53858d8ad4e1936283099a9c200446a70bad1ea9c5c8c5aa717ff1aa9c7ffc4aa70c211ca9c2f0452a733c918a9c245442a72db51f29c274c5ca7091d1b29c5e4c4ca71ff31d29c282c54a71d4b1929c7b2c44a716951e29cb86458a71f551a29c7f0c48a716131c29c27f450a708690aa14c14e180220538bd68fe4e2df22f9395718de4e183227938ff48ee4e1182) (ReplayFast.packedGroup 6 0x39178f358a45e3f62311784388845e2c623e178b68831025c2f1fff150b4d85e15863e88930bc7ffc742f3817150bc55f42e3d3217920d8885e6e323c178fc58b05e4086341785298905e146633e49c0bc7ffc502f3fe7180bc751c402f1e351e5a4ff9e2f5a2fe78fff8df9e2afa27e78bb38ef9e404e3b6695f3c59ac176133e7860088f9e12623de79e248b79e3f1235e78b9087f924bcf15691cf3c566453cf1fe918f3c2fac43cf162b1f73c546c5dcf099905ac4db9e404e26e791938eb9e61ce2ae784be8cb9e2f5a22e784b18f39e145a2ce785228d39e694e24e785928e39e3bda28e78e948c56261cf17ad1073c5f147ecf1f0517b3cbc9c6ecf0a2d13b3cd29c76cf167d0ef64ad9e14e233678bd688d9e3ffe3d679d238b59e144a35678b128959e2f8a39679c938a59e3d3e3167920d8859e46763e678a8f8b99e196e36679d6c8999e404e3a6797938a99e2f46326785168899e3d5a3c678a848b19e694e34678ef68919e6b4e38678b158a19e145630678ab58819e67523fa79b208be9e126237a78fd889e9e14d63ba78f358ae9e125633a78b9588e9e3b363da7840d8b69e4a820a189ad3c31ac4b4f268b1cd3c78ac534f152b18d3c24ac434f1d2b1f53c556c5d4f163b1b53c2dac4d4f36411d53c862c554f09311953c7e84454f0bb11e53c7f94594f1db50f7a4d29e158624a785898e29e7d1228a786038c29e2c5620a784958fc9e3c563bc69793ceb646e4f23271393c258c764f2bc71593c55ac664f2d2705b548c9e2bf63d2785fd8b49e2c5635278e958949e2a563bc69c93c5eb4524f1fff1893ca31c424f0cb71f13c871c5c4f2ae31b13cbb1c4c4f0b231d13c748c544f1ee31913c809c444f1ded1e13c7974584f1d431a13c3064484f09631c13ccea4504f0bfb1813c74ac2a552027865d8ff1e13762fc78b158df1e115627c78f958ef1e675234fa95e3c778c678f088511e3ce2d43d593dc784f98b71e3be635c78bc98971e14a639c785c98a71e106631c799f28d78a438f2ec71f63c7a0c16452ec78e7d8db1e3df626c784fd8eb1e2c562ac78b958cb1e115622c785158f31e10362cc784b58d31e675224c78fd88e31e5df608709463c7ffc618f213b1063c79e47e8f0a7917a3c223c6e8f1f8f13a3c2c14768f1d0515a3ce21c668f1cfb11a3c27ec7a8f162b16a3c22ac6a8f156b12a3c5a6c728f15fb14a3c25ac628f364110a3c258c7c8f1e311723c5d0c6c8f1fb91323c30e417613a478fff8a91e6176324792238891e18f23c478b7c8b11e42760cb69a23c31f412c524478fff8e11e3a9228479f838c11e610e2047865b8fe1e42762f878f3c8de1e14f2278784478ee1e3f1e2b879c438ce1e39f62387857d8f61e2df62d878f7d8d61e13f625878b158e61e125629878e958c61e2e56218784558fa1e2ad62e878afd8da1e29d62687862d8ea1e2d562a8784b58ca1e164a22878fc28f21e108a2c879b208d21e12c624878f668a0d2710f1d231443c230c7fa930879d6c8821e51f625069f83c28ac5e0f152b1b83c58ac4e0f1d2b1d83c7e6c560f1cfb1983c2fec460f0b251e83c2c8c5a0f1d231a83c544c5ec525078bd68e41e675229079a7d8c41e2c562107865d8f81e3ef62e0797fd8d81e2cd626078f358e81e12d62a078e958c81e2e56220784558f01e18b62c07840d8d01e13f6240785928e01e183228078e918c01e2b7220078a898ffee3cba15c297fdc5eb46ff71fb113fdc21c477f736fb15fdc2db467f72efb11fdc7fac7bf7081b16fdc74ac6bf7172b12fdc316c73f71efb14fdc2c9463f71d2310fdc76e47df715130ae14bbee41b20c009b7dc30044df717ad1d7dcab8c55f71ded197dc286445f70c191e7dc5b0459f7176906204d3ee180224fb86358e3ee17d628d8947dc5eb461f7387b107dca6ec7ef70b2317bdc748c6ef70b4313bdcc5ec76f71ded15bdc7a7466f70c8311bdc258c7af715fb16bdc2fec6af7162b12bdc74ac72f70beb14bdc54ac64b1317b865d885ee2d763e7b84dd8b9ee2c56367b8e95899ee11563a7b86358a9ee17f6327b8f95889ee12c63c7b99d48b1ee2dc6347b8fd8891ee2dea1eac9c3dc300450f717ad183dc2db440f71f431fddcab8c5f771d231bddc73ec4f7709fb1dddc58ac577708ab19ddc28ac4777096b1eddccea45b7708711addc28644b771fb11cddc5b04791529bb86008c6ee2f5a21bb8e7d8faee3df62ebb84fd8daee2c5626bb8b958eaee11562abb85158caee197622bb840d8f2ee12d62cbb99d48d2ee3bda24bb850c8e2ee3f6228bb8f948f22a61771fff105dc7a7c7e772feb179dc906c6e77151f139dc75247677233b159dc32dc66770af91e9d48cee2af2213a9e9dc7ffc5a77313b1a9dc59e44a7709791c9dc7e3c52773fcb04474c4ee3a923a3a909dcdd8c7c7733e5171dc28cc6c770a53131dc7e2c74453a3b85d68a8ee75b2323b9d2d888ee40fa3c3b90218b0ee5916343b8eb6890ee5c32383b8ace8a0ee3aca303b9bad880ee12063fdb86008bf6e2f5a37db8b9189f6e3ffe3bdb950d8af6e661633db844788f6e16063ddb85d18b76e17c635db84b18976e119a39db8f568a76e2b9a31db8b168876e5b6a3edb85888bb6e2fee36db946d89b6e67523adb93458ab6e4eb232db9dac88b6e14323cdb86358b36e12d234db8b158936e188238db865d8902251b717ad186dc7cac41b708ab1fadc26ec5eb70c7d0ef64dd6e2e46275b8fff8ed6e3f862b5b84218cd6e3c86235b85d18f56e3f1e2d5b950d8d56e2ac6255b84b18e56e108a295b85928c56e3f36215b862d8f96e2c562e5b8e958d96e1456265b8b3589a2a74b70801152dc2eb464b71723112dc5ffc78b71fff162dc292468b71dc5122dc2d1470b70cc5142dccf9460b70833102dc30cc7f370a3317cdc58cc6f371e3313cdc5e4c7737085315cdc294c67371e5311cdc554c7b3709d316cdc7ecc6b3716f312cdc27cc7337098b14cdc792c633708cb10cdc2f2c7d37082b174dc7e2c6d3717b3134dc772c7537)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ded1ef7cd7bc5bdf286f060c4d7be180225ef85388e7be17d629ef840d8c7be2c5621ef8b958fbbe14562eef8ab58dbbe3cd626ef84388ebbe3f622aef8f048cbbe2d8237d89177c5c8c79df0bed1677c74a469df17291277c73dc71df168f1477c536461df09791077c2f147edf2b6f17b7c2c0c6edf0ba313b7cb29476df1d850f0c4adbe6d32336f913985b6246df35691eb7cc3a45adf0c191ab7ce5bc4adf358f0bf74e5be1002296f8bd68c5be2b42216f8f508f9be3a022e6f90138d9be1726266f86298e9be2f262a6f85298c9be29e6226f85198f1be2b962c6f99f28d1be5c32246f9a578e1be3bda286f8ab48c1be7f5e206f846c8583a7f5f0b6917d7c55a46f5f0a4f13d7c583c775f167915d7c5a14178933af8fff88ebe7d5e3daf94578b6be3a8e35af8f1388f5a4b5f17fd1cd7ce684535f09d518d7c59ec435f1e2d1a844fabe18022eaf85388dabe3ffe26af84a88eabe2aa22aaf8bb38cabe3c6a22af9fb48f2be3a562be69657cf9dc12c534af8b4e85eb2495f17a51c57c7d343f6928af84008c2be14e220af8bd68fcbe2e462f2f8fff8dcbe671e272f8e8f8ecbe3e3e2b2f854f8ccbe2d3e232f8aa38f4be16ce2d2f8b2b8d4be159e252f8f578e4be4e6a292f8eea8c4be126a212f861a8f8be3dde2e2f848f8d8be6f1e262f93278e8be15422a2f8ad08c8be3d42222f8e808f0be17262c2f86298d0be12a6242f9d6c8e0be5d8e282f90138c0be464e202f8bc98ff3e14a62fcf8aa98df3e2de627cf84f98ef3e11962bcf8ae58cf3e189623cf9b278f73e3d3e2dcf9b8c8d73e5c3225cf99a78e73e4e9e29cf8a8f8c73e5e4e21cf85f18fb3e2f462ecf85168db3e174626cf9a538eb3e3d5a2acf8ef68cb3e2a1222cf8b948f33e6b4e2ccf84478d33e2c5624cf85818e33e2ad628cf8e758c33e12b620cf851d8fd3e3f862f4f9b208dd3e3f0633e693a7c5594769f080d15a7ca53c2c29334f8fff88d3e2cf23d4f84bc8b53e3f1e354f84478953e6396394f8b1c821c2529f0bad18a7c7ffc429f0a231f27c9ca45c9f091d05d24d93e709e17ac9327c5eb4749f1fff1527cad9c649f3c171127cdc64789f1e9f1627cbb1c689f20271227c8c9c709f0b231427c748c609f1ee31027c7a747f1f096317c7c750c3bd9378f8fff89e3e29b23b8f8acc82dda571f32b50b794ce3e3c6a3dd891c7c23647b1f14d9053b4b63e17aa32169ac7ce63c4b1f20e90fad4e63e1802298f864a8c63e152a218f86508fa3e10ca0c409747c53646d1f157d04fb49a3e3a023a8f84f087a62551f1fff1947cc43c451f1e271e47c545c591f0b3f1a47c5a7c491f1e351c47cc23c511f3c8516bb4c23e14e2208f850c8fc3e17d62f0f8ff58dc3e1036270f8b158ec3e3a562b0f8b958cc3e2ad6230f8b9d8f43e3cd62d0f8ad68d43e3b5a250f8a848e43e17e2290f8ac487ec2621f08011087c29c47c1f17231707c7ffc6c1f3f971307cef5c741f1e3f1507c74fc641f1ec71107c271c781f15e71607c779c681f1cd71207c7f3c701f166f1407c737c601f171f1007c73dc7fef14d917fbc95dc6fef17ef13fbcf5dc77ef0aa115fbcccdc67ef15a111fbc7a847bef0a1916fbc558c6bef1ee312fbc2c1473ef088514fbc740463ef0beb10fbc206c7def168f177bc2e4c6def0c53137bcbb1c75ef162b157bc5cac65ef1793117bc294c79ef0b23167bc55ac69ef1e6b127bc53cc71ef0a33147bc572c61ef173f107bc2fc47eef1fb117bbccf946eef0ba313bbcb86476ef097915bbc78c466ef0bc511bbc2614149d3d778f3e8d5da5aef0a2b19d44d5de14fa297692bbc58d472ef35691beb4a5de5cee317785cf885de106a3a589f3bc95a42bf52e7785ea8d9de782e2677955b8e9de44ee2a7791938258a64ef1e5d0e91489de14e23c778bd68b1de5d8e34779013891de74b2387799d48a1de14c230778ef6881de3f2a3fb7862a8bede145637b78f1589ede2c563bb784958aede17d633b78fed88ede3af63db786038b6de3fd235b78f2e896de3a4639b785898a6de2e7e31b79b8c886de48363eb78aaf8bade2e5a36b792d489ade3c123ab78e828a4aa556f0a71195bc2864456f0beb1e5bc206c596f2f571a5bc58ac496f172b1c5bc5cfc516f156b185bc79ac416f37191f9bc906c5e6f1fb11b9bc21c44e6f155f1d9bc7824566f093105f84ccde1802233785388f4de15422d37850c8d4de17d625378bf58e4de103629378b158c4de125621378b958f8de14562e378ab58d8de3b3626378f358e8de3f622a3784388c8de3c12223785f88f0de190a2c378b188d0de15a20c40921bc2864706f3b59141bc206c606f0931101bc5cac7faf1e6b0fd84bf5e4d16155e9bebcc3a44faf3c61050c4ef5e3ffe2bd792eb8cf5e3a8e23d78f1a8e0e27baf3dc716ebc2f546baf15650f0a4975e63ae39d78f1a8a75e4b3217fc98ebc7ffc43af1d1f1f6bc7c7c5daf0a9f1b6bc551c4daf0b671d6bc5d9c55af1657196bc2b3c45af1eaf1e6bc9cd459af0b771a6bc775449af09351c6bc30d451af14d9186bc7bbc41af091f1fabc578c5aad2f578bd68dd5e1036275795718ed5e2e562b57854e8cd5e3df60b2291abc31ec7aaf1cfb10424b55e3ffe355797638955e68ae39579d028a55e164631578f4f8855e54ae3e578b158b95e17d63657850c8995e15423a57910b8ad9a54af0a71192bc28ac44af3b171e2bccea458af1e09194c4d15e18f62457853d8e15e2c56285784958c15e145620578bf58c9627f2f17ad17cbc7ffc6f2f170513cbc985c772f25e715cbcb85c672f157d11cbc747c7b2f1f1f16cbc2a7c6b2f154712cbc751c732f0b6714cbc5d9c632f165710cbc2b3c7d2f1eaf174bc9cd46d2f17f7134bc7754752f0935154bc30d4652f08d9114bc7bbc792f091f164bcbb1c692f3b17124bc58ac712f0beb144bc7fa4612f0a19104bc79747e2f0aa1178bc748c6e2f2b67138bc885c3d3d3b1786008ac5e145633178ab588c5e67523d179b208b45e14323517840d8945e2e56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ec18529879cabd831fff3760c799c9d8353410f575db06180256c1853899b063ffe46c1afa09eb064d5e6cc0ad60c5ff4d583167b2560c55ece583162b2960c5cacc58315fb2160c7cecf98309632e60c78b42b596cc18fff93306a68274c18aa39530616ce64c1939a91306de8278c18eea96306126a68c1861a92306123e70c1bfa09430639b260c19e0b9030660862b66bfa0c7ffc96815f419f5795d02de831fff27a0c9cd4ee8309350f7755d063ffe6741a9a091d064e6a7b41849a96d063dde6b418bd092d06196e734194578aa3aa6831e35147458d063ffe43418f1f9f5063a7e5d418f639b506138e4d418af39d5063bce55418e6b995063f9e45418b379e50639be59418b8f9a50679fe4941a8a09c5062dd22a8ea8a0c56dcc2831cd920a0d1204fc83167b2f20c25ecdc83162b2720c74acec830a2b2b20c55accc8315fb2320c7d6cf48316fb2d20dd204d483173f2520c55e4e4837c412920c2a84c48317a12120ca2fc2fdd7c41a7c0971062fde6c418b1a8c75298831cf73a20c2464a8832c553220c865488830a533c20c583cb0831cf33420c572c908317593820c2d64a0832e193020c284480831f693fc0c2f14bf033e0937c0c7a14149d4f81856e9de06cf0257818abe873dacf030bad23c0c5c8cf70317ff2dc0c7ffcd7032c5525c0cde54e70323bd29c0c294cc70333e521c0c2eccfb030c732ec0c73ccdb03154b26c0c572ceb0338752ac0cb864cb030b9f22c0c2f14f3035e812cc0c558cd3030b0524c0c2e8ce303168f28c0c284cc30320b920c0c7f0cfd030a1d0bde57a0614e26e818b9193a0612c6768185f195a0617466681be4091a067d127a818e9696a063e5a6a818aaf92a0617e27281840694a063a0a6281851190a061606168ebe40c7e0cb9030ac33640c308c9903080d0aaf5d206164654818e91992063dc63a92a240c29c4f1030bad2c40c5eb4d1032aff2440ccbfce10317fd2840c7754c10308352040c2e7cfe033c172f80c75b4de0330432780cfbfcee0335bf2b80c5cfcce03157d2380c578cf6031f952d80c3154d6037a012580c258ce60315fb2980c77ecc6030bfb2180c5fecfa03162b2e80c24acda031d2b2680c5cacea03159b2a80c7f6cca031cfb2280c746cf2030bdb2c80c586cd2031d232480c2464e2031f832880c7974c2031f432080c230cfc030b592f00c2cd4dc030a4f2700c583cec032ce52b00c5764cc030c852300c78243f697a018538968063a866a018e919280639f67201857d9480613f662018b159080612567c018455970063b566c018ab5930062bd67401860d950062a366401849d910062b7678019f44960063b36680184b5920061232700197ff9400617e260018642900062b123fff8f6882ec25fff0a711bffc5dc44fff1e091dffc22b457ff3bb519ffc2ec447ff1d311effc2cc45bff0af51affc53a42ab925ff85198a2d273ff0a7114ffc21c463ff1fb110ffc782460b13eff85e48bbfe3f9236ff8e7b89bfe2a0a168e9d7fc55e443292aff8bd08cbfe2fde22ff8b1a85ff279ff09c9167fcecfc69ff15b7127fc736471ff3f7f147fc5e8461ff17ef107fc58d453a93f7f86008bdfe4d7e377f8bfe89dfe3baa3b7f8b1a8adfe106a337f8bf788dfe173e3d7f9e0b8b5fe6086357f9adf895fe2e7e397f93df8a5fe44fe317f8abe885fe2bc63e7f84608b9fe12c6367f8654899fe3a863a7f84f58a9fe3a46327f849582bea44ff0c011e3fc578c58ff09631a3fc750c48ff1d231c3fc2bec50ff09fb183fc24ac40ff08ab1fdfc27ac5f7f096b1bdfce2fc617d27bf8afd8eefe2c562bbf8f758cefe39f623bf85918f6fe3c722dbf8abe822a26b7f157912dfcb794737f3a2314dfc2fa4637f33e510dfc294c7d7f0ab3175fccad46bc536bf99f28e1d24d7f0c011d5fc79ec557f097b195fc24ac457f1d2b1e5fc27ac597f166b1a5fcc2fc497f08c11c5fc5b0410e128bf8b1a8fcfa617f0aa9105fc541419513f3f86008bcfe152a373f864a89cfe10ca39749d9fcce7c567f2b1f199fcf47c467f173f1e9fcc4fc5a7f17ef1a9fc58d44a7f35691c9fcc3a4527f258f138f4c4fe3ffe213f966f8f8fe18922e3f85248d8fe67ca263f86198e8fe14662a3f8b198c8fe464e223f84298f0fe14a62c3f8f298d0fe2c16243f8fc58e0fe1816283f9b8c8c0fe2d2a203f902f8ff7e18022fdf8bfe8df7e3baa27df841a8ef7e173e2bdf920d8cf7e2abe23df96af8f77e2c562ddf85158d77e675225df9af78e77e183229df8bb48c77e2ad221df86208fb7e2c1e2edf85208db7e162226df8af18eb7e75022adf84b18cb7e694e22df85b28f37e2b9a1754966fc817c69bf17fd126fc775471bf0835146fc2e7c61bf3c17106fcdc647ebf232717afc82f46ebf155f13afcb57c76bf162b15afc28ac66bf359f11afccea47abf35ef060c4b57e18d6355f8f758957e2b36395f8f3e8a57e14e2315f84b18857e694e3e5f8b968b97e2afa365f992f8997e10e23a5f8f048a97e2c720c84992fc300444bf0a711e2fc230458bf33a91a2fc5aa448bf152b1c2fc741450bf1d2b182fc2dac17e1205f8b3d8fe7e12f62f9f8b158de7e3a56279f85158ee7e2cd62b9f8ff58d31a673f08d911cfc53647b3f160f16cfc979c39ed359f84008967e1802399f8bd68a67e2ed2319f8ab48867e3cba3e9f86208ba7e2c1e369f852089a7e16223a9f8af18aa7e14a2329f9f4488a7e13a63c9f8ae68b27e2f26349f96da8927e1726389f85b287402513f169d0ef64c27e406a209f85918fc7e3a462f1f8f718dc7e3a862cae938fcf184763f398f13a04ac7e1542331f928f88c7e2e7e3d1f97638b47e404e351f91938d93a4a3f08011c8fc5eb4523f236f188fc58d4423f17ef1f0fcb7a45c3f15a11b0fc7a844c3f1d011d0fc809c543f0b93190fc314c443f16531e0fc5e4c583f0a531a0fc794c483f1fb31c0fc2dcc503f14f3180fc792c403f08cb1ff7c28cc5fdf0bb31bf7c572c4fdf1d731df7ccf9457df2e1919f7c8bbc47df) (ReplayFast.packedGroup 6 0x6751844f89cd28ea3359928c85ed463ffe5b5194eb85a7ad6a317ad25a8c2854e6a3705129a8c78d4c6a31e7d21a8cd664faa351912ea8c280cdaa31e0326a8de644eaa345512aa8d6544ef2165518fe48d6fa8aa31f5d3ca8d0944b2a3415134a8c297c92a3368f38a8c9614a2a3157930a8cde546d7d415185389f94698a25e51933c9b946101a4e51846f9d946185a56518fa6999462b5a4651859d9e94612565a518ecd9a94610764a51843a9c9462afa52518f04989463da20c84a128d6144fb217c51852997146617a0c22b628c7d342f694c518e7d9d1462df654518b15991463a5644518ab59e1462e765990ac28c2f54d0a33dc72428c75943a2970518fff94146113e60518b4f901464e6a7f91bfa097e463baa6f91861a93e46c182091ebbc8c5eb4af231e3533c8cd6648f2351913dc8c580cb723799135c8dce44972339850e915ce462f7e53919b5298e462af24391a8309f64614be5d918bfe9b6462cf64d918abd9d6462c5655918b95996462ad645918f9d96642f3237341043b5664614e269918ed6926462b5a71918a8499482a32317ad30c8ca6044b41419185389fa462f5a5e918fff9ba4629da4e918e769da4615da56918b7699a462b3a469185b69ea46c5225a9185269aa462c9a4a91856f9ca46163e52918f1a8df02c5231fff2148d0484f9230bf52e48c2234d9231e3f2648c74fce9231ec72a48c271cc92315e72248c779cf1231cd72c48c7f3cd123166f2448c737ce123171f2848dfc44c1231cd92048cce7c2b6d7f11bd0897c463cfa6f118b4693c462e7e7711ab0895c46180267118bd691c46cc227b1185cf96c46106a6b118bfe92c4661d273119ab494c462cf6631184bd90c462c567d118e95974462f566d118ab5934462bf675118b359544612c66511bb08914462b6e79119d2c9644667526911860c924463cba71118bb49444616d261119f449044618827e118e96978463e5a6e118b60938462e6215b0bb08c55e49f015611854685fbacc2359a12308c54342abd7a11840096846175a6a11855092846adc272118b1a94846106a62118bf7908462f427c118ad0970463d426c118adb930463a02741185c99504618a6641184a9910462f2678118529960462aa668118a7992046119670118519940462b96601186259004667ca7fe18eb697f86d7c26fe1858293f862d1e77e1b3f095f862d1a173eb3f0cdc648fc32e193df0c7c0cb7c3097905115af8618024be18b919cf862d1a53e18b9f98f866e3243e1970c9f7867f5e5de1860c9b78617d64de18b159d7862d3655e184ad997862b7645e18afd9e78612c659e185f19a786174649e18a819c786144651e18be1987862cf241e18fc19fb86149e5ee18aae9bb8610f24ee185989db86114217e4ab70c3004cdc30a712370c5eb4f5c330e92d70d1d84d5c317ef2570c5e84e5c315b72970cd5a4c5c30a192170c3064f9c31e5d2e70c5da4d9c30b692670c5ff4e9c30c412a70c59ecc9c31e7b2270c25ecf1c30b292c70c54a4d1c316c12470c58ace1c3092b2870c74acc1c317ab2070c766cfec3166b2fb0c79f4dec315b127b0c3214eec33e892bb0c5dc4cec317750b9851d863b1a7b618b9f96d8696c26b61b1b0856da96c3157939b0c2684a6c316a13f3058d866ad27aa0a1b0c5ff4fac3167b2eb0c58acdac31edb26b0c57eceac32ec118a0555862ffa65618b3d915862af679618b15965862e5669618afd925863e764320b8b0c5cdca2c317a130b0c2634155d416184c68791afcc308012f30c7404dcc30b932730c314cecc309532b30c5e4cccc30a532330c554cf4c314f32d30c232cd4c30a332530c572ce4c30c4b2930ccf94c4c30bad2130c5c8cf8c321992e30cb864d8c31d6d2630c288ce8c30c232a30c2f14c8c315032230c284c1745786184c6961862b1a1e1eb430c2634119d48618a8e82fa2e0c3158d0e8b54186175a60618b919018617aa7fa19e0b97e867b8e6fa1858a93e86f74277a1840195e86180667a1841191e86e342207cbdd0c2eb4b7433d031adf5ae8610024ba185d69ce862e9253a18fa498e8612ae43a1844b9f6863dd25da185599b6863d664da18bc99d68614a655a18419996863ba645a199f28a2d2f343158d051b56686175a69a185ea96c8293431d1d0a8a5c6863b8a51a199f298686184641a184199fa862f2608caaf50c56a43a016ea18ae4889d29d430be93b50c77a4ad4317c92a9059a86ba420962a350c58b417e17aa1860096a862f5a6aa192bb92a864e8272a19e3094a862ed262a184ae90a8618827ca18bfe9728613826ca184bd9328650b20894ba50c2eb4a94309d33250c774c894317933c50c294cb1430b8b3450c77cc91431d6d3850d8c843c2950a185d6982863f6e40a184539fc862e0e5f219e0b9bc867b8e4f218eb69dc86ce4257218e8685adace430bad2390c5594f64363211eeb56c86782e6b219ee392c867bae73218ab294c863ada6321840e8745286436d2104b15f4863a0a0bf0ae90c28b46c2d6d218f168d5029a4317a13a90c26343fdd552185d487402ca43092d05f85148617aa79219ee396486924269218f8685afa92430add3890c7454a24315653090c24343abd41218fff9f886c6825e21b3109b886d4424e2185e39d8863fce5621a9a087c7acc431fff2310c2b1cf4431ee72d10d4d043a3d6a2186009288614e2722185d6948863ffe6221aee0908862b027c218eb09708629c26c218e70930863c0e74218e83950862f0e64218523910863a8e78218b13960863c6a6821984f920863cfa7021ad60940862a4e60218ba39008687827fc18e6c97f062af26fc1a9e093f06d78277c185ea95f0615ba67c19e0b91f066b7e7bc18eb696f0617922978b5e0c84e49783295539e0c86542d0d53c18bd098f0645aa0946a1e0c7c1cfb8333af154757706bd826dc1b2e0937062e4e75c1843395706122e76c0b2e0c7ffc8b8359c13ce0d4d042cad59c18fff9a706a38249c1bb609c706a6820a9ea8e0c7ffcc38353410567507062cb2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17732424c5b2ce0930ad92824c308cc0931745055c50126ba127f899ac097e262d766f8994c093e263a56778985b59cf42af13088d2e8459e2629c60bc4a3c4dae2410017b8985d696e263fda4860b5c4c77a497130be939c4c2ea4420553898ebc8fcf2c7132e1921c4c5e4c3d957d8985bc821e2bb131d1336c4c591442a14d898ef49d62617d255898ad4996263b921d00a2c4d0d84f31368312ab0566265ad20b70b4c4c20cc93130a3338c4c78cca313179330c4c294c831315533f44c232cbd131f8b3744c772c9d1337191bba5da262ffa56898b3d99a262af646898b159ea262e565a898ab59aa263db64a898f9d9ca2662825289b9e88d502c5131ea905ac50a2658aa7c8985298f822b91308cb3644c5b2c991317933a44c794ca9130b8b3244c2fcc891337190e8a5e226121a16b6ac44c77a4d1132ac305f452226148a1758b844c5694a1131629041c582261802408985389fc2629c25f0985709bc2615024f098ba39dc26102a1ed4ab84c7ea4ce133bc30a8a51c26782e7b09acd096c2660865850b584c5eb4961341d105fd5cc262ffa5309989c8fa22c6131d6d2184c7f2417d17d0985b487912ba1367713684c79f49a1358093a84c2494aa133f693284c74ac8a130aab3c84c59acb2130c3b3484d182492130c013884c29c4a21339393084d3824a681410986009f8262f5a5e0986529b826154a1714a704c3004ec130a712b04c2544cc131d5112575182618027a098538968262b226a09ae0492826a682720984a8948262aa262098f80908262d027c098ab0876c2b8131f073604ca5e498131cd93a04c7464a8135ac13204c7be4b3e1440999f282942f01330431d1156026e01268098b239202612ce5e30b804d0024a0130b073004c7c9cbc614009b3389ffc6c0625ff1b1b89bfc6dde24ff1850a9dfc6abe257f18ea499fc6a68247f186009efc614e25bf18a709afc639c24bf18bc39cfc6148e53f1856398fc62c4e43f18f839f7c62a4e5df194aa9b7c642724df18e6c9d7c62af273c0aaf8c3004cbe30a7122f8c2544f3e31d513eb8567c62f0e69f18523927c6158e71f18b13947c63e0e61f18a93907c6128e7ef1864397bc6a2a21746b778c5ff49de3167b3b78c25ecade3157b3378c58ac8de31d2b3d78c5cacb5e3156b3578c59ac95e31f3b3978dc3c4a5e32dd93178c792485e315493e78da0c4b9e329793678c5e1c99e30a473a78c2b1ca9e316273278c7c1c89e315273c78d0d84b1e309473478c536491e3515119205c3c6180250f18538983c62b2240f184a89fdc62aa25f718f809bdc62d024f718ab085ec2eee330432bb8c5ea43bd16771860091dc614e27b718b7496dc6cae26b7184a892dc62aa273718ea494dc615f222aeb1b8cb2bc86e31d433ab85f5c62ffa5d718f3d9b5c612564d71841d892baeae317fd2ab8c84d43a4565718600915c6e2e279718492965c6a68269718ec0925c617023838b8b8d40c4a2e347b130b8c591cbc61417184b19f9c62bf65e718b159b9c616b65670a738c74acece31f5b2b38c5e942e296671907482aaa8ce317c520c85e9c615425a7186009a9c614e24a71b2389c9c612a252718aa8989c6111a42718ea4931c2f8e317ad2e38c2574d8e3258f064a531c67ed274718e95951c62cd61db0b238c223488e368713c38c591cb0e31d4929a05a1c680e25e30a438c31c4e0e317232838c7ffcc0e30c4d0b4a501c618027fb1853897ec63b026fb1847093ec615c277b1b4d895ec62f4267b18f8391ec63a923838bdd8c3004b7630a7135d8d7ac4976379b12f185cec6180253b18bd698ec6194a43b18b239f6c62d5e5db1854a9b6c616b64db18fad9d6c62c5655b18e95996c62ad645b1b9e88aa12f36308e12cd8c2b84d363094724d8c7d34e36317a528d8c2a54c363095520d8ce6c42eb57eb18ea48a3a2bd6308013758c5e849d6315a13b58c7a84ad631d013358c2e4c8d630c533d58c254cb56317933558c294c956315533958c232ca56315cb3158c312c856369313e58dd2c4b96350b13658c2b1c99631d491ecc5d2c618e254b18b91992c62bf244b18bc39e2c6172e58b185a79a2c63a6e48b198749c2c615f27230a858dbcc4966160b196f4902c65c327f31956497cc68e620a22b798c75249e6314f93b98cfda4ae631d2b3398c59ac40c9473185d69ecc62e465b318e819acc62e065930a598df8c4e6632de92998cb864c6630a232198c308cfa6355312e98c24dcda631e972698c261cea63170f3098554c6175a65318b91914c6cfc279318581964c666361d6cb498c589c926308373898c53bca2631fb73098c752482630af9181a5f8c6dc627630af18da0c451d16e318ea4938c63df23924bb18c58dcac6316ef3318c549c8c630c773d18c7524b4630af914325a8c63a6e4a318bd09a182e4631e7d2918c5ff4c463167b2118db0c4f863162b2e18c55ace7a16c318bd6930c62cf67431afe8950c62c5664318be2910c683224030bc18c25a458515831bd508b492d06334f539e8520c62f42703184c6877baa0632b690f8b580c614fa43d0a018c32ecffa37dd10ef657f462cf66fd18abd93f462c5677d18b9595f462bf667d1852d91f4612c67bd1859296f462c8a6bd18e898908297a30ad50aca5cf4614e253d18f2498f462a920bf0a1e8cb4942f597dd19a5782862bba31fff36e8c78d49ba309353ae8c747caba3089f32e8c2a7c8ba31e573ce8c2b3cb3a309af34e8dfd0493a36f4138e8c7364a3a317a13828587463f4a1714a0e8c74acfda316bb12d057b463ffe6ed1ba6893b4685a276d1a56895b46a5a266d18f1a91b46126a7ad18e8f96b46153e6ad1b82887bba95a31ffd3968c7f7cd1a152d18fff98b46b9a26750a168c31bcf9a314ef346857346a3226cd18f6f93346157e40d0ba68c7ffca9a30b4f3268c2b3c89a30a2f3c68c2cbcb1a31e3528c85a3463ffe48d1a0689c346135e50d185b79834639de5340a068c7ffcfea36b512fa8d3d44dea31e353ba053d463ffe7751bda895d468ea2) (ReplayFast.packedGroup 6 0x1e3f22ccc74fcf3331ec72cccc579cd3331cd724ccc7f3ce333166f28ccc737cc33317ef20ccc53acfd3342992f4cc2a84dd330a19274cc27346cc17699859295a66129266999fcc91a6614e27a998bd696a663cba6a998bfe92a66e61272998b3d94a662d126898b14ccbfc41801429986009f266104a5c99ac8c9b26618824c99a44c9d26614e254999f3b9926612c644998bfe9e2662c8a58998b3d9a266665a0bf0a44cc29c4e1331771284cc5f84c1337b19204cc2e7cfe331f512f8cccea4de3317fd278cc25ecee331d2b2b8cc59acce330871238cc2fd4cc217b198ac896c662ffa6b199cd092c662cf673198f3d94c662c566319849590c663b567d198afd9746629d66d1984b193466148a75198e89954662d22651984ea914666062791985ca8da42b23317691fcc5a466180249198bb49c4662aba51198a9083062c2330add208cc26a4fc3338492f0cc2accdc3309b3270cc86f4ec3317932b0cc794ccc331e43350c518665b1e0b9ebd0cc5e4cb4331e53350cc7b2c943316cb19de5c8662af252198b3c9886612f242198adb9f066149e5c198b479b0666ad24c1984b08c9a2e83335992a0cde064ffd164198bd6910665b421f9abc0cc5ff4b033157b340cc5cac90330a5b380cc752470d150198a6c980662afa1e76a00cc7da416b17fe9853897fa6af126fe9852693fa62c9a77e984469c3a2afd30add33f4cde548fd32c553df4c294cb7d31dd335f4c31cc97d31e7339f4c73cca7d315cb31f4cb86483d143e98bd69f7a62ffa5de98b3d9b7a62af64de98b159d7a62e5655e9860d997a62a3645e98f6d9e7a63e7659e9848c9a7a62daa49e984d69c7a6474251e98412987a612ba0b58a0f4c31c4fdd317232f74cacd4ddd30c232774c288cedd333192b74c2514cdd315852374c7614f5d30b712d74cf824d5d30ba32574c5784e5d31f991bde54ba6133a1decb174db3a485d317973e74c535cb9d315d72ce45b3a6c9d24ce98fa79d3a614de54e985b796722c9d3170d2274cd664f1d30a712c74d43a4d1d30a4d2474c5934e1d320450556543a6180260e98fa6903a62f4a7f698bfe97da62cf66f698f3d93da612f677698abd95da62c566769849591da63a567b698b9596da614566b698a6d92da62db673698fad94da63e766369854a90da62e2a7d698556975a62a426d698620935a62e827569a5e882552aad317410620595a62ffe45698fff9e5a62aaa59698bea9a5a671aa1758a4b4c55ace2d30b6b28b4c58acc2d31d2b20b4c2facfcd30b5b2f34c54ac4e3d6e698e9d939a62e7676698b15959a63a5666698515919a63fd67a698fad89c7ab4d30a713534c59ec94d3157b3934c58aca4d3172b3134c55ac84d30a5b3e34c7cecd7515c698bd69b1a62ffe4c698fff9d1a6935254698f76991a613da446985319e1a62cc658698f139a1a62a2e486985979c1a63fbe50698e76981a62b7e40698b4f9fea62c3e5fa98ea49bea6131a4fa985389dea6bb5257a998ea99ea63a5647a985b59eea618b65ba98b9d9aea62b5a4ba98ed69cea62d9a53a985f898ea62f1243a985929f6a6100a5ed0aed4c31e4db530af926d4c7be4eb5314f92ad4c21dccb5317bf22d4c563cf3530bbd2cd4c55f4d3535ca904fb526a62ffe71a98fff946a6d95261a984fc906a618ce7ea98b6797aa62f9e6ea98a9793aa6199e76a98ea495aa6131a66a999ea91aa629f27aa9863c96aa615f26aa98f7c92aa6161e72a9859b94aa6195e62a98abe90aa63cee7ca985de972a6180a6ea0b654c5ffc99531fff3a54d22a4a95317873254c219c89530acf3c54c2f3cb153092f3454da184fd6148a985389c2a62ffe50a98fff982a63a9240a9bd149fca6d8525f298bff9bca63ffe4f29b5949dca6163e5729864f99ca63a8e47298f2b9eca6135e5b2998de8bcf2d6530a712594c5ffce65363292994c57c4e0516329a29490ca614de7d2985f7974a6131a6d29910a934a615f275298f7c954a6136e6529b114858fa8a5317ff3c94d04a4b25357893494c7dbc92530c1f3894c5edca253098d3094c2be4442941298bff9f8a6c4525e29bc309b8a6ba124e298fb79d8a63b7e5629860f998a63df22214a314c79f472897a298bff968a63ffe6a2985c6928a63bbe72298e8f948a6b3921deeb114c29c4845317ff3e14c7ffcb85364293614c7bc4985317673a14c285ca85359c90eb3590a614e244298bff9e0a63ffe5829b0149a0a62be248298ea39c0a6104e5029ace48251ac0530a712014c5ffcff9349c92fe4d5f24df930a4d27e4c5934ef9337c105ef55f26180267c98bd691f262ffe7bc9abc496f2617ae6bc98fb792f26183e73c984c694f26530263c9954290f263a567dc98a95977263eb66dc9947a937266a7275c986209572610c265c984f291726152a79c98fd2877b2b393098d2e845a726432a1d76a4e4c5ffce3931fff28e4c2c7cc3930c9f20e4c795cfd9309af111557b2613c20a98b764c31c49d9317233b64c7ffcad930a513364c59448d930c093d64c2dc4b593174d3564c7c24cf114ac985d69cb26b19252c9b8a498b265c3242c98f899f3263d965cc98ae59b326437a4cc98bc99d32614a654c985f4993263e1644c98fc59e3267a060ab4ac64c2004d1930bad2464c5c8ce19317032864c220cc1931d032064c75b4fe930b8b2fa4c7e2cde930c4b27a4c5e4cee930a532ba4c554cce9309d323a4c2cccf6930ab32da4c53ccd6931f0b25a4c232ce6930a3329a4c572cc693095321a4c77a4fa930be92ea4ccf94da932e1926a4c2e8cea936a492aa4c308cca930a1322a4c2804f2930bc12ca4c2f14d2931e2924a4c7c642f21714985d6945261446614984659052619967e498b65979262f266e498429939263ca6764985c5959261116664984d9919263ada7a49855a969263a3a0be8b524c2004949362493924c7404a49309410b5a589261002424985d69f1263a825c498e8e887a2d8931e432624c5ea4e8931de92a24c2accc89309b32224c5e4cf0931e532c24c25ccd093)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc93c42c7724b10b1d6d3442c2e2c910b0c4b3842c5e4ca10b15533042c2acc810b16f33f82c27ccbe0b09533782c77a49e0b1d013b82c3084ae0b15153382c2e948e0b1f353d82c32d495915b0585d69ac1614664b0596f29cc16d3125305852998c162a3a2114a182d75e4fa0b0a152e82d5e04da0b0c712682c5644ea0b1d192a82d6de4ca0b74052282c583cf20b4f392c82c264cd20b0c252482c5a4ce20b0c932882c5cfcc20b09632082cd454fc0b2c552f02c77ecdc0b17fb2702c294cec0b092b2b02c5caccc0b1dd32302c542cf40b0bab2d02c746cd40b161b2502d3104e40b09192902c7814c40b0b592102c5d64f80b65692e02c2dc4d80b08e92602c2c243d2174059d7f950162e7e640584c991016191a780585d6960162ffe6805bb7c920169ff2700585e4940163ada600585c5900162f267ff9855997fe62c966ff98b6e877a29ff308013bfcc5c8caff317ff33fcc7ffc8ff354f93dfcc7ba4b7f30ab335fcc7acc97f3179339fcc294ca7f30b9331fcc5d4c87f30a733efcc7b2cbbf31dd336fcc542c9bf336e53afcc5614abf3151132fcc5e448bf30a513cfcc7964b3f309e134fcc5f5493f31d5538fcc5bf4a3f31d0130fcc288483f30ba33f7cc5f44bdf31563377cc293c9df31f7931b85dbe6180256f98f5499be6135246f985279ebe611865af98fbc9abe63a464af98e7d9cbe63df652f98b1598be62e5642f985159f3e62b765cf9846d9b3e62aba4cf9945f9d3e613ca2a38aa7cc2004c9f30bad227cc20ccf1f30a332c7cc5e4cd1f30a53247cc274ce1f30ab3287cc7eccc1f30c53207cc7e2cfef30be92fbcc7ba4def31d6d27bcc5fb4eef315a92bbcc7404cef309e123bcd7b24f6f317990bc856de610926b7999f292de66f2a73798b9f94de6132663798f7c90de63b1a7d7990748c052baf317ef36bcc55f49af31cf73abcd69e4aaf3767922bc595e6f2f21d00a2bcdbae4ab7179798b91965e62ffe69798ad4925e6579271798f08945e62b0a61798bc8905e63cb27e79862c979e616326e798f7e939e62fc60bc4bb3cc2594acf35879333cc5cfc8cf3099331ec5e9e6139a1d08ad3cd7ae4d4f309653c3c529e62d26727986498258aa4f30bad313cc20cc84f30a333e3cc5e4cb8f30a53363cc2acc98f309f33a3cc7e2ca8f31d6d323ccc10c88f349a105f45e1e6afc2587985d69a1e62e4648798fff9c1e615ba5079a8a8981e658aa407991de9fee6173e5fb985299bee62bca4fb98ae59dee62abe57b9970c99ee6184647b985119eee618865bb990de9aee617464bb985f49cee6f71253b98e8198ee63b9243b98eb69f6e617165db98bc99b6e62de64db984f99d6e6174a1514aadcd8764fa7165b99bb282fa28b7336e90e805e6e6106659b985199a6e62f2649b985299c6e6156651b98fc5986e660863d54a0dcd5fa4fd73351519f257ae6ebb26eb98b8993ae6132676b9861295ae62d2666b9864991ae62e7e7ab984b196ae615ba6ab98efd92ae62ff672b9849594ae62e5662b98e8d90ae63b767cb98b0d972e62afa6cb98e7b932e6123274b99a8a952e6477a64b999f2912e6184678b9abf4962e63f0668b98b07922e62aba70b9a00c942e63d5260b98527902e670927f39acec886f2be73152b379cc7d6c51e94f398bfe9dce62cf6573984bd99ce62c5647398e959ece614565b398fad9ace686724b3986009cce613ca5339862098ce6151a3538a19cc2a3451e97d39baec974e6fbb26d39b1ec934e62e7e7539856e954e62ffa65398b3d914e62af679398b15964e62e5669398ab5924e6183671398a8d944e62bf66139852d904e697b27e3985cf978e6e8726e398f3e938e612c6763985f1958e62afa66398b91918e639ee7a399a8a968e658aa6a3999f2928e614a672398e79948e62b966239970c908e617467c398482970e6178a6c398542930e693b20b24ba1cc7f14a873157d321cc79f488731cf73c1cc258cb0735bd9341ccd45490730be3381cc557ca07333e5301cc2034807321bd3fecd5fa4bfb31de937ecc583c9fb31ea916105df662e4657d9970c99f66174647d9852187f0af7b30b2d05f856f663a5a6bd985619cc2297b351512bc05cf663ba653d9851991022c7b31ef926ec50f6615060b22beecc31e4bbb3157936ecc5cfc9bb31e7d31b85d76617ea55d98f3e9bb62cbb321bd22ecc5574f3b31ea90ef4567663e2669d985218308a93b30a7138ecc2524a3b3164905f858766100a41d985129fb662c4a4670af6ccc10c3bd16ed98bfe93b662cf676d98b1595b66183666d98a8d91b662bf67ad984b196b6617c66ad9abc092b663a3272d9848c94b6685b262d98abc95f8285b354d93e6cc2914b9b30845366cc583c99b30a4f3a6cd8464afc154d98b46993662e7e44d99a8a9e36615ba58d999f29a366437a48d9abf49c366709250d9b1448583ac1b30aa1206cc5e84feb317ef2facc2a347e7d6f598b8393d662f424160bbacd34843b6d5759adac99d6696b247598ecb9ed663eae6358adacc2e1cd6b30cc731ac52d66b0b27359a2ac94d662dce6359939c90d6669ea7d598bfe975662cf66d598abd935662c5675598b95955662bf665598f9d979628ab369593cacc2f3cb2b30c2f2bc45a566a2b24959a0ac9c566171a4b98a8acc21bcc2b3096f2bc450566b4b27e59ab2c9d062bcb30a71372cda0c49cb309633b2cd76241649565984ef999663fde4659b4189e9662e1a5340ad2cdffa4d4b309df252cc2bdce4b31db7292cda0c4c4b314d9212cd4d04f8b30bf52e2cd1624d8b345210bcf5316687d274598bfe951662cf664598b15911663b5678598f6d8de82b0b31fa7342cc58bce83148598b749c166c0b25059bc0c820bac0b37799202cc2b7cff331d492fccc223450c96f99862093e6610ca0894bbcccd5a4af3330e933ccdea848f3327393dccdda64b733082535ccdce647f314b998b6f95e22e7330c0129ccc55a4c733176921ccdd264fb3317fd2eccc8e3cdb330c4126ccc79eceb335fd12accc24accb33) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b158eb99cc563fe25315840498c56bdb24315945182fa2fa2b0c712e8ac5c8cda2b17ff268ac7ffcc34975158b4695456e42a6515853e9145655c67915a30a96456c3b26915a88a9245693b271159c3d90d92a22b17ad308ac55ac822b0b6b3f0ac58acbc2b1d2b370ac73ec9c2b152b3b0ac748cac2b33a9330ac7974183146158bd69e856d74a5a158ef69a85693b24a159b0c85aeae42b0c71290ac2eb4c42b15b7210ad5794f82b1dd52e0ac20d4d82b0b9f260acf05ce82b3dc72a0ade024c82b1d6d220acc10cf02b0a532c0ac774cd02b0a33240acd78ce02b1651280ac2944c02b0b93200ac594cffcb1d112ff2c5e4cdfcb1e5327f2c2dc4efcb0ab32bf2c7c2ccfcb168b23f2c5c2cf7cb1ff12df2c3024d7cb0be925f2dee24e7cb1d1d29f2c2454c7cb0b1521f2c5594fbcb1d352ef2c26d43c196de5a992937963b920be8baf2c27843a0155e59a9299796c7b245e592d085eb2f3cb08012cf2c2eb4d3cb084924f2c3124e3cb0a4928f2c2714c3cb33e520f2c20ccfdcb0c332f72c28ccddcb1ef92772c5e4cedcb08532b72c294ccdcb0ab32372c27ccf5cb1f532d72c314cd5cb1f8b2572dd194e5cb1d6d2972c2fb4c5cb6a652172c5fbcf9cb67652e72c56dcd9cb69252672c7374e9cb47892a72c77a4c9cb0be92272ce724f1cb0bf52c72c293cd1cb35032472c3084e1cb0bc92872cab0cc1cb1d1d2072c583cfecb1cf72fb2c5a3cdecb091527b2c5e14eecb1dd52bb2d8f64b7496765beb291d96106a7b6585cf96d968e326b65919392d96d74a7365976394d9670f66365ba4090d967e0e2506beb2c5eb4bacb356936b2cc3a49acb33a93ab2c3064aacb1ea932b2d19948acb0b0d3cb2c557cb2cb2d2534b2c200492cb0c0138b2c55a4a2cb0b6930b2c5da482cb160f3f32c293cbccb0c413732c29049ccb1d013b32c7844accb1f653332c30c4144146658bd69e996d74a5a6597638c9dad4cb17ad2532c58d4e4cb51a52932c77b4c4cb157d2132c73dcf8cb5b792e32c56dcd8cb35692632cc3a4f54174658ace95196e74a646585fa91196d74a78658adb96196a0ca68658bf7921962c6a7065b15295e02a0cb30433032d7b6480cb79a53fd2c2fa4bf4b17a937d2c76a49f4b1cf73bd2cab0caf4b0a4f33d2c583c8f4b168f3dd2c5e14b74b641929c45ae962f5a4ba5901389682e74b17ad29d2c29f4c74b1ded21d2d4694fb4b17ef2ed2d80c4db4b083526d2c2e7ceb4b58512ad2c7d74cb4b15b722d2c5a34404d79a5982196696bdb269a585f4926963f5271a58ee48ea02a34b16353c52586963b9241a584f09fa962f225ea58a889ba9616e24ea58f029da963d3256a5844c99a962f7a46a585b19ea963f320bc4ad52c3004d54b452530e852a962f5a72a5b01894a9696124a78b152c5eb4854b08493e52ccf94b94b37953652c5cfc994b1d8d3a52c7be4a94b28d512d059296f24a44a5ac5285fbaf14b1d8d146a562962f5a68a58abe9229614fa70a58f3e9429639ee60a58ef69029619767f25855d97c962d766f258b1593c96125677258e9595c962cf667258e8d91c9614367b2585fd96c9694f26b2584b192c9617c67325b69285ff2a64b08013192cf554864b1de93e92c312cba4b15a922dc5b4963aba4d25849e9d4962e7e552590ca99496437a5fd8a292c548415297925850a96496ac4a5780b492c2004924b08333892c28cca24b52793092c5e4c824b0a533f12c2accbc4b1f8b3712cc10c9c4b39c93b12c30843bd15625b41299896175a46258bd69e8962e265a2584c99a8962d264a2586499c8962e7e522584b19889615ba422585fd9f096477a5c258e959b09614464c258b5d9d096e90a54258ef69909617d2442585f69e09615665825978c875b2d04b08012412c2eb4e04b52452812c5cfcc04b6ec52012c2f24ff8b1dc92fe2c75b4df8b0b8b27e2c5e2cef8b1f8b2be2c312ccf8b3c1723e2c5e4cf78b08532de2c294cd78b155325e2c274ce78b0ab329e2c53ccc78b167321e2c2d2cfb8b0a332ee2c254cdb8b33e526e2c7404eb8b79792ae2c583ccb8b603122e2c7574f38b29dd2ce2c77a4d38b0abb24e2c5aece38b1ea928e2c24acc38b1d2b20e2c746cfd8b0a1b2f62c2fec58416ec5a3a293b1617d276c58f7495b163aba66c5982191b163d527ac585c596b162f166ac58fc592b16189672c59e0b94b162f2662c5842990b1614a67cc58aa99731613a66cc58a79933162ce674c585a595316146664c584a99131667ca78c5bfa2963162c1e68c58bfe92316d61270c58b3d943162c5660c5860d903162a362c20bfa2c2004be8b0c7137a2de5e49e8b3f053ba2c7404ae8b1e0533a2c2784b311474584009ed16175a5b458bd69ad162e464b4585599cd162d6653458f5998d162f26434584299f51614a65d4585c99b51610664d458ed99d51614e6554585c5995163a9645458f659e51610e659458ee99a51639e6494599f29c5163ada5145945a9851617da41458ef69f9162d765e458e959b91617f64e4585de9d9163cfa564584b19991617c6464585d19e916120a5a45864c9a9163d324a458f0c9c91613c26578a922c2eb4c48b17ad2122c770cf88b0add2e22cb154d88b23bd2622c294ce88b15cb2a22cb864c88b0a232222dd214f08b0be92c22c2accd08b17932422c2e2ce08b1d6d2822c2fb4c08b1ded2022cc0346a497f85840097e1618e26f8585d693e162e4677858ace95e16860a67858eae91e163dba7b8584ee96e162e7e6b858bf792e16b60a738599f294e16af026385962a90e16477a7d85a0dc9761614a66d858e99936161766758586399561639e665858ae5916163c327985970c9661618466985851192616e90a718585f494616156661858ad990616437a7e858bc997a162aa66e85860993a161426768585c995a16171666858bf991a16178a7a858eb696a163c0a6a85850e92a16123a728585b894a1615326285af6490a162a2a7c85858a972163b226c858e809321610420c88ba42c2004a90b0bad3242c7ffc890b) (ReplayFast.packedGroup 6 0x1ded2706c55a45841760d86009583614e2660d8bd69183618327a0d850c968362ad26a0d84b4928363bda720d8620948361976620d855d908362d767c0dbbfa970362d826c0d8b15930361256740d8e959503618d6640d85d5910363a36780d850d9603617f6680d848c920363cfa700db0189403612c6600d841a90036148a7ff58bac97fd6776a6ff58f4493fd6151215b0bbfac3004afeb0cbb33fac26ec8feb162b3dfac22acb7eb0beb35fac7cacd7294bf58ee19cfd6132653f5bf7a98fd6ebea43f58bf79f7d62f425df58adb9b7d62df24df58a9e9e352ebeb16352afac24f4cbeb1ef922fac7634f3eb17ad2cfacd494d3eb0a7d24fac79f4e3eb63710ef6547d6100261f58ad0907d63d421d00bf7ad5354bdeb1d5d377ac7b749deb093d3b7aca774adeb153d337ac5fbc8deb0cbb3d7ac2aecb5eb16bb357ac26ec95eb15b7397ac58aca5eb092b317ac74ac85eb08ab3e7ac7364b9eb0c6b367ac7e6c99eb1cfb3a7ac77aca9eb1d1b327ac301c89eb0b6b3c7ac286cb1eb0bfb347ac7cac91eb6b75387ac3124a1eb0a49307ac7b1481eb33e53fbac20ccbeeb0a3337bac5e4c9eeb0a533bbac2accaeeb1f8b33bac2fa48eeb57813dbac2eb4b6eb79a515de5add6eaea4b75863c9cdd63ef25375852798dd6b7aa4375bc1a9f5d6173e5d75841a9b5d6c3aa4d75a99a8583aeaeb5c352abac2eb4caeb6eb522bac7eb4f2eb79b52cbade0d4d2eb0b9f24badc1d4e2eb160f28bac76a4c2eb1de920bac2accfceb16b32f3ac7accdceb1793273ac214ceceb0a532b3ac2e4ccceb1753233ac20ccf4eb08732d3ac252cd4eb1dd3253ac73cce4eb0801293ac55f4c4eb1e7d213ac73dcf8eb09632e3adf454d8eb1743263ac2114e8eb1d012a3ac2c4cc8eb1e11223ac2394f0eb0a212c3ac74b4d0eb3e09243ac7f442abd70758400941d6180260758bc2901d6e5aa7fb5850897ed619226fb58abe93ed63cfa77b5961095ed6188267b58e7b91ed612c67bb58f5496ed614826bb58ba192ed63bd273b5858994ed6156663b58f5990ed63a5a7db58bc9976d614a66db58aaf936d6172675b58ba9956d67c1265b58bb2916d65f521d00bcdac79e4b36b168f34dad2764936b6f3538dac2e7ca36b0bd530dac7594836b53553f5ac583cbd6b17853c9a5bad69a6a4eb58b079dad6d66a56b58f3c99ad62d1e46b5a4ec9ead62afa5ab58e7b9aad6e56a4ab5b79a82e7ae56b0801295ac3004c56b0bad215acf05cf96b47192e5ad4e54d96b1d6d265acd78ce96b0bc92a5ac294cc96b0b53225ac7accf16b15e92c5ac56a4d16b1d01245ac2904e16b1da5285ac2784c16b0c41205ac2d04fe6b15312f9ac2d4417616f35853893cd63cfa773584b195cd62e866735842291cd616267b35859296cd63e5a7d20b59ade0d4966b0b9f399ac20d4a66b0bad319ac55f4866b1cf73e9adbb14ba6b6de5369ac2f24f0494d358bc29d4d6f26a5535bc1a994d6cc6a4535841a82e7af26b0a712c9ac79e4d26b168f249ad2764e26b5389289ac2c94c26b0919209ac2c14fc6b1d052f1ac258cdc6b0bf1271ac5d0cec6b17592b1ac2e2416256635bc92918d617ea7a358abe968d63cfa6a358e7b928d6dd8a723584b1948d62b9262358ba1908d62d1e7c358ac18548ab86b0a4f361ac29e4986b5bd53a1ad00d4a86b160f321ade0d4886b61d505cf5e0d617aa58359e0b9a0d67446483585299c0d63ba650358519980d6516a5780a01ac2eb4ffab09a92feac77a4dfab0ab327eac5e4cefab0b8b2beac75b4cfab157d23eac73dcf7ab0bc923a256f56175a6bd58fd692f562f5273d58ef494f56156663d58b5990f563d667dd58bc99775610a66dd5852993756172675d58419957562ee665d5843991756129679d58ee99675639e669d59af192756173e71d5af6a947562c1e61d5b96a9075619227ed58e748b082bdab1685376ad5e049dab08013b6ac2eb4adab7d15336ad51548dab1d013d6ac7674b5ab1e11356ac7ae495ab17d11f045cb562afa52d58f3e98b56123242d5a4448258af9ab08012e6ac7454d9ab0b15266ac5f04e9ab1e410e8055356b0aa64d5863c91356daaa78d5a5aa963562d1a4514b46ac2c4491ab0a51386ac274ca1ab15d3306ac5e4c81ab08533faac2e4cbeab1f3337aac21cc9eab0a693baace424aeab080133aac2eb48eab74a13daad0954b6ab0b6535aac30744d1d4b558bd69cd5616da4594a9aac2c44c6ab0afd21aade65414a17d5585279755664d2168eb6aac56dc9aab0a793aaac79e4aaab0a4f32aac5a3c8aab0a7d3caac79f4b2ab168d34aac5eb492ab388738aac73eca2ab16fb30aac58ac82ab1d2b3f2ac55acbcab0cbb372ac57ec9cab0c5b3b2ad2764acab1ded332ac258c8cab08453d2ad876416495a5585fa9a956b0a24718a52ac2454e4ab09a5292ac560cc4ab1ed1063a5095610027c558e8a97156162a6c5585b28c62a98ab0bc93a2ac73742bd154558400991561726445585399e15663321d00ac2ade794d0ab7f95242ac5fbce0ab1635202a5415616da4aa4b02ad3ce487a14055a79c92a92ff2b6d952fcac5364af016f95860093e561976779584dd95e562c566795845591e5617d67b958f9596e5667526b95850c92e56f0620c18b9cac320c12c5539585c998e5618a643958bc99f65614a65d9584e9897fadb2b1f3126cac7be4eb2b75152acac5674cb2b4a9522cac5a34a329799584e9966562f2669958ff99265614167195a43887d52a32b17ad30cad1454832b6ba53f4ad2764bd2b156b374ac2dac9d2b162b3b4ac74acad2b0beb334ac73ec8d2b152b3d4ac2c8cb52b33a9354ac7a7414314a9584009ca5618e252958fff98a562b6e42958fae9f256c0625c958eea9b256106a4c9585cf9d256782e54959ee399256f01244958eb29e256b0a2589585299a256122a489585699c2563ba650958519982566bc64095945a9fc562ca25f1585c99bc562ca64f158f209dc562f2657158f2999c563bc2471585999ec5615665b1585b99ac562de6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa532c0ec554cd03b14f3240ec232ce03b15cb280ec312cc03b616d200ec288cffdb0c232ff6c77b4dfdb553127f6c5ca42d1d77ed8eea95fb62c6a67ed841a91fb62fde7bed85cf96fb62b426beda8fa92fb6172673ed919394fb62f2663ed8b7990fb613e67ded8465977b64e9e4610b6f6d3bb49bdb2de93af6c5fbcabdb163532f6c2be48bdb50ad3cf6da7b4b3db2827253c5a7b6a15a49eda53c9c7b62bf651ed85fd987b62c5641ed8e959fbb617d65eed85ad9bbb62d76766ca776debb4eddb16352b76c20d4cddb17ef2376c885c173d7aedb97696bb615f250acb576c73cc95db15cb13da5cbb62e2652ed8a9298bb694f242ed8afd9f3b617f65ced8b159b3b63a564ced85f59d3b616b654ed8a95993b62d7644edbb369e3b62fde58ed9b8c9a3b6171648ed8bc59c3b63f1650ed8425983b62f2640ed84299fdb614a65f6d8f299bdb613a64f6d8a799ddb62ce6576d8fb999db61466476d8ae59edb63ae65b6d99f2975b2d6db1f2925b6c5ca4e6db0c4129b6c5a3cc6db1d6921b6c3014fadb2baf0527575b62f5a6d6d8abe935b614fa756d8e7b955b63bda656d9fcc915b63d52796d9fd7965b616d2696d84a2925b6180a716d8527945b666322f64b0b6c300482db3faf3f36c5da4bcdb0c053736c31049cdb0b290b475d9b61802566d8bd6999b678c2466d93a09e9b614fa5a6d8ef69a9b62ed24a6d84ae9be62e4db0ae50620549b6e8da626d90cc909b615ba7c6d8625971b62aa66c6d84a9931b6464a586cba36de1b4a8db17a13236c5fbc88db0a8d180a5e1b6d0da586d90ca95e02d0db0a7d3dd6521b6dbca706d962a941b66f2a606d8559901b614a67fad99f297eb62f266fad8ee993eb618e677ad8e7995eb62a9667ad8ae591eb617165cacbdd6c2004b75b17ad35d6c77b4975b159d39d6c55f4a75b7f8531d6c73dc875b0a0d3ed6c3034bb5b0bbd36d6db7949b5b51513ad6cb154ab5b379532d6c2acc8b5b16b33cd6c294cb35b33e534d6c5e4c935b085338d6c774ca35b0c7330d6c79cc835b1cf33f56c552cbd5b174b3756c572c9d5b0b933b56c2e2cad5b1d533356c5f4c8d5b79793d56d72b4b55b1d013556c2f24955b09e13956c7694a55b1e993156c2d04855b0c053e56c78142ea15cad85d69b2b62e464cadbe8a9d2b63ada54adaf96992b63b5244ad84a29e2b6120a58adaa2a9a2b639fa0ba2a456c2b44e15b08d11bec542b6bf2a60ada7c6902b62c1e7f2d853e994b2be5b08013796db7949e5b2c553b96cde54ae5b0ab33396c294c8e5b33e53d96c5e4cb65b1dd33596c31cc965b1cf33996c552ca65b15cb3196df454865b0b933e96cb864ba5b1d013696c2f149a5b1e113a96c56148511552d860282f12ca5b17ad2296c55f4f25b1e7d2c96c73dcd25b5c2d2496cc3a4e25b6a2d2896c5fbcc25b72192096d38b4fc5b21952f16c56dcdc5b35692c18538b687a2762d8ace958b6c3b2662d9ab4918b690b27a2d92c7968b6c1b215b6b516c5eb4945b2d253916c5674a45b61d93116d2164845b15b73e16c5e84ab715c2d85389b0b62f5a4c2d8eea9d0b62c6a542d841a990b63f2a442d862a9e0b614aa582d8bf79a0b6173e482d85889c0b6819a502d8550980b62f42402d8ad09ff363d425fcda8fa9bf362b6e4fcd85c99df363f2657cd862999f3612a647cd8bc99ef3610a65bcd85299af362aa64bcd84e99cf3629e653cd846598f362ce643cd85199f7362b965dcd86259b73667ca4dcd970c9d73618a255cd8af099736750245cd85849e7362b0a59cdbd669a7363bda49cdb0ec9c736ad9a51cd860c9873617d641cd8bf59fb362c565ecd84959bb362ad64ecd8a759db3693b25f8cab66c7aa4cd9b3faf2366c2c6418b17acd85d696b3619766acd8b5d92b36137672cd8b1594b363a5662cd845590b3617d67ccd85b5973363e566ccd860c9333693b274cd8f5495336404e64cd8f2c9133618b278cd85fa9633615fa68cd858c923363ada70cd85e294336cfc260cd8b3c9f552819b17ad3fa6cf05cbe9b2d8f37a6d45449e9b37193ba6c557cae9b15b733a6d69548e9b534d3da6c77b4b69b16bb35a6c809c969b1d2b39a6c2dac93b1534d860098d3614e2434db0ec9f536e89a5d4d99d49b536d49a4d4d8b159d5362ad6554d8add995362bf6454da4ec9e53612c6594d93459a536486e494d85619c53614d6514d8b35985363cd6414d84959f9363a565e4d8b959b93629d64e4d862d9d9361036564dbd2a99936d232464d8b229e93618825a4d9b3082fc2d49b0c012526c2face49b1fdb2926c75ecc49b0c192126c2864f89b17692e26c3104d89b16d12626c2ca45255744d8538951361456644d8a95911362c56784d8e959613611d6684d8fcd9213616d6704d85fd9413693b2604d84b190136f4aa7f8d8b2297e3617e26f8d8668874229f1b5f0d3bc6c56dcaf1b157929c659e362f425150a3c6c58d4f71b08352dc6c5fbcd71b0b9f25c6c5e84e71b0add314654e362f5a638db6c690e362fde7d8d8b1a97636a0aa6054b6c6c5e849b1b0add3ac6dea34ab1b498d32c6c55f48b1b1cf73cc6d4544b31b0b9f34c6c20d42ff9498d8bd69c6362cf6518d8b15986361976418d8ef69fa362b3a5e8daadc9ba363baa4e8d841a9da36173e568d9e0b99a367446468d9a0b9e0d2f51b17ad2d46c2db4d51b0bed2546d8a34e51b0b9f2946c20d4c061628d840090a36175a7c8d8fff9723617aa6c8d9e0b932367b8e748d9d11952366b7e648d8eb69123614a6788d8eb296236b0a2688d851992236122a708d86069423667ca608d8ea0902366bc67f0d95c782e92be1b430d3786ccea49e1b17ad3b86c78acae1b152b3386c7cac8e1b092b3d86c74acb61b08ab3586c746c961b0a1b3986c2feca61b09bb3186c29f4dc19430d8bd69f436b21a5d0d85159b4363e564d0d8b159d4361156550d85f5994361376450d860c9e4362ad225a0ac86c5eb4d21b0a7d2486dd834e21b0beb2886c58acc21b0c1b2086c546cfc1b0cbb2f06c57ecdc1b) (ReplayFast.packedGroup 6 0x63fd846590ff614667dfd8ae5977f618966dfd8527937f62d1e75fd99f2957f65c3265fda0fe917f63e0679fd8581967f63ada69fd85d1927f62f5271fd84c2947f613d261fd85ec82f1283fb0bad3f7ec7f0cbdfb77d9377ec790c9dfb16053b7ec75b4adfb34a3337ec7f2413d146fdafbe9ebf62b6e5afd8bd09abf62fde4afd9ac09cbf6197652fd8b5d98bf6137642fd8b159f3f63a565cfd84559b3f6151a4cfd86359d3f616b654fd85b5993f63e5644fda4ec9e3f63f6258fdb07e821c2d1fb1d31247ec24c4e1fb0c41287ec7d4417e160fd8600903f644927f7d8b688ac62befb0bad37bec5c8c9efb3d013bbec74f4aefb0cbb33bec5aec8efb09bb3dbec5fbcb6fb162b35bec74ac96fb08ab39bed47d4a6fb0c6b31bec2dac86fb1f2b3ebec2e4cbafb0c5336bec254c9afb49d93abec5e4caafb0a5332bec554c8afb08cb3cbec572cb2fb0c4b34becb86492fb767d38bec288ca2fb0c2330bed9ef482fb155f3f3ec310cbcfb1643373ec2e8c9cfb15030eb65d9f617ea567d84068bf5accfb1dd5233ec58d4f4fb08352d3ec5fbcd4fb0b9f253ec5e84e4fb15a1293ed47d4c4fb15b7213ec2e4cf8fb0c532e3ecf404d8fb0af9263ec5e4ce8fb0a532a3ec32ecc8fb16bb223ec26ecf0fb16f32c3ec27ccd0fb08cb243ec572ce0fb162b283ec74acc0fb08ab203ecb864ff7b0c6b2fdec2dacdf7b1f2b27dec9d3cef7b49d92bdec557ccf7b150d134551ef6de7a7bbd855096ef6b17a6bbdbade92ef62c6a73bd8bf794ef62f4263bd8adb90ef615f27dbda856976f62e266dbd8e92936f6efda4a78baded8af4ab7b17a132ded47d48b7b15b73cdec314cb37b0af934dec294c937b50ad38dec28cca37b171330dec7494837b4a793f5eccf94bd7b15fb375ec2fec9d7b23273b5ecf5ecad7b162b335ec74ac8d7b0bf53d5ec2facb57b152b355ec5aec957b0c19395ec55f4a57b4c1d0e7b58af62fde42bdb25e9f2f6a15a5cbd8e929b2f694f24cbd85fd9d2f63a5654bd85468c752c97b1525225ec963cf17b0a8d1f72562f65bd268bd8bf7922f62c6a70bdbf9e942f6cbda15b6b05ec2ae4817b1dd905e25fcf643325f3d977488c92de7b783d279ec2124ee7b33e52b9ec20ccce7b0a33239ec5e4cf67b0a532d9ec2accd67b0c53259ec7e2ce67b723d299ed94f4c67b3719219ec8664fa7b15b72e9ec2be4da7b50ad269ed29e4ea7b23272a9ec2fd492b9653db31e914f6a15a793d8612964f694f2693d8efd924f617f6713d8bfd944f61256613d8e95904f62e567e3d8e8d978f62d766e3d8b0d938f6ac7a763da6ae856daac7b37952bc0598f615f2463d8a7c9e8f62b6e5a3d8b479a8f65bca4a3d9561877a2e47b1dd5291ec58d4c47b0835211eddbb4f87b17ef2e1ec2e7cd87b5a55261ede024e87b15b72a1ec2be4c87b50ad221ec8c9c94f1783da0ee960f62a4a683da3ee920f63baa703d8b1a940f6106a603dbb76900f62fde7fdd85cf97f76782e6fdd857c93f7629f277dd8adb95f762d1e67ddb2a891e328fbb258f3deed8f74b7bb5ddd35eec2be497bb15b739eec5ff4a7bb0a7d24c658f76bbba43dd856e9f77615f215b6aeeec5fbcdbbb75dd26eec2be4a2b975dd85fa957766a4a65dd8bfe917762cf679dd84bd967762c5669dd8e9592776145671dd8600947762f5a61dda6e497ce283bb50ad3f6ec5c4cbdbb0c25376ec78949dbb1d253b6ed29e4adbb15fb336ec77ec8dbb0bfb3d6ec5fecb5bb1ffb356ec58ac95bb092b396ec74aca5bb172b316ec22ac85bb08eb3e6ec2d6cb9bb1d1b366ec54ac99bb16bb3a6ec586ca9bb1f6b326edfd7489bb76ed3c6edc374b1bb17ef346ed257491bb0bf510ea5c37615ba50dd8adb98376aaba40ddb6f68583afebb0bad2faed0574debb435d27aec7754eebb16352baec20d4cebb17ef23aec2e7cf6bb3c172daecf71cd6bb207d25aed6144e6bb0b1529aec288cc6bb091d0eb650d762f5a7d5da6ae975762b6e6d5dbfc2896829abb555d3aaed5a742c1d555d8bd6995762afa455d853e9e5761232595d8ef69a5762ad20b58a4aec5fbce2bb45ed28aec56dcc2bb7f8525525057617ea7e5db02e979769cba6e5d90ea85fba9cbb0c013b2ec29c4acbb17ad332ec8c9c8cbb15b73d2edde74b4bb160f352ede0d494bb0b9f392ec55f4a4bb0a7d312ec73dc84bb09193e2ec77b4b8bb2c55362ec5d6498bb0b593a2ec23a4a8bb0a53322ec284488bb0a913c2ec3104b0bb1dd3342ec5e4490bb0bf1382ec5b44a0bb16e13d3c581762c6a405d841a9fe762fde5f9d85cf9be76464e4f9dbc1a856daef3b7d9d2bced42b4cf3b1d2523ced29e4f73b0bfb2dcec74acd73b16bb25ced49b4e73b163529cec20d4c73b17ef21cede0d4173d7d9d8638976762ef26d9d8a7c93676149e759d8b47956762d0a659d84d4916763bd2799d8559966763d66699d8bc99267614a6719d8419946763d96619d8e79906765c327e9d85e297a76180a6e9d850293a766f523908bb4ed0c741789569da85699a762e26469d8f129ea763a4a5a9da53c9aa762bf64a9d85fd9ca762c56529d8e9598a7617d6429d844d9f2762a565c9d8b8d9b2762d764c9dac4e9d2762c6a549d841a992762fde449d85cf9e276b4aa2326ac4ed17b4d13b17ef244ede474e13b33e5284ec20ccc13b0a33204ec78ccfe3b23272f8eccea4de3b1793278ec294cee3b15532b8ec2fd4ce3b08cb238ec7e2cf63b1dcb2d8edc684d63b6989258ec240ce63b5531298ec5a3cc63b3269290e50c7629e67d1d8e79974762f266d1d8529934761716751d8f65954761596651d851191476aa620c22bc8ec8c9cb23b33a9348ecf5ec923b0bf5388ec3064a23b157d308ec73dc823b421d3f0ec53ccbc3b1cf3370ec5e4c9c3b0a533b0ec2e2cac3b1ecb330ec2b2c8c3b0a233d0ec308cb43b0903350ed54c4943b168f390ecffa4a43b1ed1310ec27641671421d86009f0762f5a5c1db0b69b076d6da1deca60ec5eb4e83b0b932a0ec314cc83b0953220ec5e4cf03b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ee385d99bb8e18e64ee38e799db8e2b9656e38f0c99b8e5c3246e3844c9eb8e178a5ae38af08a562d5c750ad2571db28ce5c715b72971c7364c5c76da32171c2854f9c7080d2e71d758c2abd6ce386689338e139a74e384089538e2e0a1d08b271c31143f1144e385389e38e176258e38b3a9a38e126248e384e682fc2e1c708012871c3004c1c70bad2071d21b4fec76de52fb1c7eb4dec70bc927b1c2acceec716b32bb1de5e4cec7179323b1c214cf6c70b932db1c754cd6c71d0125b1c2904e6c709e129b1c7694c6c70c4121b1c2d04fac71d312f9a5758e2f5a6d638b919358e2afa75638e7b9558ea2a26563962a9158e6f2a796385cf9658e14a6696399f29258e39e671638ae59458e5c326163853e9058e3cfa7e6398069798e12c66e63842e9398e17c676638e969598e1746666384829198e178a7a6385429698e16266a6386039298e125672638eb59498e93b26263a8a89098e58aa7c639bca9718e173e6c6385299318e67ca746385d99518e18e664638e799118e2b967863970c9618e14e268638bd69218e2e46706385de9418e14fa60638f3e9018e601a7fa384b197e8e10ba6fa385f193e8e3a5a77a385d195e8e120a67a385e291e8e150a7ba3905c96e8e7d126ba38b4792e8e2c5673a38f6894e8e18d663a38fcd90e8e17627da385929768e12627d20b6d1c30049b470a713ad1c5fbcab47358132d1c32ec8b4716bb3cd1c26ecb347162b34d1c74ac934708ab38d1c31aca3470b6b30d1c7cac834749d93f51dea8cbd4776a33751c2b449d4708d11e325da8e2d1e56a385de99a8e2afa46a3ae54873daf5472db9060056a8e18f26aa38abc92a8ed94615b6b951c2be4d94552a384658a2f2c5471de52151c2cb4f94715f52e51c56d43be96ca3b2419328edd0674a38eae9528e7a0264a38e9e9128e2bba78a3861e9628e197668a3855d9228e2d7670a38f5d9428e137660a38bf79028e2c567f23849597c8e3a566f238b9593c8e11567723865595c8e18d667238f7591c8e17d67b23844d96c8e3f366b238fed92c8e3af673238fd594c8e3bd663238e8d90c8e3d367d238bcd9748e13b66d2385b59348e1436752385fd9548e3e3665238bed9148e3e567923a4ec9648e94f26923bb3e9248e67527123b3e19448e3baa6123841a9048e173e7e23a1119788e3f626e238ad89388eb4aa7623846c9588e2c1e66238b689188e18027a2385389688e18826a2384b49288e19a2722385f89488e188a62238f8887d6284470c013e11dbf0cb84708713611d6954984714d93a11c5714a8471cf73211d008c88470c413c11c54c4b0471d313411c293c9047155f3811c250ca04715653011d7224184540238a949ff0e3fc25fc3853285702df870c0127e1cf85cef870a712be1c58c458f167c3860091f0e14e27bc3afca96f0eb5866bc3b04192f0e13b273c38f6894f0e10e263c38ad890f0eb4aa7dc385cf9770ebd866dc3b8e19370e3a4275c38b189570e114265c3b96a9170e17e279c38e829670e164a69c38f229270e3a2615d4b8e1c3004a3870a7130e1c3104838717313f61c2ca4f9855ec386009bb0e14e24ec38e989db0e126256c3862099b0e17e246c385949eb0e3a0a1538ad61c5a3cd5871ed92561dde0ce5870a4f2961d9ef4c5874cc32161d18642abd7cc38f449730e2fd26cc3b96a82ba2998708013a61c3004a9870c713261c29c489871fff3c61c5cd4b18767bd3461c557c918709433861dc684a1875e433061c56c481870b513fa1c3344be8716d137a1c2fc49e870c413ba1c2c24ae87089133a1c77048e8772d53da1c583cb687168535a1dc50c96870ac539a1cb864a687089331a1c7b2c868715cb3ea1c772cba87179336a1c294c9a8715533aa1c24ccaa87098b32a1c314c8a871e333ca1c7534b2871d0134a1c2dc492871ee105045c50e18e2514386119850eed3a414384659f90e140a28d0af21c2004dc870c012721c2f44ec8754432b21cb864cc870c232321c232cf48717932d21c2e4cd4871d0b2521c322ce48715352921c75d4c4871f652121c7404f8870a412e21c3104d8871f212621c5fa4e887157d0b545510e175a64438f659110e139678438ae59610e2f26684384299210e14a6704384659410e1516604385859010e3f167f83841197e0e2a6a6f838f8193e0e5a121d74bbc1d2e0caf070c0133c1c29c48f071fb13dc1c21c4b707153135c1c78c4e1f94b8386009ce0e14e25383b3de98e0e166a4383acc19f60e2b625d838a989b60e3c624d8386209d60e17e2558385329960e139a4583853a9e60e3cfa1782acc1c3004d3070a7124c1c2ac4e3070cd128c1c5b44c3070bf120c1c3104fd071f852f41c75a417716e838bd693a0e8f7a7683a85695a0e11b266838a6c91a0e94f27a838b0796a0e39ee6a838afd92a0e17f672839ebd94a0edf2a62838b1590a0e3a567c838e949720e17d66c838a959320e3bda748399d49520e2ad20c18b241c59e4890709793c41c293cb107168f3441d820c910750ad3841d100ca1073827253c5820e7a024083865d9fc0e2d765f0384dd9bc0e2c564f038e959dc0e11565703865599c0e18d6470385b59ec0e3e565b03a4ec9ac0e67527202a581c2a84e60768032981c31e4c60715792181c59e4fa0709792e81c56dcda070a4f2681c5a3cea0744032a81cf404ca070cbb2281c5aecf20709bb2c81c58acd2071d2b2481c22ace2070cab2881c31acc2070b6b2081c7cacfc0749d939015780e18026e0385389380e2b62760385689580e11a2660386209180e17e27a038eb49680e3f0a6a038bf49280e14720bb8b901c3004a4070a713101c7b44840715b13e01c54c4b8071e313601c310498070bf13a01c2ca4a8070a653201c5f842b814403a8569e00e7fd25803930c929e2d00770032401d7e548f7970038eae9400eccfa6003a37e9000efbba7ffd85d697ff62e466ffd8e6c93ff6464a77fd85c995ff618a667fd84a991ff62f267bfd852996ff62aa66bfd8bbc92ff629f273fd855994ff629e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f3856d923ce3a7670f39454943ce6d8260f38abe8304281e71edb0b6a5fdce7a025f739bfa874eadee7741927b9ce1a4eee73d012bb9cdfd43f356773adb98f0228ee71d2b3db9c2fec7d815b738f248e282d6e70a7125b9c535ce6e71cf11e0454dce3a0a0b24b1b9c2adc86e70bd53eb9db9ccbae715c536b9c5b149ae778893ab9c2eb4aae7172332b9c55948ae71d153cb9d7224b2e709f334b9c308c92e70a2338b9c5e4ca2e7164330b9c310c82e70b8b3f39c7b2cdcf95e738a8182e8adce758512850539ce14e276739e80959ce3a7a6673865d919ce15767a738b5d969ce13766a738b15929ce125672738e95949ce115662738635909ce17d67c738fcd971ce3d366c738a9d931ce16d6747385fd951ce3e566473b9e8911cef6a67873863c961ce2cf2687384bc921ce2f1e70738f87941ce3a1a607399d4901cebc067fb38f1897ece41626fb385f893ece195a77b38e8295ece3a260b24b3d9d7e248f6743b33dd9c57ecb7671ffb35d9c58ac976708ab39d9c74eca7671f6b31d9dcf445bb143b3ad499f6cedda65db3aad995e22db670a7126d9c7a24eb6708911624556ce180265b38538916ce2f5a79b38ac8966ce2afa69b3853e926ce3cfa71b384b1946ce3a9261b39542906ce3a567eb38b3597ace15366eb3861d93ace2ef676b38a7d95acef26666b3b4e991ace8ba67ab3866496ace15926ab38b6492ace3d9272b38f4094ace2dda62b38f8b90ace15f27cb39a20972ce5b1e6cb385ab932ce145a74b38ad6952ce3a7664b3859d912ce117678b38b15962ce125668b38455922ce3b5670b38ab5942ce39d660b38a8d902ce29d67f338b2d97cce3e9a6f33a19993cce7d12773385ac95cce164a673384c891cced6667b3385f896cce12621f88b599c334496671d053999c2ec4a66717833199c73d410e9433385389f4ce2f8a5d338b229b4ce17e24d3386689d4ce2a7255338e84994ce2f0645338f2a9138af2670c012c99c5eb4d2671e2d2499cfe14e2671d3b2899c2cecc26708bb2099c58acfc67092b2f19c22acdc671dab2719c55acec67151b2b19c7b6ccc6708072319c53acf4671d9b2d19c596cd46754332519cd604e4673d012919c77b4c46738ed2119c3174f8671fc52e19c5914d86715d52619ccb44e867162115f0550ce180264338bd6910ce159278338b64960ce2dda68338f8b920ce3e9a7033857c940ce14e26033bee9900ce2f8a7fd39f4497f4e16b26fd3ade993f4e17e277d3864295f4e3da267d385d891f4e3c627bd384988270ab7a70a7135e9c5dc497a71d0539e9c3344a7a737a131e9c5e0c87a71d950b3a5f74e14e25dd385929b74e2c8a4dd385229d74e17e255d39bd09974e19a233e0a2e9cd604f3a73d012ce9d7b4c116d69d3855b9274e2aae3d00b8e9c2cc47ffd51d396459874e40fa77d8a0e9c74842d217ed38b0483042bda75ad3055b5bb4e29b24ed3ae849db4e2afa56d38f1b99b4e192e3d00a369c59ecf5a77c311a8056b4e5b1e6ad38b5b92b4e3a9272d3954294b4e3a5662d38a9590b4e3c767cd386009734e14e26cd38bd69334e14fa74d38f3e9534e601a64d384b19134e10ba78d3862e9634e145a68d38afa9234e789270d38ad69434e3a6260d38e9d9034e3e9a7f53862097d4e2c566f53853293d4e2ad677538a6d95d4e17e267538aca91d4e2fc20954bda9c7d34b6a74b9335a9d0d4c96a7088d39a9d7424a6a75f8931a9d0124c12543538e6c9f54e111a5d53afc49b54e80924d5384f79d54e2afa5553bca99954e3aee45539bca8cf92f2a708012ca9c31c4d2a70bad24a9c5eb4e2a7172328a9c5ffcc2a70bbd20a9c55f4fca70a7d2f29c79f4dca71d772729c77b4eca709632b29cebfccca72c552329cde54f4a7159d2d29c2f8cd4a70a532529c2ecce4a70c732929c73ccc4a7080b2129c782cf8a7174b2e29c572cd8a71e192629d21c4e8a709fd2a29cb864c8a70ba32229c2414f0a70bc52c29c89d4d0a716992429c7724e0a70bc92829c5784c0a71d6d2029c2dc4ff270b8b2fc9c312cdf271d1127c9c2224ef2717932bc9c554ccf270cd523c9c2accf72709532dc9c77a4d7270c210e8052e4e180273938bd694e4e2e466393865290e4e2d4a7d9385769764e2d5e6d938b869364eba127593afc49564e688265938e6c9164eb526799384aa9664e177a69938abe9264e3cfa71938b709464e2aee619384b19064e75fe7e93962a97a4e17c66e93852993a4e17667693863995a4e2b9666938f0c91a4e17467a93848285a62b5270adb3549c5b6c9527162b3949c24aca527156b3149c2cec852773d117005f24e10025c939a819b24e2b524c9385c59d24e3a0254938bc99924e2c82449384e98ca92f12717932c49c294ca545689386009224e2c72709385949424e4fb215b0b049cf404116d40938b1087e22fe271e3f2f89c74fcde271ec72789c579cee271cd72b89c7f3cce27166f2389c79bcf6271cdf2d89d2fd4d627173f2589d2c0ce6275aa32989def8cc62767e32189d1ef4fa271d5d2e89dca8cda2715b72689d244cea270bad2a89c58d4ca2708352289d1e34f22717ef2c89c2e7cd2271fad28305244e175a7113bfc29444ec94a61138fd69044ee0267e138bf79784e6b026e13855d9384e2d76761384959584e3a56661385d59184e3a367a13850d9684e2afa6a138f3e9284e39ee7213848c9484e12c66213962a9084e6f2a7c13a4369704e14a66c1399f29304e2c1e74138ee99504e2a16641385229104e2eb27813b2b49604e142268139dda9204e16124288b809c2854a0270a7d18065804e1566401384d99ff8e2f265fe38f299bf8e17164fe38f659df8e2d9657e3970c99472cfc71cd923f1dca8c2b6d7be385fa96f8ed5c66be3b9f192f8e39b27ddcb9f1d1ef4a7c71d5d31f1df77487c717793ef1c53e4bbc70a4f36f1c5a3c9bc759e33af1df674abc709a932f1ccf948bc71de93cf1cdd94106559e3abc09a78e18e249e3962a9c78e6f2a51e38ae49878e180a41e385299fb8e67ca) (ReplayFast.packedGroup 6 0x1d6b3cb5c7dacb2d7092b34b5c22ac92d70c0738b5c7feca2d738ed04b1585ae3a76548aa0b5c306cfcd7161b2f35c58acdcd7172b2735c74ececd7176b3f45559ae1802666b8bd6919ae3dba7a6bb355969ae53ba6a6b8564929ae3d92726b8440949ae3d02626b8f3e909ae3e1a7c6b8538971ae2b226c6b8ea4931ae7f0a746b9542951ae3a76646b8e95911ae2c56786b8555961ae10d6686b8b35921ae1336706b8ead941ae2ad6606b8f6d901ae2bf67fab8ab097eae12c66fab8f1693eae3df277ab9b4495eae10e267aba9d591eae102a7bab8aea96eae3d126bab8b9892eae2e8673ab842285ee2a7570a7131d5c24c458f143ab8a8d9f6ae3a365dab8b159b6ae12564dab8e9d9d6ae3ad655abb9e88fe12cb5771ab22d5c7584f3571e072cd5c549cd3571f0724d5c54f4979571abb755946ae2ffa61aba369906ae3e1a7eab849397aae3a2e4bcab755d32ac9d570c773b55c7c5cad5729dd3355c2aec8d5716bb3d55d7e24b557092b3555c74ac95571e233955c301ca5570bfb3155c79f4855709633e55c78b4b95720b13655c591416254cab8bd69d2ae2a7a54ab8aee992ae187a44ab8b1b9e2ae3bda58abb1e59a2ae197648ab8b159e42ae1571d5d2855c5ff4c1577f2b2055dbcac97957f2b8eb097caeee560926b795c781c9e571d173b95c7c348da5572b8ee199caedb96472b86169ecae3c5a5b2bb815968aad6577a2b04b152cae2e46732b861194cae1446632b8621979ca8657157d04435f4ae13a65d2b8ee99b4ae2f264d2b85299d4ae3d96552b85658cef2ca5708012295c31c4f25717232c95de0acd2572b152495da0ace2570c432895c294cc25721bd2095c31ccfc5715cb2f15c2fa4dc570ba32715dd214ec5709052b15c5d8ccc570b612315c7d842d317a2b84468d6e2b4571e7d3515c258c945715fb3915c7feca457162b3115c22ac84571d3b3e15c7dacb85773d13615c22347f094c2b8a6c9d0ae39b256d2aa15c5c8cc8571cf32215c572c6c51782b91de960aef8a22b14b415c8ef4905738bd158a5c0ae1802502b8538980ae3ac2402b8a709ff2e15c25fcb8f039bf2e97964fcbb3e59df2e125657cb8efd8b502cf9717ad23e5c556cf79709db2de5d8224d7970c5d0f6a52f2ef4e25788b9e5c3004a797550b0bd658f2e7a0243cba3b985aeafb9717fd2ee5c22348da56dcbbb449372e2f5a75cb8eae9572ec91665cb8f4a9172e3cfa79cbaf459672ed31669cbb5659272e2c5671cb8e9d9472e14fa61cb85ca9072e3e7a7ecb84d697b2e10ba6ecb841293b2ee7a276cb8eb595b2e3ed666cb849591b2e11567acb860396b2e3ff62208b565c200495970bad3965c5c8ca5971fff3165c76ac8597156b3e65c7b6cb9970cbb3665c57ec999708073a65dcf44a99709633265c2f8c8997664b3c65c2a84b19715a13465c7a84919717a13865c229ca19717073065c740481970b933fa5c314cbe97095337a5c5e4c9e970a533ba5c554cae9714f333a5c5bcc8e9709f33da5c232cb6970a3335a5c572c96970c4b39a5ccf94a6972e1931a5c2e8c8697594b3ea5d82c4ba970a2336a5c308c9a97414b3aa5c540caa970b9132a5c75b48a970ba53ca5c5e742c29594b863c9a52e2cf2494b84bc9c52e2a6e514b849b9852e111a2a18a0a5c5c8cfc970a232f25c308cdc971f632725c7e0cec970bc52b25c2a147d11664b85389192e2f5a7a4bb2c59692e2b3a6a4b862e9292e10ba724b90349492e2baa624b9f449092e14227c4b85429712e2c8a6c4b85229312e17e2744b99689512e2fe2644b8ee09112e2afa784b91c79612edb16684bb0259212e2e0e704b85439412eab161586b025dfe2c8097088d21d95fe2e10025f8b8fff9be2e2af24f8b9ce49de2e437a578bad8299e2e14a6478b85f49ee2e67ca5b8b85699ae2e3ba64b8b8e799ce2e2b96538b8bc898e2e5c32438b8b209f62e3bc25d8b8f8c82f12db1708a726c5c769ceb171ea72ac5c55e4c231658b853e87cf28b1717ad3cc5c23b4b31716ed0f9e5a62e1776498b8fdd9c62e2c56518b8e959862e2ad6418b8b9d9fa2ee7a2548aaf45d9a2cdd17162b2745de42ced177ff32b45c2a84ba15668b860091a2e2f5a7a8b8ab596a2e19766a8bb9e892a2e7a02728b866494a2e1592628bbff990a2e15427c8b857c9722e2fd26c8b8ff59322e3a56748b8b9d9522e172a09acb245c3004891717ad3c45d442cb1170aa13445c5e849117710b3845c5774a117690b3045d742c8117162b3f85c55acbe17095b3785c7b6c9e170cbb3b85dcf44ae1716d53385c27548e173d013d85c5c84b6170cc93585c2b24961708153985c2be4a6171d0d3185c5fa4861736893e85c24c46a515d0b86009b42e2f5a4d0b85f59d42ef216550b86649942e1592450b857c85fa2f2173d012c85d9dccbf11690b86009242e3b023ac0b885c7c1cdfe5510b86009842e2f5a410ba2059f82e3b025e0b8eb09b82e3c0e4e0b98a09d82e7f42560b84ed9982e2bb6460b8f839e82e12565a0b8b959a82e39b24a0b8abc9c82e1576520b85039882e2afa420b853e9f02e9fe65c0b86439b02e3bda4c0b9c769d02e2b3a540b85229902e83721686a205c5eb4f0176ff32c05c5774d0170c3d2405dffcce0171ded2805c32ecc0175f892005c58accee57ff38a8397fce164e63f2b7f9d4fcc9fe70a7d3bf9c79f4afe7096333f9c57ec8fe71dfb3df9c58acb7e7092b35f9c2eec97e709db39f9cf8b43e7953f38bd19f7cac7e716e921f9c2234cf657df3acf9977ce14fa6df3b979937ce2c5675f38ab5957ce3db665f3b9e8917ce7c5a79f3af798aa12b3e70a7d34f9dcbcc93e74ef338f9c58aca3e736c130f9c7b6c83e7173b3f79cf8b4bde71d2b3779c7eec3e794ef385389dbcee5e656f38b1599bce2ad646f384ad9ebce3db65af385f89abce2c8a4af399508fa22e5e717ad2979c2eecc5e71f3d2179c5bb4f9e73e2d2e79c576cd9e73d512679c5cace9e716452a79c281c71d964f38ac8913ce81e678f38b15963ce1356)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x427b8a959f1ee2cd65c7b861d9b1ee3c764c7b8b159d1ee1256547b8a6d991ee2b56447b8b6d9e1ee2b2a587bb03d9a1ee2cea487b84aa9c1ee2da2507b8abe9686ac0f70c01203dc5eb4ff770a652fddc3194df770c4127ddc77b4ef771d312bddc2f94cf771db123ddc2ed413e97bbb860096eee2ffe6bbb8fff92eeef97673bb8b0f94eee183e63bb8af790eee3ace7dbb840f976ee199e6dbb8b57936ee3dde75bb84a3956ee17de65bb852b916ee13de79bb8ec9966ee3c6a69bb9fc2926ee550a71bb8fa6946ee3a7661bb8e95906ee2c567ebb8a9597aee2cd66ebb861d93aee3c7676bb8ab595aeeb57666bb8b3a91aee3b627abb85328f22ab5770c01355dc29c4957716d1395dc3344a5770c41315dc2fc48577163131515f2ee18025cbb85389b2ee2ffe4cbb8fff9d2eed5b654bbb39d992eee47644bba45d9e2ee3aa258bb8bb39a2eed8760a16a45dc5ffce1774f3b285dc7d34c17717a5205dde4ecfe771d932f9dc54bcde770bdf2a9d53cee3ffe773b858f95cee2d9e6b3ab39dc5ffc8e771fff3d9dc24d4b6770a35064f5acee18024b3b85389ccee3ffe533bb91d98ceeaa76433b8ec99f4eeea765d3b84709b4ee15c24d3b9f1c8751aea774c3b281d554ee2ffe653b8413914ee117e503abc9dc3004b27717ad349dcbe6492771dad389dc7a94a2771d3b309dc2cec8277173b3f1dc58acbc77092b371dc74ac9c770a2b3b1dc20ecac771f5b331dc59d48c771f153d1dc5b44b47714e5351dc7b94947717472d6d5c8ee2f5a523b8bff988ee3ffe423b8f019f0ee2b7e5c3b8b4f9b0ee3b262f98a61dc5eb4e87717ff2a1dc76f4c87708bf221dc7e7cf0771d932c1dc5394d0770c2d241dc56b4e07727092079540ee2ffe603b8fff900eec7b67fdb864f97f6e3cae6fdb84d793f6e123e77db8ec995f6e29ca67db861691f6e2b5a7bdb8e9d96f6e2e766bdb8b1592f6e3a5673db865d94f6e6b025f38b1edc5ffc87b71f4d3eedc5e94bbb749db36edc764c9bb71e933aedc2a4cabb7085f32edc258c8bb714e53cedc57ecb3b71f1534edc58ac16b549db86009c76e2f5a51db95429876e5f3241db8e959fb6e3d4a5edb8a959bb6e3eb64edb861d9db6e3e2a56db8b3a99b6e29ca46db8f729eb6e2da25adb8aab83102d5b717ff256dc7ffce5b71ce7296dc5d7cc5b7151f216dc2d7cf9b708df2e6dc5ebcd9b71f47266dc2d5ce9b71dcf2a6dc257cc9b71d93226dc78d4f1b717a52c6dca604d1b72a85246dcd604e1b71d2b286dc7d6c152960db85d69036e96562300bfaddcc6cbeb7571b37adc294cee354f5b8ac28cc62eeb709f32badde86417e5675b8b888f8228eb737953dadcebfcb6b733e52bf45ad6e86b64b5b8b349cd6e6632535b8ac298d6e10b23e08a1adc290cfab708b92a155756e10026d5b86389356e2ffe755b8fff9556e9436655b8ebb9156e3c3e795b962a9656e6f2a695b85299256e67ca715b8ee99456e39e6615b8a859056e2b967e5b8bea9796e5c326e5b8b289396e14a2765b8af09596e13c2665b85b89196e2c227a5b8f849696e3a026a5b85e29296e1726725b8f8c996e2a4b70801312dc31c484b70bad3e2dc5c8cb8b717ff362ddae6c98b715f93a2dc77e4a8b70bf9322dc74bc88b709713c2dc2a8cb0b71677342dc77dc90b76de5382ddda6ca0b7731b302dc2acc80b71fad3fcdc2f24bf370a5337cdc5e4c9f370c733bcdc5d2caf370b9333cdc22648f371efd3dcdc2784b7375ea12a2a5ae6e10024b9b85d69ce6e2e46539baf8d98e6e1006439b86019f66e10da5d9b8b369b66e177e4d9b8a879d66e3dee559b84119966ee342459bb98d9e66e1196599b85299a66e2f26499b8ee99c66e1466519b86399866e3ce6419b8e799fa6e2a965e9b8ba59ba6e17264e9bbe8a995e2ed370c712b4dc5c8ccd3717ff234dc7ffcf5375f1b2d4dc57e4d5371df9254dc2fe4e5371671294dc228cc5371677214dc77dcf937731b2e4ddb794d9370a53264dc2acce9370c732a4dc79ccc937154b224dc5e4cf13717bd2c4dc2e4cd1370b8b244dc5a64e1370c99284dc2784c1373503204dcb004fe371e11062c57c6e94366f1b85fb93c6ed3921e1ebb8ddac6c18e1571bb98d99c6e2b0a471b8a8890702f6370a7d2d8dcc034c0616b1b851992c6e6826431ab98dc2004a6370c53318dc7acc9b11431b86389f46e14665d1b86398fc92da370801268dc31c4ea370bad2a8dc5d24ca371f49228dc2324f23709072c8dc749cd2371597248dc5d5ce2370897288dc57a4c2370ab3208dc5accfc3717932f0dc214cdc370833270dc21ccec370b712b0dc5784cc371e05044c5186e2b927a1bb00982fa2b4370a71350dc5644fda54a1b86009c86e14e2521bab959886ee156421bb2d59f06e2dd25c1b8e6c9b06e2f424c1baff59d06e3b02541b8eb09906e29c2441b85709e06e3c0e581b8a939a06e9796481b94ee9c06e1576501b84959806e13b6401bb3e59ffae185a3140aff5d46acdfd7566b27f5c58dcefd709272bf5c745ccfd750eb23f5d17acf7d70a792df5c553cd7d71d4925f5dd7ace7d71e7d29f5dbfccc7d7616b21f5c58acfbd715fb2ef5c201cdbd7096326f5c211471d975eb8496957ae3c5a65eb8f3e9acaa8bd717ad3cf5c2234b3d7157d34f5c29f493d71e7d38f5c57dca3d7300d30f5c567483d70c5d3f75c2174bdd70a5d3775da4949dd733e53b75dcbacadd7092d3375c78b48dd709633d75c7fecb5d735b93575c22ac95d71f6b39e85cbaedfe652eba0b598baeead642eb8b159f3ae3db65ceb8afd9b3ae7d124ceb8aea9d3ae584254eb84b1993ae108a44eb85089e3ae3a1e58eb8aa79a3aedbca48ebb3b59c3ae13522848a875c546cc1d71d1b2075c58acfed7092b2fb5c77ecded71e7d27b5c258ceed71e2d2bb5dd5aca7e5676b840091daedbca7b6b8a8896dae15666b6b8f5992dae2f26736b852994dae1726636b853990dae3a967d6b8ee9975ae39e66d6bbcbc935aeebca1790bab5d85acaad7082532b5dcf448ad7) (ReplayFast.packedGroup 6 0x88f27d3c250cef4f41fd2bd3c2c0ccf4f1f0323d3c2e8cf74f1d6d2dd3c2614d74f17a9305e52e9e3ffe73a78ffa94e9e2a3e63a7a6d390e9e2ef27da78a7c9769e3f1e6da7ab138223a9b4f0a713ad3ccf54ab4f358132d3c32ec8b4f16bb3cd3c58acb34f1d2b34d3c31ac934f1d3b38d3c2daca34f087130d3c7ec4834f1dad3f53c24c4bd4f09091b205ba9e18024ea785389da9ec94e56a78bc099a9e3f0246a784a89ea9e2aa25aa7840b9aa9e2a2e4aa78ed89ca9e18d652a78b3598a9e3cd642a78b159f29e3a565ca78b959b29e19764ca78b9d9d29e11b654a79ac0893a2c94f17ad2253d629cf14f0a03391d5629ea14e68a7a7939229e3f0e70a78fa690feaa14f0a713053c2934814f16c73f93c535cbe4f0a6f3793c577cabf54f278bd69dc9edf8e57278abc99c9e2b7a5326a393c29c4f64f0b6b2d93c5cecd64f1dad2593c56b4e64f16cd235054c9e180263278bd690c9ec3f67d27afc49749e550a6d278e959349e2cd675278fad9549e17b66527a9e39149ec8e279278eae9649e6b026927846b9249e106e7127ab639449e67ca6127970c9049ef04e7e2784389789ecc4e1fb0b713c258c9c4f156b3b13c28b46e1156278441907f2cc4f0a712313c5cd4f44f1f4d2d13c3344d44f1ed12513c5834e44f1dad2913c7a5cc44f1e752113c74ecf84f0b352e13c58acd84f2f992613c55ace84f09032a13c2fc4c84f41fd2213c78c4132d78278bbc9609e29f2682784cb9209e3d2e7027a0fe9409e1206602784419009e2c1a7fc78f3a97f1e166a2f98b7e3d5f1c9f8f67c73be3d111c2a4d57c7a22387afacf8f0c0123e3c5eb4f78f5f892de3caa14d78f1d2b25e3c7d6ce78f43c729e3c3294c78f0aa50f8a50f1ec8e27dc7849e9771e2c6e3580b6e3c5ffc9b8f1fff3ae3c7584ab8f160732e3c541c8b8f0b873ce3c311cb38f154734e3c331c938f1dc738e3c7f1ca38f0a2730e3dbd64838f1e473f63c28d4bd8f1d933763c75249d8f29813b63cd60451d156c78bff99b1e3ffe46c791929eb1e17265ac786299ab1e12a64ac78bc99cb1e14a652c78aa998b1e119642c785199f31e2b965cc786259b31ebc8e4cc7863c9d31e2af254c7853c9931e3cf244c7bc309e31e3a9258c7a1a39a31ec68e48c78b0f9c31e183e50c78f0f9831e3ace40c7840f9fd1e199e5f478b579bd1e3dde4f4784a39dd1e17de5747852b99d1e2f1e47478f879ed1e3c6a5b4794c09ad1e550a4b4794ee9cd1e3a5653478b7d8e21ac68f673b36a350d1e2ffe7d478ac99751e3b261dbeb6a3c5ffc9a8f1fff3aa3d111caa8f1ebf32a3c76fc8a8f16ef3ca3c2c5cb28f1e9f34a3c5efc928f163f38a3c32bca28f152730a3c58dc828f29813f23cd60478295e4784469b91ee90e4e47b3839d91e2b2656478ea49991e2ffe46478fff9e91e888e5a478b0f9a91e183e4a478eb39c91e103e524786679891e2d5e42478f779f11e128e5c4785f79b11e14ae4c478f1a9d11e3df2544794c09911e53ba4628a223d9cecd08d7847854a9611e7e7e79c8b423c5ffc908f1fff3823c7be4a08f6f873023d461c808f0c9f3fc3c5a7cbf0f093d135a5be1e18024f8785389de1e2ffe578784a899e1e2aa247878b789ee1e3de25b87840b9ae1e142e4b878a8b9ce1e10e253879b4498e1e127a438786359f61e2cd65d8784b59b61e2c564d878e959d61e115655878afd9961e2e76458784fd9e61e3b5a59878e919a61e610a0b22a4c3c7774e30f0a3d0ef65461e180261878bd69061e2ffe7e878fa697a1e2f4a6e87b0fd93a1e3b5a76878e9d95a1e2e7666878b1591a1e3a567a87851596a1e2cd66a878fad92a1e10e272878fd894a1e44926287854a90a1e2da27c8784509721e154a6c87849e9321e17ae0c40ba43c2eb4a90f17233243c5ffc890f1fff3c43de41cb10f1ffd3443c200c910f0c033843c245ca10f172f3043c20fc810f0abf3f83c26fcbe0f0a9f3783c208c9e0f1d933b83c78d4ae0f1d5d3dd859c1e2ffe47078fff9ec1e3d7e5b078edf9ac1e2dde4b07858b9cc1e3d3e53078bdf98c1e2c7e430786579f41e2a4e5d078b1b9b41e3c3e4d078ec99d41e3c6a55078ea49941e530245079ac09eec2f20f7f3d2c83cb864d20f0c232483c288ce20f1f832883c240cc20f60db2083c3004fc0f0a712f03c5ffcdc0f1fff2703c7524ec0f7bbb2b03c5554cc0f597b2303dab6cf40f673b2d03dc8ecd40f78bb2503c29c4e40f17ff2903c7ffcc40f67fb2103c2c7cf80f089f2e03c327cd80f1d472603c795ce80f16cf2a03c26bcc80f1d932203d801cf00f1dad2c03c56b4d00f08cd2403c3334e00f162d2803c28b477b160078e9d9001e2e767ffb8b1597fee3a566ffb865d93fee6b0277fbaf9c95fee2dca3a74b3fdc29c48ff717ff3dfdc7d34b7f717a535fdd87ec97f743fb39fdd5beca7f71e4d31fddb0ec17bd43fb8bff9f7ee2f2e5dfb8fa79b7ee3c5e4dfb8a979d7ee3b2655fb8ed6997ee3a7645fb8b9d9e7ee2c5659fb8e959a7ee145649fb865d9c7ee3eb651fb9ac09c772c3f70c0120fdc29c4fdf717ff2f7dc2384ddf70ae1277dc209cedf71d931f1c55bee2ffe66fbb27d91bee2a4a7afb8ec996bee3d266afb854992bee17ae72fb8fb794bee117e62fb84b190bee2bf67cfb85fd973ee2c566cfb8e95933ee18d674fb85ad953ee2a5678fcb27dc300489f70c713c7dc29c4b1f717ad347dc76b491f72f99387dc74eca1f70b3b307dc5cec81f71ea53fbdc58acbef7092b37bdc74ac9ef70a2b3bbdc55acaef7083b33bdc59ac8ef71f5b3dbdc59d4b6f71f1535bdc5b4496f70cd139bdc7b44a6f714f531bdc7b9486f70bf13ebdc7ec4baf70c4136bdc2c249af717793abdc7a5caaf70b7132bdc265c8af70a053cbdc790c96c1597b8bff9a5ee3ffe497b8b0f9c5ee183e517b8af7985ee3ace417b840f9f9ee199e5e7b8b579b9ee3dde4e7b84a39d9ee17de567b852b999ee3b26467b8f1a9e9eebf125a7b95429a9ee3e9a4a7b8ed69c9ee3a56527b8e9d989ee1676)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b13cdbc2344b36f0ad134dbc2fc4936f0c4138dbc7e14a36f1d6930dbc9d24836f689305925fade18025eb785389bade3c624eb78a989dade17e256b7862099ade3a0a46b785949eade164a5ab784dc85fa2d56f0c01255bc5eb4e56f1fff295bd92dcc56f1d81215bc751cf96f1ded2e5bc32ecd96f162b265bc7524e96f1d3b2a5bc22345bb164b78fff912dea16e78b7858f962de3cae68b78b67922de15f270b784468aa72a16f5737305bc5e5c816f14d73f9bdcf2cbe6f1d49379bc7fac9e6f1d2b3b9bc2234550957378bd699cde3bda4737865d9ecde2c565b378fcd9acde3a764b37a99b9ccde15f27d36a99bc29c4c66f0a4d219bc59347fe17d37b80c974de111a5f88b69bc29c49a6f152d3a9bc744caa6f537305f8594dec1b60c22a29bc3004f26f0a712c9bc5ffcd26f1fff249bc5e04e26f1f81289bc2544c26f1551209bc5bc4fc6f1ef12f1bc5d9cdc6f0817271bc285cec6f15172b1bc329ccc6f1d93231bc78d4f46f7a712d1bc7524d46f0af9251bcf404e46f15b1291bc32ecc46f162b0635508de142a7c37b39d970de2e1a6c378bd6930de2ffe74378fff950deb4ae6437a1eb910de2a4a78378ec9960de3d2668378549920de2b7e70378413940de142e603785eb900de2a5e7fd78fb797f5e17be6fd7845f93f5e193e77d78bdb95f5e12c667d78afd91f5e17f67bd78b1596f5e3a566bd785f592f5e16b673d78a9594f5e2d7663d7b24b89c7a87af17ad3eebc5ffcbbaf1fff36ebd795c9baf76d73aebc56fcabaf082732ebc2f5c8baf152f3cebc7dbcb3af0bdf34ebc22fc93af0c9f38ebc5edca3af5f8930ebcaa1483af1d2b3f6bc54acbdaf1f5b376bd925c9daf78470bd65db5e3ffe56d7bbab99b5ec9ae46d7844f9eb5e2d3e5ad78ea39ab5e3cae4ad78b679cb5e135e52d7865b98b5e3a7a42d792c79f35e61d25cd79ab49b35e7ed24cd793ba9d35e3a5654d78b5d8e9d2c9af4b57226bc7e1cf1af17972c6bc7d3cd1af1e2f246bc7cbce1af0b37286bc74f4c1af2ce9206bc58acfeaf0a2b2fabc32ecdeaf415727abca6143eb57757853895d5e149a67578a6b91d5e14de7b578aef96d5e187e6b57941c826da96af17ad39abdc25ca6af4d5731abc2dbc86af1cef3eabc2bb4baaf73b136abd7e2468814d578bd69d55e6b325557bc539955e2f5a4557afc49e55e550a59578e959a55e2a5649578fad9c55e82ae51578b769855e68825a70a0abc5eb4fcaf35813c235795e18026e5785389395e2ffe765784a89595e2aa26657850b9195e194e7a578e9e931c2b4af0a71352bc5ffc94af1fff392bc7494a4af0925312bd115c84af16f13e2bc7bc4b8af1767362bc205c98af0a173a2bc545ca8af0ca7322bc74f4b4e144578bd69e15e2ffe58578fff9a15e872e4857858f9c15e113e5057864f9815e2d3e40578ea39fe5e3cae5f978b679be5e135e4f97865b9de5e75ea5797954e99e5e16d647979a309ee5e4b1e5b9798749ae5e3a564b97be389ce5e152a5397850c98e5e2d7652e8a1cbc5ffcfb2f79972ecbc7d3cdb2f0a6f26cbc2dbceb2f1f6f2acbc73bccb2f1f3722cbc74f4e76179978bff9665e8d2e6997b8cb9265e17be4a96b8cbc29c4a32f419730cbc57c4e12d419785389fa5ef12e5e9785269ba5e2c9a4e978a6b9da5e136e5697855699a5e3a7a6e68a34bc5ffcf52f152f2d4bc2cdcd52f1d3d3c0c52a5e2f5a72978bff94a5ef12e62978adf90a5e104e7c9785eb9725e117e6c978bdb9325ee7a27497afc49525e92d264978f1e9125e2fba1decbc4bdc25cb12f7f17344bc7c5c912f1d3d28185c25e2f8e50978f139825e3e0e40978e9e991c2fe2f73d12f8bc2dacde2f1d2b278bc5aecee2f35992b8bdec5cce2f0877238bc74f492d17b179ac09a0c2b62f16e9358bc7364962f17a1398bc7684a62f6dc7318bc8c94862f0b933e8bc7e4cba2f0c53368bc254c9a2f17933a8bc214caa2f0a53328bc554c8a2f0ab33c8bc53ccb22f168b348bc232c922f1f73388bc28cca22f15cb308bc312c822f6ce73f0bc7524bc2f17ff370bc7ffc9c2f74173b0bc5494ac2f1d93330bc7a4c8c2f0a933d0bc56fcb42f0827350bc285c942f0bd7390bc54bca42f1f6f310bc2f7c842f08bf3e0bc327cb82f0c1f360bc258c982f0a35217d5d05e2ffe54178fff9905eb9ce44178b0f9e05e183e5817850f9a05e3bde48178eb39c05e103e501786679805e2d5e40178f779ff9e128e5fe785f79bf9e14ae4fe78f1a9df9ead8e57e799f299f9e550a47e78e959ef9e2a565be78b359af9e17b64be7861d9cf9ec7ce53e7b3238787ac7cf0bad21f3c5eb4fbcf1dc32ef3c55e4dbcf2e1926f3dfcf4ebcf66e72af3c5de4cbcf14f922f3da1c4f3cf178f2cf3c7c3cd3cf562724f3d07f4e3cf160d28f3c240cc3cf1f0320f3c79d4fdcf1f4d2f73c75b4ddcf0b352773c5674edcf17b52b73c2274601966e7860091b9e14e27ae7843896b9e3f626ae78fa692b9e2da272e7866894b9e3b5a62e7862090b9e3a767ce78b189a262b9cf673b3a735b39e17ea4ce7a41895b1ae9cf17ff2a73c7ffcc9cf79672273c26fcf1cf15bf2c73c209cd1cf0a172473c2f5ce1cf152f2873c7dbcc1cf1ddf2073c2f7cfecf08bf2fb3c327cdecf56c727b3ccf94eecf5f892bb3caa14cecf1d2b23b3c54acf6cf166b2db3c7d6cd6cf0bdb25b3dc774e6cf1d5d29b3d959cc6cf157921b3cb864facf78fd2eb3c5ffcdacf177926b3c53e4eacf1e4f2ab3dc09c131d65678bff9159e888e1dbebcb3c7ffcb2cf6ea734b3c747c92cf0b1f38b3c227ca2cf0a9f30b3c5a7c82cf1d473f33c5d9cbccf1e573733c5b3c9ccf09af3b33d5b1caccf33e53333de99c8ccf44470f4f5e99e14e25a678abc9a99e5c324a67bf9e9c99e974e52678b069899ee0ce426799ea9f19e6b025c67865d9b19e2d764c678b159d19e3a56546786359919e3a76446785b59e19e10e258678fd89a19e2b5a486786688c162e0cf0bad2833c5c8cc0cf1fff2033c5de4ff4f14f92fd3c7e3cdf4f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6b3557c58ac955f172b3957c57eca55f081b3157db2bc855f274f3e57c5d7cb95f1f4d39875b2be2ffe4caf84bc9d2be2cf254af84c7992be7fd21e4ea257caa14f15f1d2b3797562be3c6a68af9c32922be7bb270af85db942be3d6e60af9542902bed65e7f2f8e9597cbe2a566f2f8b359963a9e5f17ff3b97c5494ae5f0af93397c21dc8e5f0bb73d97c5edcb65f1e3532385acbe2ffe4b2f8ab59ccbe16d6532f8fb598cbe2c56432f8e959f4be11565d2f86359b4be3a764d2f8e7d9d4be2a56552f8ffd994becf9e452fa4979e4be15f2592f8bdb9a4be3c6a34f4a497c5ffce25f08712897da8bcc25f26792097d78bcb79d7e2f85a18258abc5f1e353717cd3ec9c5f15ad3b17c76b4ac5f35993317c31dc8c5f0acd3d17c258cb45f09130e915a8bee45e4a2f8f1a8b762e45f17ff2917c26fcc45f1fc72117c307cf85f17b72e17d47d4d85f15a12617cb7a4e85f0b932a17c314cc85f17932217c294cf05f16f32c17c27ccd05f08cb2417c572ce05f1ed12817d9ef4c05f2e192017cb764ff9f098f2fe7c5d7cdf9f1dd527e7c7f54ef9f09792be7c9d3c10bd67cf8bff91f3e2a4a7bcf8ec996f3e69f617b6b5e7c5ffc979f1fff39e7c7574a79f564f31e7c21dc879f0cb73ee7c2edcbb9f1f3736e7c26dc9b9f0b373ae7c7c1cab9f1f1732e7c7adc8b9f1fb73ce7c5c1cb39f08b734e7c5edc939f51f538e7c764ca39f1e3530e7c7524839f0b933f67c314cbd9f17933767c294c9d9f14f33b67c232cad9f0a333367c572c8d9f33e53d67c2234b59f5f893567caa14959f29dd3967c74aca59f0c773167c54ac859f166b3e67c2f6cb99f0c3b3667c78ec999f2e193a67dd6dca99f0c013267c29c4899f17ad3c67db93cb19f1f4d3467c76b4919f1d3b3867c2ceca19f162b3067c24ac819f1ceb3fa7c53acbe9f658f37a7c7f149e9f14f93ba7c5de4ae9f093733a7c54dc8e9f554f3da7c2fc4b69f754f35a7c76c4969f16d139a7c3104a69f53b731a7c5adc869f162d3ea7c7e24ba9f172136a7c57d49a9f0a7d15b05d53e1962714eaaa7c31c4ca9f17f122a7db38cf29f0b712ca7d5b4cd29f4c2b24a7c7a14aa59714f86009453e1262614f8b189053e166a7e4f86209793e14ca1fb4b727c31e49c9f16793b27d5e0c2a6d564f8bff9993e3ffe464fbefb9e93e137e5a4f8adf9a93e3f8e4a4f84139c93e17ae524f8a979893e3ede424f8eef9f13e17be5c4f845f9b13e193e4c4f860f9d13e1742544f8f509913e2b42444fa8fa9e13e1726584f8fc99a13e18a6484f8ea49c13e15f2504f8bc99813e10a6404f85299fe3e2de65f8f84f99be3e11964f8f8fe99de3e2a66578f851999e3e2b96478f99f29ee3ef31e5b8f8f499ae3e15264b8f84b19ce3e2bf6538f85fd98e3e3ff6438f8b159f63e3a565d8f84559b63e18d64d8f8a959d63e3ed6558f84469963e1802458f981c829c2f31f17ad2cc7c5ffcd31f528f24c7c76fce31f0bdd28c7c58f4c31f158d20c7c77b4fd1f0cbb2f47c5aecdd1f162b2747c74aced1f0c6b2b47c74eccd1f0b6b2347c7ec4f51f08712d47c29c4d51f1f4d2547c3344e51f30590f5654a3e1802628f853890a3e5c327c8fac479723e891e6c8f84469323e550a748f8e959523e2a56648f8b358c0e2891f156b3c47c58ace96d588f8bff9a23e3baa488f8fea9c23e10be508f84469823ef01e408f84c79fc3e12f25f0f93a79bc3e2ebe4f0f8fa69dc3e5436570fb98799c3e2ad6470f85b59ec3e2c565b0f8e959ac3e18d64b0f8a9599ef2e61f0c712987c29c4c61f17232187d783cfa1f166b2e87dd83cda1f1d2b2687c28c4ea1f173b2a87c7ab4ca1f15cd2287c28b4f21f162d2c87c258cd21f0bf12487c558ce21f17f12887c2e8cc21f0b712087c7444fc1f0b8506445783e14e26e0f8fd89383ec7560870bb07c29c4ac1f0a6b3307c59ac8c1f092b3d07c74acb41f14eb3507c20ec941f173b3907c7ab4a41f0a2d3107c58b4841f09633e07c2fc4b81f15633607c2214981f0cd13a07c7424a81f77d93207c2154881f09030b3a5e03ea01e580f8ab59a03e2c56480f863588192e01f381905385403e111a600f8f689003e3e9a7ff7843897fde18d66ff7853593fde2cd677f78b1595fde125667f78e9591fde2bf67bf7841d96fde18b66bf78b9d92fde3d5a73f7b69b94fde12c663f78ec190fde3f2a1674befbc7ffcbbef1d9336fbc57749bef0c3d3afbc54f4abef5b7732fbc77548bef1e353cfbc30d4b3ef1d1f34fbc2c7c93ef089f38fbc2a7ca3ef169f30fbc551c83ef1d473f7bc795cbdef16cf377bc26bc9def1eef3b7bc7a7cadef091f337bcf4048def15a13d7bd47d4b5ef0cbb357bc5aec95ef09bb397bc2e4ca5ef0c53317bc58ac85ef1d2b3e7bc22acb9ef1d49367bc2be499ef17933a7bc294ca9ef0c6b327bc2fac89ef1f9b3c7bc2dacb1ef1f2b347bc5bcc91ef09f3387bc232ca1ef15cb307bcb86481ef57773fbbc25e4beef167937bbc223c9eef1f8f3bbbdfadcab6d57778fff99dde4e9e47778a8f9edde111a218aadbbc3004d6ef17ad25bbc7ffce6ef6e7729bbc3294c6ef1ea521bbc591cfaef1f4f2ebbc26bcdaef0a6f26bbc2dbceaef1cef2abbc7524caef0af922bbda5dcf2ef088d2cbbd5cc4550969778fa6925de111a71779542945de3a566177861d905de2ef67e778bda979de15c61782b73bc5eb49cef1fff3b3bcd664acef6ab7333bc27b48cef1ffd3d3bc280cb4ef1e03353bc298c94ef1663393bc289ca4ef1e27313bc7f7c84ef169f3e3bc587cb8ef17bf363bd47d498ef0b933a3bc314ca8ef1d49323bc2be488ef17933c3bc294cb0ef08cb343bc572c90ef2e19383bc2234a0ef75b7303bd0edc80ef158f3fdbc25e4bf6f1f4d37dbc76b49f6f1d3b3bdbc5cecaf6f162b33dbc74ac8f6f0a2b3ddbc59acb76f268b35dbd5e0c976f08df39dbc253ca76f080d31dbc250c184543b78fa69f6de3da25db79dcc821d2db6f0c0126dbd22b414e175b79e42855aaab6f0c0132dbc29c48b6f) (ReplayFast.packedGroup 6 0x6f3f853893cfec67e773f8bfc95cfe3ff2673f8fa691cfe3b5a7b3f845d96cfe11566b3f8b2d92cfe164a733f8a7c94cfe2ef2625eb19fc3004867f0a713e9fd68fcba7f1781369fc7e049a7f09513a9fc5544aa7f1517329fc7dc48a7f08f13c9fc76c4b27f0c6b349fc59ac927f162b389fc74aca27f156b309fc32ec827f15fb3f1fc5cecbc7f3581371fc56b49c7f1dad3b1fc759cac7f0acd331fde37c8c7f09633d1fc78b464815a3f86009a8fe3e9a4a3f8ed69c8fe3a76523f859d988fe2e76423f8b159f0fe12565c3f8e959b0fe14564c3f8ab59d0fe12b6543f8a6d990fe3bb6443f865d9e0fe2b56583f841d9a0fe16f6483f8b359c0fe3eb6503f8fdd980fe99be403fb3ef9ff7e17025fdfb0fd9bf7e128e4fdf8abe9df7ef1be57dfab95967c2cfbf0c0123efc5eb4f7bf41df2defc20f4d7bf09dd25efc8924e7bf17a529efc2a94c7bf358121efc2204fbbf1e812eefd177cdbbf14e526efc2cd4ebbf17b52aefc92bccbbf1ed13cc15177e2b2a79df860a9677e7c7269df8f3e9277ebc1e71df8abe9477e29f261dfad0d8a4aa83bf458b3f6fd2b7cbdbf78df376fd637c9dbf66e73b6fc53e4adbf1779336fd286c8dbf0c8f3d6fc213cb5bf157d356fd717c2eed4adf8b579cb7ecdce52df8a7c98b7e2ef242df8f879f37e2f1e5cdfae2f9b37e2afa1d76a66fc5eb4e9bf0a032a6fc5db4c9bf1ced226fdc8ec3e7978dfac2894182b1bf0c01346fc5eb491bf0aa5386fc5a94a1bf1647306fdfa7c3b5d40df86539fd7e10ee5f5f8f9b9bd7e166e4f5f8f839dd7e3d6e67b2abafc26a43bd1675f8bd691d7ebcbe7b5f84f696d7e3ffa6b5f8b3192d7e144e735f8f1394d7e2a2e635f8fef90d7e197e7d5f8e769757e10ee6d5f8e6c9357e111a655ebaafc2004aabf2f9532955957eb2be455fad3485ff2f2bf4fa90b0f5657e18f2695f8f7c9257e29f2715f8bbc9457e2f7e615f8ac79057e129e7e5fae2f8da3abcbf7b9f372fc2e1c9cbf17cf3b2fc58bcacbf172f332fc2cdc8cbf1cd93d2fdd064b4bf0c79352fc7be494bf14f9392fc5de4a4bf0caf312fc2c3c84bf1d8f3e2fd8064b8bf3795362fcb15498bf69e33a2fc3014a8bf33e5322fc294c88bf168535765e17e1002585f85d69a17e17aa485f9ee39c17e782e505fa9ca9817e2aca405f98219fe7e6bc65f9fa9aa9be7e122a4f9f85299de7e3ada579f8ed299e7e3d66479faf5093152f73f0c012dcfc29c4d73f569f25cfc2544e73f155129cfc2234c73f25250ed850e7e3fee7d9f8bbb9767e4d2a6d9f9bca9367e8eb6759f85299567e67ca659f84069167e3ba6799f8f399667e39e6699f8ba59267ee1c6099eb8cfd783c16ad519fbcdc9867ef012419f99f28d6d2fd3f3f852f4fc74ecdd3f162b274fc7b6ced3f15fb10e055a7e8d3e669f85e39f72a8d3f57893d4fc7584b53f088d29a05aa7e2ffe4a9f8fff9ca7e1542529fab8f98a7e157a429f85e39f27e3fce5c9f84eb9b27e2c5e4c9f8eb79d27e13be549f8f9f9927e197e449f8f8f9e27e3b26589f8f1a9a27e3a92489fb78f9c27e3b6e509fbbac9827e2f42409fafc49fc7e3fde5f1f9ac09fac2de3f2059278fcf404ee3f088d14c055c7eb62e671fa11b91c7e8a6e7b1fb5e79ac7ab63f1e352d385ac7e2ffe4b1f8fff9cc7e3e62531f8ea498c7e923e431f8f319f47e2d8e5d1f8a6b9b47e14de4d1f8aef9d47e17be551f861f9947e163e451f84db9e47e3b26591f8f1a9a47e15f25f98a48fc5ffce23f421f288fd047cc23f1d932d0f5047e3ffe7e1fb70f9787e3a8e621eb70fc5ffc9c3f461f3b0fc54bcac3f0b37330fc78d4ffdd461f8bff9e87ed43e5a1f84139887ad43f1e35250fd887ce43f17c7290fc789cc8e1621f84469e07a843f17ff3e0fc7ffcb83f1f4f360fc26bc983f0b6f3a0fc7dbca83f1cef320fc78d4883f1d932d385e07e2ffe581f8fff9a07ebfde481f8b679c07e2a5e501f859b9807e3c6a401f8ec99ffbe15f27818aff7c5ffcdfdf1fff27f7dafbcefdf1e572bf7c575ccfdf0bd723f7c30dcf7df1e352df7c764cc8e16bef8bff92fbe3ffe73efb4b794fbe3a3e63ef844f90fbe193e7def8b4f977be2a8e6def8f77937be196e75ef8ec9957bea3ea65ef857c917be404e79ef9d6c967be3f2669ef8629927be4e6a71ef8429947be14a661ef861a907be2a667eef851997bbe123e6eef99f293bbeb5de76ef8ab595bbe16d666ef8b1591bbe3a567aef8a958d3eab5df0c013577c29c495df17ad3977dcdbca5df162b3177c28ac85df0b9b3e77d963cb9df0a6b3677c59ac99df1e6b3a77c24aca9df1d2b3277c5cac89df0a7b3c77c316cb1df081b3477c306491df0a193877d1dbca1df0c413077c7ca481df5b6f3fb7c77b4bedf1ead37b7c2da49edf15693bb7de954aedf1d1333b7c5e243c89476f8bd69edbe2ed2289eadb7c7ca4d6df152925b7c278c11f9736f853894dbe18d6636f85f590dbe3f367d6f8fd8975be10e26d6f850c935be17a2756fa7d7955be3d5a656f8484915be6c82796f84c4965be675e0b24b4b7c5ffc92df4f2f38b7d39bca2df1d9330b7c7a4c82df0a933f37c56fcbcdf08bf3737ca9dc2f6d4e6f8bff9d9beb15e566f84df999be2b7e466f8fe39e9be3bbe5a6f845f9a9be183e4a6f8bdb9c9bea3ea526fb597989be3d42426f8ad09f1be17265c6f8fc99b1be18a64c6f8bc99d1be10a6546f8529991be2de6446f84f99e1be1196586f8fe99a1be2a66486f85199c1be2b96506f99f2981bec75e406f85159febe2c565faf86359bebe3a76468ea7d7c31c4ef5f0a712bd7c5734cf5f158923d7ce7fcf75f0bf12dd7c2c94d75f17f125d7c2a14e75f0b7129d7c7444191163af8bff90ebe895e7daf8eea976be3faa6daf842f936beed5e75af8edf956be3e9a65afb2c7916be18d679af8b35966be12d669af8b15926be3a5671af8455946be2bf661af8b9d906be13f67eaf8f5697abe3a466eaf859193abe12263678bb57c5ffcad5f2de93357cb8648d5f658f3d57c31acb55f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17237920c5af564831ebd6920c26f5248309a37120c571d44830bc76120c7f9d048309d77e20c58bd78831d6f6e20c32fd38831db77620c73655883088d6620d7e251883b4417a20c7574ad3db441f220b51062d7e94418f7c9911bc88315795220d5a7d88831f4d4220c76b5f0831d3b5c20c58adb0830c1b4c20c546dd08315fb5420c5eb590830a7d4420c55f5e0831ded5820c2bdda0830a5d4820dfd6dc0832c210f07681062e46c0418fdfa010612feff818abfafe063afedf8185bfa7e062efeef818fbfabe0611fecf818a7fa3e0639fef781857fade062dfed781b3afa5e063abae781e4c0a9e061346c7818ae3a1e06178efb818ff3aee0613aedb818b17a6e063adeeb81865faae063b6ecb818e6ca2e06111af381afc4ace06550ad3819ac0a4e0653bae3818e95a8e063fdec3818b5fa0e062a56fd818b35af6062af2dd81b2ffa76062f3eed81b373ab6061002cd818a7ca36062ef2f5818f47ad6062c9ed581fcc0a56069d42e5818559a96063d66c5818bc9a160614a629c6fcc0c2e4d730317936cc0c2acd33030be974c0c57255303157d057b726062e4689818446bc607e502b1818ffeb46062d4691818613b86062c4ea181848bb0606106e81818b97bfa0629debe818fdbb7a06bf129e819542bba0639b2ae819ac0b3a0653ba8e818e95bda06143eb68185dfb5a062a5696818b35b9a078d02a681b2ff8317b8d030bd54340c906df5031f5f5d40c7d35b50366e74d40c76b5d5031fc55540c74ed9503162b4540c57ece37df2818400aca0618e2d28185d6a4a071e02e2818eb0a8a0616c2c2818bb0a0a062c0efc818a83af206170edc818623a7206144eec818b83ab206bf12cc819542a320639b2f4819ac0ad20653bad4818e95a52063c8ee4818493a92062a56c4818b35a12062af2f8818fa6ae2063b5ad8818e9da62062c56e8818afdaa2079e02c88185eaa220610a2f08184e9ac2063ba6d0818bc9a420614a6e08185c5a82063d66c0818ef4a020617d2ff01b373afc0629f2df018bbca7c063d0eef019dde8561b5e0317a90eb673c06c3fe0b46c780c3005ee037eff5b80e1c05ae031d814b80c2e05ce031e275380fac042a4dc7018bfa91c230e03cb017d80c5e5d76031f4f6d80c7cbd36030caf7580ca77556033c85065d72c0614e28b018bd6bcc07ca02b3018501b4c062c0693018a8bb8c062f7ea3018f7cb0c062a4683018e7dbf4062df6bd0184fdb74062c569d018e95bb4061156ad018ab5b34062e768d0184b5bd4062b5ab5018ed6b54063f6295018ac48bae3ca030c015280c29c58a03c9014280c5e05f2031f815c80c2545b20315514c80c2c5dd2031db15480d48dc53b9c901afc4a2406550af1018e95ac4062a56d1018b35a4407fc02e101849ea8406107ac10184eea04062c6e64beff00c30057c0317ad6f00fe8053c030ca57700c5a955c030c816700c5bbd1c031ef97b00c21c56c031f4d6b00c76b52c030b3b7300c24ad4c0315ab6300c5b6d0c03507b04aa7e8061802ba018bd6b680740029a01846bba8061102aa018f40b28062dda8a018f8bbc80614aeb2018b1bb480639b292018f7cb880610e2a2018fd8b08063e9abc00c100c2fc5f80335b937136f00614e2dc018ed6a70063a76ec01859dab0062c56cc018495a30062ad6f4018a6dad0063db6d4018ad5a50062db6e401ec00a900619a2c40185f8a10062b12f8018f44ae00613123288ec00c555d300315957400c2f5550033dc76400dc67d100315917800c5595600309156800c269520030cd17000d83cc12a9a00194eeb0006147e8001863b9fffe3c3e5fff8e6c9bffecbfe4fff8b2f9dffe17aa57ff9e0b99ffe3e9a47ff8ed69effe3a765bff8b159affe2ad64bffaeff9cffe14a653ff9d1198ffe18f243ff853c9f7feaf06154eaeffc774cdbff0a3326ffccf94ebff28b52affc55f42bed65ff9fc2917fe3a7679ff8b15967fe2bf661feb4ffc300493ff0a7138ffc21c4a3ff68fd0fd8587fecdce41ff8fe292dfafdff0c712f7fc5c8cddff1dc3277fd037cedff1cd92b7fc55e4cdff457f237fc5e34f5ff084d2d7fc3134d5ff0ac7257fc7b9ce5ff08d7297fc5f3cc5ff0c6f217fc7f7cf9ff5f892e7fcaa14d9ff3581267fc74ace9ff1def2a7fc54acc9ff166b227fc2f6cf1ff1f4d2c7fd9b9cd1ff1dad247fc79fce1ff1fc5287fc74ecc1ff0bff207fc58acfeff14db2fbfc57ecdeff71bf27bfc2cd4eeff1e5f2bbfc29fcceff080d23bfc59fcf6ff1dff2dbfc57fcd6ff5d7f25bfc5eb4e6ff0a7d29bfc79f4c6ff1ded21bfc258cfaff1e2d20df575fe2b3e6d7f8aca935fe17aa757f843f955fe18fe657f84ff87bfa8aff17ad3cbfdbcfcb2ff5f3f34bfd19fc92ff0a0338bfc789ca2ff151730bfc5db482ff1ced3f3fdc8ecbcff161f373fc7cf49cff080d3b3fc7eecacff08df333fc74ac8e4d467f86009e9fe14e25a7fb93f9a9fe12a24a7f8aa898e7ae4ff0c01293fc7d34c4ff1dad213fc74ecf8ff0b3b2e3fc5cecd8ff162b263fc24ace8ff1d2b2a3fc28acc8ff156b223fc256cf0ff14db2c3fc7b6cd0ff1ddb243fc57ece0ff15ab283fc20ecc0ff0b7b203fc59acff7f1f5b2fdfc7eecdf7f6ebf27dfdcefcef7f4bbf2bdfc20f4cf7f09dd23dfd92fcf77f22492ddfc5e94d77f084121ef52efe8b164adeb9dfc2854a77f080d31dfd162c877f75bf3edfd9b9cbb7f1fc536dfc53e49b7f177922df5d6fe2f5a55bf8fb6996fe15da1f3ca2dfdc6fcf37f0a8f2cdfc313cd37f5c5f24dfc55f43eed71bf853e946fe3cfa61bfb3508c032837f17ad3f5fc2174bd7f1e7d1f445bafec3f64ebf84a39dafe101a56bf8f3e99afe2afa46bf8fa39eafe12c65abfacf89aafe145a3140a55fc786ce57f091b295fc58acc57f092b215fc55acf97f15fb2e5fc2cec5c016cbf8a7c932fe2ef274bf8f4b952feb8be0996b25fc3004897f17ad3c5fd7e24b17f2a85345fc77b4917f1d2b385fc3294a17f0aa5305fc7d6c3e2940bf864b9fcfe75fe1696af9fddcfc14e1) (ReplayFast.packedGroup 6 0xb8618bedb618790c29861859aba1862a3ea8618ab29295390c30cc34430c2cc5e0c3c4215830c2ec5a0c316834830c24e444d1e0618400a818618e2c0618f1aa01874082ffa1e520afe873b42dfa18eb0a7e8616c2efa18bb0abe862c0ecfa18a83a3e86170ef7a18623ade86184ed7a18513a5e862e0ee7a18e6ca9e86111ac7a1afc4a1e86550afba18e95aee862a56dba18fada6e86a3f6eba18f23aae871742cba1ca208249b17431dc379d0c55e56743569f69d0e2d0527430b4771d0c2f554743085161d0c774d07430a537ed0e85057b430a876ed0c9a5486559da1dcd0bb68639b2ada18653b368610ee8da18f9bbd686166eb5a18f83b56863e2e95a18fdbb9686111aa5a1c790b1686ba1285a1afc4be68653ba0c76dcd0c3005b343e1a14cd0c5c05d3430a8154d0c22359343f1a144d0d87ec128df1a18ac8ac686142ad1a18ab0a4686530a0aaaf0d0c3005434317ad60d0ed28503430aa57f50c5a957d4315ed6f50c259d3d431f4f7750c31bd5d4314ef6750c73bd1d430c817b50c26056d431f6d6b50c2bb52d431f377350d5e254d4315916350c75750d43eca17d50dfa7d75432a856d50c74ad35430aab7550c558555430a156550c24f5154316ef7950c55e5654392a16950c55f42aed92a190cab8a8658aaa2a18529b0a86176682a1bda9bf2863c32bca19adcb728616129ca185de9dc6bd94315915650c26359943158d4650c5585e943ba410f9e6d28614e2d4a1f050a52862ff2e4a18ffca92862f2ec4a18be7a12862e5ef8a18f97ae286166ed8a18446a62871142e8a1f580aa286195ec8a18abc99cfb1143d0a17850c55e56143733f3a0c74286195e90a18f7c8c113c143f7215050c329d814308774050c7c5dfe431fb75f90c2235be435f894f90e3c85de430c775790c7be59e4329dd141263c863b8640defb90c31c56e4317236b90ea4852e431f8d7390c31354e431ee76390c235d0e4317df7d90c7f7d76431e716d90c55c53643088d7590d7e2556432a856590c74ad1643152b7990c7d6d664351fb6990c77bd2643c3212e8478c8617aaa3218588b548386431d5d4190ca775fa430a3f5e90e2d05ba4315794e90c567dda43a1415690c2f559a430c0f4690c2c45ea43d5215a90c55f411edd521b98da5486dbcae5218529a94861566c5218ee9a14863c16f9218bc9ae48610a2d9218baaa648613c2e92185b28b00352430c016490c29c512438a217890c5e05624309516890c5545224309177090c545d42431f016090c5a050243088d7f10d74257c43ea216f10c2c5d3c4315797710f98855c430bb16710c53e51c4317797b10c569d6c430ba76b10d717d2c43157d0b53798862b22a6218635b18863cd686218b15be8862e56ba21865db68862d569a219ac085583d4431ef95510ca7759443523705d8628862f5af221e3e0ac88613dad2218ffea48861406e2218b01a88862edac2218e76a0886111afc21d810af08614bedc21c210a70878842ec218bdfab0862af2cc21ca10a308699bef421a2afad08629f2d4218bbc9857b28430a717210c2eed4843d8210fdd710863df21522c210c29c5f0431cfb5c10c5bedb043162b4c10c74add043156b5410c5ced904315ad4410c76b5e043092d175c6c0875f82d0218eaea40870042e0218bdfa80863df2c0219cc28548b00431dc37fe0c55e57f839fc16fe0dc8ec2c3d9fc1850abbf06bcfe78ded7e0edf046d1dcfc185eaa3f06782ef7c1b2a898a336f8397c16be0e9f044b0997c18f7cb9f062f7ea7c1b3c69e57b8f830c0143e0c5eb5f7839a415de0c2235b7835f894de0caa15d7831d2b55e0c54ad97830aab45e0c59ade783099b59e0c7d6da7830bdb49e0c30edc7831e3b51e0c5ded87839ec141e0c2855fb8351fb5ee0c2b25bb8316c94ee0c7b25db83083756e0d74259b83093d46e0c58ddeb8315795ae0e5705ab83157d205f657061732e5c1e2e0a97062afa0c96e2e0cb1550b8337957ce0c294d738333e56ce0c2ecd33831e1974e0db2fd5383276564e0c2ef513831e7d78e0ddc6d6383096368e0c2f8d23830a4570e0d50ad43830b5960e0c7a150383151b7f60c265d7d83162b6f60cbb942f719ec1c320bbb06ba12aec194eeb3b0716828ec1f360bdb06143eb6c18f0fb5b062af296c191429ed4bcd83c4c15360c2efd8d830c5f4360c2f55f583241b5d60c7d7db5831f4d4d60c76b5d5831d3b5560c2ced9583162b4560c24ade583156b5960c57eda58314eb4960c3005c5830a715160c5eb585830a7d4160c79f5f9831ded5e60c258db9835d214e60c2175d9830c5d5660c28b5998317c54660c5915e98315f55a60c2fc5a98308b14a60c7885c9831d095260c5f841881c4c1c060a13063d62f8c18b58ae30629f2d8c19142a63062f5ae8c1853eaa3063cfac8c18ef6a230612c6f0c18bc1ac30610bad0c1862ea43063e9ae0c1843aa8306166ac0c18516857d30183c3417fa0e2d057e83165f6fa0c2f553e833c1777a0e85055e831d0f67a0c8a151e8317ad7ba0c29f56e831e7d6ba0c55f52e831ded73a0c258d4e8315f763a0c29750e83519f7da0c7b1576830a796da0de17d3683154f75a0c537d56830b3165a0c21146e918b419fc2bcd063a76b3418b15b4d063b5693418f6db8d062bf6a341e720ad5038683157941a0e8505fa83e9415ea0cfe15ba831d3b4ea0c58adda831dab56a0c7b6d9a8315fb5aa06350612c6f5418f168fa236a8317ad6aa0c56452a830a7d72a0c79f54a834b7f62a0c77b50a8309637ca0c744d72830c5d6ca0c591532832a611be87a5062afaa941a1cfb250617aa89419e0bbc506a2a2b141bc04b450614ee91418529b8506162273d8d0a0c5eb582831f4d40a0c76b5fc831d3b5f20c58adbc830c1b4f20c546ddc8315fb5720f1904f635ce418bd6a39068756f6419fc2ad9063a76d6418b15a5906f636e641860da99062bf6c641852e8b0830c830c017d20c5645d481ba41843db690611561eaacd20c7574af11ea418440aa9063d021560e520c2eb51483)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb4fc8c7daddf230b3557c8f36459f231de947c8c2fa5ef231ea95bc8e6e45af230b934bc8c314dcf23095353c8c5e4d8f230a5343c8c554df72308cb5dc8c572db7230c4b329b66e462ffeeb91cec8aae461716cb918bc9a2e461196f3918511ace461846d391a9dba4e461206e3918fc1a8e463c9ec3918446a0e463e9afd91aac7af64610eadd918458821e33b2317ff76c8cd40d5b23959104877364613668d9190debd6463ca6b5918b21b56462d960c22cac8c29c5cb2317ff52c8c77a58b230be942c8dd57df32309c95cc8cab0db32316f74cc8c263dd323df1154c8c2fc59323092d44c8c2a45e3231f8958c8e7c45a3236db714186464614e2e1918bffa86463ffec19185f1a06463e26fe918621afa467052de91be95a7a46eeb6ee918611aba461196ce918665a3a461596f6918b65ada462f26d6918429a5a4614a6e6918f29a9a461726c6918b69a1a461066fa9184b9aea461916da9185c5a6a463a96ea918fe5aaa462e66ca918e79a2a461366f291edb0aca463baad291f488a4a46184ae2918f12a8a462a4ac2918e92a0a47b622fc91e788af2462b7edc918413a7246142eec918a97ab24617becc91845fa32462a7ef491864fad2462f6ed491842fa52463d26e4918ef4a924617d2c49184b1a1246eabef8919a81ae2465586d8918afda62463bf6e8918ffdaa2462deec891d670a2246121ef09184c7ac2462c56d0918495a42461156e0918f27a824611d6c0918575a02463ed6ff11cf88afc4617e2df118b668cc933e23092d7788c2a455e231e310fc473c463ffe8f118ec9bdc46127eb711859fb5c46138e97118ef3b9c4615aea7118417b1c463cde8711856fbec462e3ebb118efe91ef3b6231fff4d88f0c45d6231d935588c24fd96230b3f4588c271de6231de75988c2b5da623082f4988c79bdc6230adf5188db28c2e3dc3118bffa0c462b7efd118413af446142edd1185eba74462a5eed118fb7ab44617becd11845fa34462a7ef5118f49ad44612c6d5118afda544617f6e5118ffda94462c56c5118e95a14461156f9118635ae4462a56d9118fb5a64466752558ef488c29c5522317ff6488f3f851223e1117888c77c56223082f6888c78bd2223c0110a97784462ffea1118fffb04476c228111858fbf8462e3ebe11844fb7846193e9e118b4fbb8463a8eae118bb3b38463cae8e1184d7bd8466ec60cb6db08c2005ac2317ff4b08e0045cc23fc115308c24fd8c23153f4308c2cfdf4231de75d08c2b5db4231e6f4d08c2b7dd42347bd5508c56dd94237f854508cc035e4231de95908c2fa5a42364a54908c2fb5c423755f5108cab0d842317654108cb40c3c51fc118bffaf0466b32dc11d808a70462b7eec118bffab0476022cc1185efa30462f6ef4118ef4ad04617d2d4118ea4a5046eabee4119a81a90465586c4118b7ba104759c2f8118487ae046131ed8118f27a60462f0ae811a9c4aa0463f36c8118b15a20462bf6f0118bbe8258b6023c0116808c26dd20231de97008c2fa54023755f173c700463a929e60c008c29c5ffc317ff5ff0c57c5bfc309c74ff0c5f1ddfc3082757f0c7525c0c1cfe18538a3f862ffef7e18fffadf8737c2d7e1c1f0a5f8613e2e7e18af8a9f863a8ec7e184e3a1f862f8efbe18413aef863c4edbe1b81585d1b37c317ff75f0c7ffd57c3096765f0c7d3d17c309af79f0c29bd67c31e6f69f0c2dbd27c31f6f71f0c73bd47c3088d61f0c7524b1bd83e1857cbf7861802bde18538b77862ffe9de18fffbb78733c2ade18bc0b378612a28de18aa8bd7862de2b5e18f78b57862ece95e18ef3b9786102ea5e1850bb17862a2e85e18446be786af12b9e18ea4b678794423d00ccf0c5ffdd3c31fff54f0e878593c3093f44f0c54fde3c30b3f58f0c2b5da3c3082f48f0c2b7dc3c372a30b8f687862ffec1e18fffa07876dc2fee18bcbafb862d9edee18f17a7b862a5eeee18f97abb86e832cee18446a3b867a02f6e18ea4aac036dc317ff6b70c7ffd2dc3fae17370c2c7d4dc3089f6370c327d0dc3169f6bb07eb8721c2bae1c970b6b86e8329ae19accbab8614e2aae1b1f9b2b86111a8ae18526bcb862c9ab2e18a6bb4b86fee60aacc970c5ffdc5c30bd75170c2f7d85c308bf4170c217df9c31d495e70c2235b9c33f854e70caa15d9c3ef610e9d6b38618e2cce184c2a3386178af4e1c270ad38616e2d4e1b8a1a53861012e4e1856ca93862f22c4e19a1482ae309c30bad7c70c5ffd71c317cd6c70c20c531c31e137470c2dd551c30b9d0afe7238615be88e18b8fbc386fe26b0e1a3deb43864ed23d00c870c5eb5c1c309ed5070c298d81c31d494070c2235fec31f4d5fb0c76b5bec31d3b4fb0c5ceddec3162b57b0c74ad9ec30a2b47b0c55adeec3166b5bb0ccea4cb1dd7618f2b8bef32ec31fff73b0f1d854ec30b1f17de71d8614e28761b1f9bed862c9abb61b5b98767bb6c316514db0df35414a1eb618bffaad86142ecb6185eba2d862a7ef3618487acd862deed3618f27a4d86131ee3618ea4a8d863cd2c3618494a0d86a712fd618fcdaf58618b6dd618b15a75863a56ed618515ab5863fd6cd6199d485fa31ac308017ab0c5ffd6ac30bd56ab0c55952ac3757372b0cdc654ac30b5d62b0c2e2d0ac3178b7cb0c7e2d72c30c4b6cb0c5e4d32c3085374b0c294d52c3155364b0c27cd12c3160b78b0c2d2d62c3080b68b0c254d22c31e1570b0d21c542c315a560b0c740502c309117f30c5d557cc31f556f30c773413f99e618fffbb987c0c2ae618e8fb39863e3e8e61854fbd9862d3eb6618aa3b59863a8e96618bb3b99863caea6618b67b1986135e8661865bbe98639b2ba618446b69863ffe9a61979eba9863baaaa61849ab2986186a8a618f77bc986123eb2619e0bb49867b8e92619821b89864676a261909db09863d3e8261863cbf18614f2bc618f3cb71863f1e9c618447bb18656ceac6194eeb318619768c618b5dbd1863d76b4618b15b51863a5694618b95b918618d6a4618fcdb11863fb684618e7dbe18617f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b1962aa4ec66f2ae3b1a30da8ec614a6c3b199f2a0ec6131efdb18f69af6c61706ddb18b3aa76c62ba2edb18ee8ab6c617e2cdb18620a36c61612f5b18ee099d6b6b630c016ad8c29c52b6317ad72d8c56454b632ad162d8c77b50b63085d7cd8c5795736315f56cd8c575533631e8920e97a6c615825a1ad4d8c752593630af944d8cfe15e363c0b115426c6c63a4ad1b18549a46c63d26e1b184b1a86c62bf6c1b18b15a06c63a76feb18fa685ab37d631fff6f58e3c453d631fff7758faac55d63093f6758c2cfd1d6309c77b58c779d6d630ad76b58c20bd2d631e6f7358c2b7d4d63171f6358c2e7d0d6347bd7d58c20d575638d316d58c56dd35637f8528097aac614e2aab18bd6b2ac63ffe8ab1ea58bcac6149ab2b18b26b4ac6129a92b18a6bb8ac614dea2b18aefb0ac6187e82b1858fbf2c612bebcb18ecfb72c63c6a9cb18486bb2c6155aacb18e9db32c62c568cb18f6dbd2c61976b4b193de89683a96317ad4a58c7ffdc963cf315258c7bb5896309ed4258c318df16316635c58c789db16315174c58c5a7dd16308df5458c297d91631e354458c30b5e163c0115858c2435a1631d494858c2be5c16315ad5058d1c9d81631d3b4058c74adfe63162b5f98c54adbe63166b4f98c55adde6333a934ff6bcc62c561fdae798ec4c5f9a18f31856dbdcc674325a92db98c203dae63475b0fbb65cc6175ae73185c9a9cc618a6c73184a9a1cc62f26fb318529aecc62aa6db318559a6cc61196eb318ae5aacc61896cb318ef4a2cc65c32f3318611accc61446d3318fcea4cc6f7121d6cf198c2eb546630bd56198cf05d06633dc77e98d61457a630b156e98c75b53a6342557698c24755a630b936698de24c18a58d318fffbd4c6127eb53184e3b54c63bce9531856bb94c6105ea5318f37b23838a630a714298c7ffdf263b1315c98c5935b26314d74c98c29bdd26315df5498c73c592630b1f4498c767de2631e351e046c4c61802d1318538a44c63ffee131db18a84c62f02c1318fc0a04c62de2fe318bb3af8c6102ede318473a78c639ceee318f1aab8c6111ace318616a38c63e9af631e97095e236c630c016b18c5eb52c63a4317318c78d54c6335996318e28c50c630aa57d18c5a95746316476d18c3205346317af7518c76bd54630c2d6518c7d34c9e58a318538bc8c6111ab231c118b48c62f2e92318a78b88c63b9ea23184e7b08c6185a3c08c118c3005f86317ad5e18d5e25b86363f34e18c30f5d86315dd5618c760598631f474618c5d1de8631ded5a18c30b5a8631f4d4a18c32edc86327090556690c63ffec431844fa10c63a8ef8318f2bae0c62d9ed83184d7a60c62a3ee831848faa0c6121ac831861a8bcf310630af95cf07c0c61802b0318538b40c62ffe90318fffb80c63ceaa031fe28b00c6a3ea803196c7bff47d7a2bfd18bc0b7f463f029fd184a8bbf462aa2afd18b78b3f463de28fd18bb3bdf463bceb7d1840bb5f46142e97d18a8bb9f4611cea7d1841ab1f463b2687d18ea4bef47c0c2bbd18446b6f4615f29bd1ecf092f2bd7a317ff55e8c7ffd97a3bdd145e8c7d3de7a309af59e8c29bda7a31e6f49e8c2dbdc7a31f6f51e8c73bd87a31daf41e8c20d5fba31d9351f06f7461002ddd18bffa77463ffeedd1c8e8ab746127ecdd18a9fa3746167ef5d184e3ad74615aed5d18417a574615bee5d18b8fa9746173ec5d1841aa1746e546f9d18adbae747b4a2d9d1bfc2a67472322e9d1b252aa74702a2c9d18bb2a27462c86f1d18ef4ac74617d2d1d1bbad95c2323a30a7170e8c5ffd43a31fff60e8f5b4503a31df17f68c5e5d7da316cf6f68c78bd3da3152f7768c7cbd5da31e356768c764d1da31d497b68f81856da30af937b975b473ea296d18ec9b9b4739a2a6d1de68b1b47b4a286d1c8c8beb4702a2bad18ef4b6b4617d29ad1baafbab4785a2aad1f968b2b4618c68ad18531b0043e5a31fff5968e8b45a5a30b1f4968c227dc5a31e571bb168b465cf2fcd0e168c7ffd05a380110ea37f3466b32c010de68c2eddb9a309b760086734614e2ecd18fffab347c9a2ccd18af8a33463a8ef4d18be3ad3463c4ed4d18ba3a53463c6a572af268c2be549a31fff6268ee34509a3169f7c68c78d521c1b8d18fffb634711a298d1f068ba3463caea8d18aebb23463c6a63f2c468c7ffde1a315df5868c2c7da1a31e354868fab84e831e0d18fffa83477ea2c0d1844fa0346123eff51861a8bef37ea31e356fa8cd664c7e59f518bffbbd463ffeaf518adfb3d46104e8f5185ebbdd4617beb751845fb5d46193e9751842fb9d4766a2a7518feab1d462f6e87518ea4bed4615f2bb51f9a8b6d46111a9b519542bad463a56ab518a95b2d462cd68b5199d499b9be6a30a937a886cd461002d3518b91a4d47b4a2e351c8c8a8d47a8a2c351c0a8a0d463bd2fd5185f4af546eabedd51e0a8a75461716ed518bc5ab5463f16cd518bc9a354610a6f5518529ad54613a6d5518599a554629e6e5518465a95461166c5518ae5a15465c32f95185d1ae546a76ed9518611a65469656e9518511aa5462c86c9518581a25463ec6f1518f14ac546178ad1518500a45462c82e1518b34a854610b21790e0a8c75257ca181518559bf946c712cd90df28c2eb5bca317ff4f28c77a5dca30be95728cd40d9ca3755f4728cab0deca3090f5b28c5bddaca3098f4b28c53e5cca315055328ea9458ca317854328c793df4a347895d28db1243ad9da5199f2a6946e342ea518b219a49354a30b256528c7e6d14a3085b7928c58ad64a3092b6928c28ad24a3156b7128c73ad44a30b1b6128c53ad04a30c9b4ec87f1461726bc518629b714612a69c518bc9bb14614a6ac518aa9b314611968c518ae5bd1461896b451970c994dba8a317134a28c3095c8a31e255228c549588a31d254228c2a4df0a31e935c28c258db0a315fb4c28c77edd0a30bfb5428c7fed90a3162b4428c24ade0a31d2b5828c22ada0a30c6b4828c23adc0a3089b5028c7f6d80a30aeb4028c7a6dff23152b5fc8c5c6dbf23) (ReplayFast.packedGroup 6 0xa18985f7b0627bd128189f244bfa2639b2be89e3b0826dbbd133fa1111c67a277912ee898f17aba263e5ece898446a3a277512f6898667ada26a032d689f344a5a262dd2fcd0f344c2cdd4d13fa896344c75750d130af93a0c7ea27e062c530dd44c2855b51350194d44f4a25d51340df5544fca2595131d5d4544e7dc44331f289cb98aca275fe26018e944c74f4c5d1928996ecb8a263a76a2898b9db0a262c5682898e95bf2261976f8f0de44c5eb5b913f8894e44c318dd9131ced5644e922599132e8f4644e5225e9130a155a44d7ea5a9131d3d6008652262c3ee489f818baac349131d5d6244c2235091391f10bfe7e226111ac088dc44c207db113f0316e78662262ffee889849faa2262a7ec889859fa2226105ef089856fac2269006d0898efea1423211317ff7044c7f55411308350a9f702262ffe8089d378bfc266b32bf09ca84b7c262a4a9f098e92bbc27ea12af098ec9b3c2615268f098f49bdc262ebeb70984b1b5c262bf6970985fdb9c263ff6a7098b15b1c263a5687098455bec2618d6bb0985adb6c263fb69b098a95bac2617b6ab098b5db2c263ed68b09859abcc270612b309f104b4c26183e9309f684b8c262ffea309856eb0c26464e17b6c184c7575fa13ed095e84c3005ba137aa34e84ed824ab1ded098bffab42797e2cd098e6ca34276ec217b6fa84c5ffd6a13153f6a84c77f5121195098bffb9427a212a5098a9fb142712128509cc84be4262d76b9098e95b642617f67f12cc84cf405d21335815484c56dd92131cd96d58624268f7af1098a6cac42639b28af0e884c5ffd22135f897084fcfc54213175f6084e582502131cd97f04fb8242f6dbe09fc78b78263a569e0985b5916c3dc131d495704c2be5b6a1ce098600a38266f72f609b373ad8262da22f74eb04d925c2f599609ee04b98263a92a6098bffb1826550a86099fc2be8263a56ba098a95b68263eb69a0985edba8261876aa09859ab2827c4128a09860fbc82797e2b209856eb48262f6e9209857c8eb63c4130c015104d3b5d841324af4104c5e95f8131f415e04dc9b42e29dc098bd6a70262ffeec098eaeab027f8a2cc09e5f8a3026142af4098ea4ad0267f0ad4098e9da50262c56e4098afda90270812c409b24b85edb081317ff7c04ebfc5701316f76c04f00253013090f7404c5df5501309636404c2f8d101381517804c2fa560131de96804df24d201335037004ccf95401338310fc5700262efa80098bd6bffc612c6bff18522b7fc71a829ff1842ebbfc616fa1decd7f8c20059fe30c7147f8c5ffdefe31fff5bf8cb155afe337954bf8c294dcfe333e553f8c774d8fe3150b43f8c5f55f7e30a515df8c5945b7e309e14df8c5785d7e31d0155f8c584416e1cbf18bffa2fc7e0620c1ef9f8d9ecd67e316e969f8c736527e3f5f171f8d742547e3404961f8c757507e3cdf17ef8dcf457be3f9f16ef8c55ad3be317a376f8d4fcd5be3162b3ab5737c79c828df18abea27c3ebe31e2d5af8d7425abe31d5d4af8cd605cbe3973152f8fe7c58be3e9f142f8e47457d61f9f1b9e8ae7c63ed6d9f18455a67c63ff62d40f4f8f390553e30bf764f8d1d6cd9bd89f1db98bc7c7e062b1f18ebbb47c68eb60bf6c8f8c29c5c3e3167b50f8c55ed83e3cef140f8c58adfde3172b5f78c24b5bde3156b4f78c7ceddde30bf15778dcf447a71cef18b3da3bc62af6f6f18b15adbc62e56d6f18ab5a5bc63e76e6f1b9e8856b34de31e756378fcbc50de314d97d78c736575e335996d78c5ffd35e38af17578c54fd55e317b76578c30b549e18af1ea7895e03e5e317ff5978ef3c5a5e30c2d4978c24fdc5e3153f5178d1ef585e31d5d4178e79c5f9e3f1711ac06f3c66b329cf0ee78f69c4103d9cf1d478bb3c62dd2acf1ca78b33c7a9e28cf1a3debd3c63abab4f18e9ea79c3a9e31d9333d9653c62ffee4f18a9fa93c76362a9b0e278c2dad09e373d123937e3c62a56b8f18fadb63c678c24ed6cc78c5ffdd1e3da71060f6a3c62ffec8f1fcb8a23c62a7ef0f18bdbac3c7aee2d0f1c7b8a43c629cae0f1c078a83c61526c0f18f49905c301e3bf717fb8d39c45509bf71b9e8b7dc6bce2156acfb8c7e2ddee30a5357b8c28cd9ee333e524d463dc62ffef771860faddc615bada70ebb8cab452ee3b1b173b8c5eb54ee35f8963b8c77b50ee315e57db8c217576e39b716db8c8944e7a19b718600badc614e2ab719fc2b2dc6550a8b718e9dbcdc61676b3718e95b4dc62c5693718495b8dc62a56a3718f1db0dc63b5683718ab5bf5c63db6bd718afdb75c6100e9d718a75bb5c62beaad718aeab35c63d128d718e90bd5c63e9ab57185f8b55c6188295719968b95c613a2a5718bf0b15c612c685718af187423f2e317ad5cb8c29f5b2e3be714cb8c7575d2e3e17154b8c56dd92e37f8544b8c77b5e2e316bb58b8c74ada2e30bfb48b8d29e4fe25e1718ec9a85c6cf66c171afc4a05c66b02fe718abe9756b7ce347bd6f38c764cba119e71ed3885fbbdce317ff5738c7ffd9ce30aa14738d5c7dece3093f5b38c54fdace30b3f4b38c271dcce31de75338c2b5d8ce3082f4338c79bdf4e30adf5d38d2c0c2e3dda718bd6a69c62ffeea718fffaa9c7c662ca71df58a29c62b7ef2718413ac9c6142ed27185eba49c62a5ee2718fb7a89c617bec271845fa09c62a7efc71864faf1c62ebedc71842fa71c63faaec718616ab1c6121acc71d8d8a31c6bf12f471d4d8ad1c62f6ed471fc38a51c788e2e471845ea91c616da0cbce238c2eed08e37c314a107e1c62f5ab8718bffb61c63e9a98718556ba1c63a76a871859db21c62c5688718495bc1c61456b0718ab5b41c62b7690718afdb81c61076a071cdd8b01c63bda80718acebfec62bcabfb1e7d8b7ec62dee9fb1f808bbec617c6afb18561997639f6317ff47d8d1d6def63782b5bd8da0adaf6323bd4bd8c243dcf631f8353d8dd2158f63155d43d8c2fa5f7631f695dd8c86f5b76359d90f2766ec61802ebb18538aaec62ffecbb18632a2ec616faf3b18b7bacec68eb6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98f4954e72a5c5538d615154c220d8553175f4154c74d5f953f7295e54c2d45b95370890f5a672a62ffeeca98a9aab2a63e9acca98f56a32a62b9af4a9c054ad2a62acad4a984a1855d3295308017254c5c8d495315d96254c24a5095315057c54c2b65715331596c54c2c9531530a457454c258d515315636454c2e8d11530a437854c2ae5615316b96854c7f0418d190a98bffb82a73b12a0a98ae2b02a6eae680a98bafbfca7ee52bf298538b7ca63e9a9f299345bbca619a2af298f56b3ca62a568f298b168a17bee530a715b94c2ec5ae5308714b94c24c5ce5333a95394c28ad8e53152b4394c58adf6531d2b5d94c23adb6530b6b4d94c2fc5d65317055594c5b347a81cb298635a2ca63cd6f3298b15acca62e56d3298515a4ca61036e32999d4a8ca61432c329e1c4830630653673b7e94d7e257a53d6095f04774a63ffe9d29dbe4bb4a6163ead29844fb34a62d3e8d298ea3bd4a62eceb5298f2bb54a62d9e952984d7b94a6123ea529ca14b14a63aba8529da14be4a6142ab92985eab64a616ba9929846eba4a66e32a9299f52b24a6171689298bc5bc4a63f16b1299e0bb44a62f2691298429b84a614a6a129846cb04a629b2812984e2bf8a62b8abe298462b78a613a69e298499bb8a62de6ae2984f9b38a613168e298b05bd8a61696b6298519b58a6101696298bfbb98a616eea629a438b18a6111a86298400be8a618e2ba298b91b68a62ffe9a298fffba8a63a92aa29857cb28a724128a299b73bc8a62a3eb229c6b0b48a62aca92298f0ab88a6174aa2298aa0b08a63c8282298fc8bf0a63a22bc2985b8b70a614129c298aa6bb0a63a9aac298f56b30a63e468c298ae6bd0a613fa0b54da14c7ffda85325fd0f77650a63ffee429e214a90a64b061eeee214c7ffd08530a157c14edb2570530bd56c14c2365305314d97414c7365505315c56414c5fdd10530b777814c32dd605375736814c547d2053090d7014c752540530af96014cdb9d00533d017fe4c32ed7f9316bb6fe4c26ed3f93162b77e4c74ad5f9308ab67e4c31ad1f930b6b7be4c7cadde61b7c98f1ab5f27c99297c9d0e4b9f262dd2a7c99accb1f262f5a87c9f1e4bef263ddabbc984f6b6f2614c69bc98b31baf263c4eabc98a8bb2f2639da8bc9e9e4bcf26142ab3c98e9eac323a793161f49e4cba3d6d91e3c98600a8f2614e2c3c9fae4a0f262f02fdc98fc0af72612a2ddc98ea8a77262de2edc98f78ab7271092cdc9cd64a37279092b6c8fae4e97256b93e5c96ae4c2fbd2b93a7495b64797263a7adf48d2e4ee7258b931d3d42e4d5e25f3931f8750646e727d392d9c9db64a672629b2d1c8f4e4c251d53930ccf64e4c295d139316af78e4d2f2d63934e736a7874726a03291c9909cb8727a54263f2d0e4f9b2583930a1540e4f5b25fd93b6c95f64c7365bd9308774f64c7cdddd931f075764c2cdd9d9309b74764c329ded9363736a786db27e062da70eb64c2edd2d931cd95c4479b274592a6c99accb1b27359286c9e008beb2617debac98ea4b6b26131a50a6cd64c3005d5930a715564c5e0595931f814564c2545e5931d515964c5bc5a5931ef14964e21243acde2c98e8885e43459317ad6164c280d05931e037e64c298d799316636e64c789d399315177664c587d59931f4d6664c5c3519932f997a64c5e95699373d16a64c5ed52993af310ab5793262f5aa4c98eaeb1327c19284c98f76be32613dab8c98531b63262cc698c98f13ba3262a2ea8c98e76b232614be88c9e864bc3262c3eb0c9974797ea3a19337194864cba3c782de0c9c344b1d23419317976064c7d3d019374197fa4c24957e93170d494477d2614e29f498526bbd262c9aaf498b63b3d2613ce8f498a6bbdd2614deb749ba0cb5d26124a974984d6b9d262e1ae288d3a4c536442f1c749c5a4a1d264472fb49d5a4aed27d692db49856ea6d26199e5788f5a4c2cdcaf11ab49840fb2d2615ba0bb6c5a4c2855e693359959a4e4d25a693dd4904db64d274692e3498fa7967234693578961a4c7e1d06930c677ea4c5e5d7a93170d28747752639b29d4990ccbb5263f16ad498529b352614668d4999f2971a3ea930c015aa4c29c5aa9317ff4aa4c7ffdca93155552a4ed9258a931d8142a4c2e05f29314e15ca4c2b85b29309f14ca4c57c5d2931d4754a4c271d929317c744a4c209de2931e2758a4e4225a2931d9348a4eb925c2931f0750a4c73658293fe4940a4c2b759511fe49cb98af927dc92de49850aa79275fe22138f724f9224128dae49fb24b39262bba8e498e9e9a42bec931e7d12d76d9262ffed6498fffa5927b892e649858fa99262e3ec649844fa1926193efa498b4fae9262eceda498f2ba69262d9eea4984d7aa926186aca498ec9a29265e7af2498b86ac9263ffed2498f77a49278492e2499f52a892615f2b8d0e124c7ffd0493e4897e24c736578939761065b7712618029c498538bb1262ffeac49c844b3127c0928c498bc0bd1263f02b44984a8b51263aa294498b78b91263de2a4498ef3b1126102e8449850bbe1262a2eb8498ec9b6127109298498eb3ba1273482a849f244b212629b29620c424c5c35e09324af5824d7425a0931fdb4824cdfd46b01e0498600a81262f5ac0498bffa0127cf12ff898552afe262d4adf898fa7a7e2614deef898f37abe2616decf898fb7a3e2639def7898ec9ade26111ad789ac6fa5e265b8273d0f3c4c5ffd4f13f38963c4c5e5d0f1314d77dc4c2b5d771315d76dc4c2f5d37130c3775c4c764d1711ab89ea78b2e262dd2c010c5c4dffcd8021f3898bfface273112d389f6c4a4e262b7ee3898a97a8e2617bef888e1c4c3005071317ad7ec4c74a57b1315296ec4cb3ec3bd99d89e5f8a63c3db130a7156c4c764d9b139e8946c4c2935eb13164d5ac4c2535ab131e634ac4c577dcb130c3f52c4c73c58b13a18942c4c2855f31391895cc4c55f5b31314f74cc4f2625d31309b754c4c74f498b1c989d7f8a26268eb6f189cb98ac626141ed1898eae90fa323131cd970c4dadcc136d) (ReplayFast.packedGroup 6 0x16db624cc20ed0933ff197c4cc26dd71331cd96c4cfc26531330bef744cc55f5513317a5644cc92bd1133e9b104aa7c2662f5ab0998406b426612be9099853eb82663bdaa09993deb02663b3e8099b3c68b9e3fe333d0143446fc661802df198538a7c663ffeef19c38cabc662f02cf198fc0a3c6612a2f7198aa8adc662de2d7198bb3a5c662a2ee7198f1aa9c678022c719c41899dc30e330c017d8cc7ffd7633f3196d8cc210536330b07758cc5e5d56331e57658cc30dd16331e3555c47cc661802b3198538b4c663ffe9319f68cb8c661702a31984f8b0c663a8e83198f13bf4663c6abd19c008b74662dd29d19c770995c3da331fff568cfa4659a331f4f468cc5b3dea331f2f5a8cc78d5aa33c0114a8ce6465ca330ccf528cc20358a331dcf428cc7525f2330af95c8cf1065b2333d012a0c664663a7a6ce8f48cc3005523317ad648cc7ffd1233f219788cc329562330aa5688cc5a9522331ea5708cc26bd42331cef608cc3205023309817f0cc7db57c330aed6f0cc78d53c335f89770cfe8655c3316af670ce18651c331f377b0cc73656c331d496b0ccaa152c33c619730cc74ad4c331f5b2084718674d4264bec30ccc104cee1fa198406ae8662f5eda19e278a68663a92ea198fa6aa8663a56ca19eb00a286618761fb4f90cc7ffd6433e819690cc5a7d24332f3d710cc775544330935610cc30d504331eef7e0cc247d7833080d6e0cc547d3833c011760cc752558330af9660cf106518333d017a0cce95d68331fff6a0cc2365283314d9720cc5fdd483336e705bb710661976841984ddbe0662c56b8198455b606618d698198f9589a2bd0331e35540cf0045903316e9440cf53c5e0330af948706c0662ad6d0198fb5a40662c56e0198455a80663a76c0198ffda0066155affe985168b5037fd317ff6ff4c7ffd3fd31d6177f4c581d5fd3150767f4c2e1d1fd30c477bf4c551d6fd30cc76bf4c7b1d2fd31dc773f4c7f1d4fd30a2763f4c764d0fd31e357df4d7e2577d3c0116df4cf40537d3157d75f4da0c557d31e7d65f4d464517d3159d79f4d876567d30af93bcc74fa62ffe93e98fffb8fa7a5d2a3e98eb0b0fa62c0e83e98a83bf7a6170ebde98623b77a62a8e9de98663bb7a63d8eade98ee3b37a63f8e8de98513bd7a6d53eb5e98ec9b57a63c6a95e9cf74b97a63c8ea5e9ecf4b17a62e0e85e98446be7a6bf12b9e99e80978c3b3d30bad4cf4c5ba5d3d31cd954f4c2b7593d396e944f4cf1a5e3d309d358f4c774da3d37d2b48f4c5e4dc3d30a5350f4c2e2d83d31ecb40f4c7acdfdd30acb5f74cb865bdd3b3310ef467ba62e1aeee9c194abba62e0ecee98e6ca3ba62afaf6e98443adba7cdd2d6e99e34a5ba610929e60f374c2eb54dd309d36374c774d0dd317937d74c294d75d30b8b6d74c7b2d35d31eb37574c2b2d55d32b156574c866515d32e197974c77a565d31f9d061174ba62ffe92e98fffb8ba7dce2a2e9faa4b0ba709d282e9849fbf3a62a7ebce9859fb73a6138e9ce98ef3bb3a615aeace98417b33a63cde8ce9856fbd3a62e3eb4e985cfb53a749d294e9fe78b93a6bf2a6f3cd274c5fbd89d367e362d4613a62ffef8e98fffae3a722d2d8e98b89a63a62a4ae8e98e92aa3a63b26c8e98549a23a63d26f0e98adfac3a6104ed0e9850ba43a617aee0e98a97a83a63edec0e985efa03a6117eff69864fafda610bedf6984b1a7da62bf6ef6985fdabda62ff6cf698ffda3da62c56f7698e95adda62e56d7698455a5da618d6e76985ada9da615b6c7698e9da1da618f6fb698a95aeda62d76db698e6da6da63ed6eb698acaaada7fad2cb69860fa2da7e4d2f36985eaacda639b2d3698bdba4da6111ae3699193a8da63abac369bab9a0da7de62175efeb4d9ced7ad3088d4eb4775a7ac12f8f0ceb4c3005dad30a7156b4c5eb59ad317ff46b4c7d35ead317a55ab4c5ab5aad309554ab4f25a5cad30b7d52b4c20458ad31fe142b4c77b5f2d30bf15cb4c3105b2d309e54cb4c58b5d2d3171554b4e0c242ebdc9698600a25a63efaf1699568ac5a69daed169ad52955a322d317ff70b4c7ffd42d3dd2960b4c56fd02d308277f34c285d7cd30bd76f34c54bd3cd31f6f7734c2f7d5cd308bf6734c327d1cd3085f7b34e3ea56cd317b76b34c73652cd31d497334fc9a54cd3673b6334c5c350cd3d2697d34e3cc574d316f76d34cde5534d333e57534e41a554d315956534c7d3514d324f50a6d7c9a62ffeb269e2d48307ba4d3673b4934d7e25c4d32a855134c74ad84d3152b4134c7d6df8d30c015e34c29c5b8d317ad4e34c7d35d8d317a55634c76b598d31d3b4634c2df5e8d3177d5a34c58ada8d31ded4a34c55adc8d31ceb5234c536d88d315fb4234c5655f0d309635c34cf8e5b0d308114c34c7f85d0d30bf15434c310590d3152d4434c5915e0d309e55834c7c55a0d31e212049641a658aae069a3ada81a614a6c0698ee9a01a61766ffa98f0cafea63e9adfa98bd2a7ea612aaefa985deabea62dc2cfa9f1649dc6b1f5316e97bd4c22356f5317ff6bd4e0ca52f530c1f73d4c2f554f53c5a963d4c23650f5314d97dd4c57157753090f6dd4c5bdd37531d4975d4c2be55753d5a965d4c75751753757379d4c5d7d6753a3a969d4fdca52753268b71d4c86257e51a3a98635b0ea614d683a98b35bf6a62c56bda98495b76a63a569da98ab5bb6a629d6ada98b9db36a614e28da98fa6bd6a6d9c6b5a9a35087ab3ab5320274ad4e4825cb53232752d4f2ca50b51c5a9910badb230b5317237cd4c5ffd73530b996cd4e42a533530b5d74d4c23755353371964d4c2e2d1353178b78d4c7e2d6353084b68d4cf05d2353179370d4c214d43530a5360d4c794d035315c57f54c75157d5308c56f54c2ccd3d530b737754c7c2d5d5308b36754c7dcd1d530a8b7b54c572d6d531d736b54c5c2d2d53f2a97354c793d4d5316d96354c5e150d53eb617d54faaa575530b036d54c2e8d35530be378087aaa61002aaa99a4cb2aa63fb28aa984a0858a3e55317ff5954e52a5a553)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0b98b15b02e63a5680b98b95bfce61156bf398635b7ce611d69f3985adbbce615b6af398e9db3ce618f68f398a95bdce62d76b7398e6db5ce63ed69739e69cb9ce62ebea739ee9cb1ce63baa8739851abece72112bb39860fb6ce610be9b39950dbace62f6eab398e6cb2ce615ba8b39b146bcce6782eb339b3c6b4ce66b7e93398b7bb8ce63f92a339b671b0ce6131e833985f8bf4e63da2bd39849882ec3ba7317ff4e9cfe0e5da7317b7569cc7365aa71cd398600a34e62ffef5398406ad4e7ba120c1eea9cc7d352a730a71729cc5ffd4a7316ad629cc30b50a73162d7c9cc217d727315956c9cc2fc5327317ff749cfc4e552730c1f649cd9e3512736ce30b7b7c4e62f4ab13984aab44e61022c968c89cf1b65c2735f89509cc7525827317ff409ccaa15fc734abf5f1cc74adbc73152b4f1cc59addc731f5b571cc2f6d9c730c3b471cc78edec731fbb5b1cfe0e5ac7317b74b1cc7365cc73c839531cc75758c738439431cc2855f4731f31751c6e8e6159ada398b66a68e704020a70f51cc5eb5547317ff651cc5cd514731f4d791cc5e9564731dad691cf10e52473098f711ce30e54473160d611cc79d504730b357e1ccbe65787324af6e1cc7c7538730b3d761cf382558730c5d661cc7ac43e298c398b45bd0e63d16b4398bc9b50e63ca6943985c9b90e61716a43984d996223887314f91cb2610e7c8e217acfc1cc5ffd7073dd696c1cc307d3073080d741cc5d7d50730af91345720e639b288398fa6bc0e63b5ab0398e9db40e6167690398b15b80e61256a0398ab5b00e639d68039860dbff662bf6bfd98a75b7f6614e29fd98bffbbf66af92afd98406b3f6615ba8fd98bafbdf677bb2b7d98fe2b5f66144a97d98bbcb9f6629f2a7d98f27b1f66131e87d9ae2fbef662deebbd9b671b6f6617e29bd98498baf662c5aabd98fc4b2f67e7b28bd9e7e08217be7b30c0159ecc2245a7b30a9149ecc3105c7b3151951ecc5b4587b31fe141ecc76c5fbb308c10ecc6f7661802ddd98538a77662ffeedd9aac7ab767bdb2cdd98b7ba376658aaf5d99bcaad766a2a2d5d98529a576667cae5d9842fa97663ba6c5d98f39a176639e6f9d98ba5ae766e1c6d9d98616a6766121ee9d9ff6caa76617e2c9d98668a27661762f1d98598ac7663c42d1d98f27a47661882e1d9ae2fa87662e82c1d984c7a07663a0a1d08ff6cc24c57db36db3327177b6618029ed98538bbb66d9c6aed985f8b3b6612628ed98b16bdb665892b6d98a90b5b662c4296d98afab9b663f12a6d98a89bc0438db30c71436cc2eb5f5b317ff5d6cc7ffdb5b31dd54d6cc28d5d5b39089556cc307d95b3085f456cc2035e5b3175f596cc7525a5b31f4d496ce7565c5b3ff59516cc5edd85b31cd9416cc2b75f9b3628d5e6cd9e35b9b33c174e6cc5bddd9b335bf566cce88d99b3a3a9466cc7f25e9b31e1d5a6cc5475a9b308294a6cc294dc9b3098f526cc2b4d89b31dd3426cc28cdf1b31cf35c6cc562db1b315cb4c6cc5f2dd1b31ed1546cc53e591b333e5446ccb865e1b30bb1586cc5945a1b36ec9486cc2cc5c1b31de1506cc793d81b30809406cc738ca3a5ff598538afd6615f2df59950da7d66ce1eef599d6cabd663d5acf598516a3d662c5af75984b1add6617e2d7598442a5d6619a2e759e3aca9d662c56ab58e3acc31ad0eb308eb7dacc7f6d76b30bb16dacc742536b308f575acc21543f69ab598538b2d6614568b599345bcd6614d6b3598b35b4d66125693598e95b8d6629d6a3598b9db0d663d5a83598b16bf56617e2bd598668b756614aa1d08ceacc7575dab3d25956acc2be59ab3c41946acca86deab3b3a95aacd9c3daab30a714aacf0565cab30a2b52acc58ad8ab30c6b42acc23adf2b31fdb5cacc74edb2b3bf294cacc2ec5d2b31ead54acc24c592b308f544acc28b5e2b30bf158acc21d5a2b31fb548acc258dc2b31ee350acc21543a11c1598538a05662f5afe599345af9666752de598535a79662cd6ee598f35ab966a01ece598495a39663a56f6598b95ad96629d6d65984f5a59662e76e659840da99663d5ac6598516a19662c5afa5984b1ae96617e2da598442a696619a2ea598e84aa96655a2ca598bf0a29663bdaf2598b54ac96614ba17e8e92cc5ffd24b317b7712cc736544b3678d612cd8a3504b316f77e2cc2fb578b30cbd6e2cc2eed38b317bb762cff6a43f75ac598fffb316755328c59849fbd166167eb45984e3b51663bce9459856bb9166105ea4598f37b116615be84598b8fbe167a0b2b8598eeab6166106a98598b1aba166173ea8598bf7b2166e54688598adbbc16639b2b059856e95a33a0b38059482cdca8dc0b315b7502cc736580b31dfd379e60167bf32ff99a3deafe6697c650acefccc75753f33cf9977ccc5fbd5f33f9091ac073e66142a8f998406bde662abeb799b951b5e662b6e97998e6cb9e66f7c6a7998afdb1e663bf6879985fdbee662ff6bb998ffdb6e662c569b998495bae663a56ab998b95b2e6611568b998475bce661756b3998e8db4e6613b693998b1db8e662a56a3998b5db0e662c3683998fb5bf66693b2bd998abeb766614e29d998bd6bb66639eead99848cb366658aa8d999bcabd666a2a2b5998529b566667ca959985cfb96662e96a5998ae5b166618568599970cbe66614fab9999806b66662b3a9999852eba66618baa999842eb2666b5768999dd4cbc667fd32b1999e24b46662daa9199dad8b866617e2a1998bcab066616b281998be287423fd330c715f4cc29c5bd3317ff4f4cc5735dd330b2d574cc2fc59d3317f1474cc2dc5ed33676b5b4cc583dad3315fd4b4cc2d65cd330a85534cc5e158d33542b434cc784df5330a4305276ea6614e2da9985caa6a66139aea99bdec89ef355331d93654ccd66515330c01794cc29c565331fff694cefc6525330a4d714cc593545331e4d614cc2535053316c77e4cc535d79330a6f6e4cc30fd39330b1f764cc78d559330aad664cc74ed19330b3b7a4cc58ad6933092b6a4cc7b6d29330cbb724cc56ad4933) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89055d82ddd6db60b09f34d82c57cdd60b0bf35582c5fcd960b0c434582c5e4de60b08535982c794da60b15534982c7b2dc60b17335182c5b2d860b15b34182cb865fa0b0ba35e82c2fa5ba0b0a234e82c2c0c3c51ed05db02ab4163a76cd058b15a34162ad6f505b4ffad4162ffad505c5a0a54162b5ee50585eaa9416122ac50584f9a14163be6f9058bc9ae41614a6d9058419a64163ba6e90599f2aa416516ac9058abe825db120b15157882c27cd620b1df36882c5fcd220b775b7082c5e4d420b0a536082c554d020b08337f02c7ccd7c0b0a736f02c7b2d3c0b1dd37702c73cd5c0b15b36702ccf951c0b2e197b02dad6c7091b6058ad6b58163b5a96058b16ae8e3cc0b3d0133b8698163a92c6059542a18163a56fa058a95ae8163eb6da05a8fda6816155eea058bd0aa817b00a1736e502c5ffd140b1fff7902e9be5640b1e516902c781d240b0b277102c7e9d440b16676102c2d9d040b16e77e02c579d780b17e76e02c305d380b1e177602c764d580b1e356602e6015180b088d7a02d7e25680b1d496a02caa15280b1d2b7202c54ad480b1f5b6202d47ed080b15677c02c5e85700b08a76c02c2be5bdf19805df7cba0162dd2a8058e6cb20162af28805d6fcbc016111ab005afc4b401703f290058ab3b801615baa0058ea4b0016550a80058e95bffe62a56bff98b35b7fe63c769ff9f3fcbbfe62afaaff98f3eb3fe6a3228ff9b0ecbdfe6154eb7f9abacb5fe68c3697f98a7c8269bcff3a3f953fcc7d358ff366e743fcc76b5f7f38b415dfcc74edb7f30b3b4dfcc7d9dd7f3162b55fcc24ad97f30bd545fcc55ade7f315fb59fcc53ada7f392c149fcc539dc7f315656b7c68fe62ef2c3f98a7ca0fe63b4efdf984d3af7e6c026ddf98ef4a77e61352edf9d0a087a9b5bf30bf566fcd7e251bf381f97afcc559d6bf3080d6afcc539d2bf31f4d72fcc75254bf3c4f162fcc76b50bf31d2b7cfcc74ed73f30b3b6cfcc54ad33f3166b74fcc78ed53f3162b64fcc24ad13f3156b78fcc57ed63f314eb68fce87e523f31fc570fcdc6fca681a1f9af07b07e725825340c0fccd605fdf37b173d2c6fbe7dc1208a6ef7cd7e253df33d01777cda0c55df3157d677cc79f51df351917b7cc56756df361d93bcc75be63a2a96f9bab9b9be6c71209f2d37cef2e58df3aaf9437cc2fd5f5f3d3e95d7cc55e5b5f3088d4d7cc5ffdd5f31fff517c6abe62ffecaf98fffa2be744f2f2f9863cacbe62af2d2f984bca4be62cf2e2f9fa7ca8be6127ec2f98a9fa0be6167efcf98f63af3e6138edcf98ef3a73e615aeecf98417ab3e63cdeccf9856fa33e68fc6171efa7cc5ffd69f31fff6a7cf99e529f388f9727cc2c7d49f3089f627cc327d09f3169f7c7cc551d71f31d476c7cc795d31f316cf747cc26bd51f31d93647cf09e45e7988f98600bc3e614e2b0f98bffb43e75ef290f98ec0b83e61702a0f984f8b03e62be280f98be3bfde6104ebf798f13b7de63e0e9f798f1abbde63b269d18d7bcc30059ef317ff47bcf09e5eef3fb795bbcc2105aef315074bbcc5e5dcef314d753bcc575d8ef30bd743bcc30dda9e1fb798bffaede79af2db798adfa6de62a5eeb798fb7aade617becb79845fa2de62f6ef37984c7acde63c9ed3798ea4a4de7b6a2e379e6dca8de62bf6c37985fda0de63ff6fd798b15af5e63a56dd798455a75e618d6ed798a95ab5e63ed6e578e6bcc5eb51af31d937abcef3456af3a5796abcc7bb52af316634870795e66752700ed2bcf65e58af30b8742bcc311df2f30cc75cbcc771df3d1d979ba0ca65e63a7ae9799accaa5e7bcf2c9798fa7a25e614def1798b57ac5e62e1ed17985c7a45e63a92e179cdf0a85e6550ac179dddca05e63a56fe798bd7af9e62cd671d2ef3ccf4053cf30cbb773cc58ad5cf31f9b673cc74ed1cf3b6797b3cdc065a9e1b6798538b59e6149a96798b2682ab3ccf30c01533cc29c58cf317ff433cc7ffdf4f317815d3cc7e05b4f309514d3cc5545d4f30af1553cc5bc594f31ef1453cc5d9de4f30817593cc285da4f31517493cf09e5c4f31d93538c689e7d972d3e8e13cc5ffd04f31fff7e3cc775578f3ac796e3cc5d9d38f31de7763cc78d4142dac798bffb31e63ffe8c79e83cbd1e6163eb4798b8fb51e6113e9479864fb91e62d3ea4798aa3b11e63cae84798b67be1e6135eb879b39db61e6186a98798ec9ba1e63ddea879848fb21e745728879dddcbc1e779a2b079f60c8547ba0f317ff483ce4225c0f38079503cc2b5d80f31e3505eb601e62ffeffb9dd5cafee63c6adfb9b39da7ee62b7eefb98fe3abee62a5ecfb98fb7a3ee617bef7b9845fadee610bed7b9860fa5ee74572e7b98bdba9ee63a92c7b9857ca1ee77772fbb9f5dc85d7b7773080d6ddccb63d377316c569747aee62ffeabb9e20cb2ee654368bb9b387bcee7eb72b3b9f65cb4ee612f293b98b3cb8ee6131ea3b98f27b0ee63da283b98598bf6e61762bdb98635b76e62c569db98515bb6e66752adb9a807b36e63d268db985498258beb730bad5adcc5eb5ab7317ff4adcf4ba5cb7316c552dcc7b158b73154542dcc7d15f37309795cdcc59e5b3733c174cdccf71dd373098f54dcc793d9373371944dcc7b45e3730b3158dcc2c55a3731d1548dcd6145c3730bb150dcc2d9583731d6d40dcc31adfd730a6b5f5cc2fb5bd7342554f5cc5875dd73162b575cc24ad9d731ded475cd4e55ed7368d55b5cc5a6dad7314eb4b5cc2da5cd731ec3535cc5bdd8d73090f435cdf625f57315051e526eae62ffedab9849fa6ae62a7eeab9859faaae63d8ecab98417a2ae63cdef2b9856facae6173ed2b98b1aa4ae62fdee2b9a3f1a8ae639b2c2b98abca0ae615bafcb9f65c9e37b79730aa16e5cd5c7d39731ec777387b2e614e2acb98bffb32e63ffe8cb9dff4bd2e758b2b4b98adfb52e6104e94b9850bb92e617aea4b98a97b12e63ede84b985efbe2e6117eb8b98a9fb62e6193e98b9c89cba2e62a4aa8b98e92b22e63d2688b98549bc2e612c6b0b98afdb42e617f690b98bfdb82e63ff6) (ReplayFast.packedGroup 6 0x17255e92c211dba4b0a474e92c799dda4b174f5692c21bd9a4b096f4692e689415ddf525d512ad497c24ad5258457a54962c7ec010f292c5e954a4b85256292c73942e2985258fa6be4962f4ab9258ed6b64963a769925859dba4962e76a9258b15b2496125689258e95bc4961456b1258b6db44963eb69125f72282a53c24bfe255092c31c5824b1d714092c331d8021fe25db12af89613f2de258bc3a789610ceee2585a7ab896179ece258617a68931c4b5f897b12ca774bc61b625e008b589614de9625db3cb98963a76a6258f9db18962c5686258b95be8961976ba258abdb689653ba17fccd12d7e25d44b29dd2e846a89618e2ca258b91a28962ffef2258fffac8963b86d225c6e2a4896171ae2258fc6a8896189ac2258ed1a0896118efc258563af09615cedc258f73a70962eaeec25846bab0962f9ecc258fd7a309618def4258e6fad0962dbed4258f6fa50963bbee4258befa90963fbec4258f38a10962ae2f8258651ae0963a3ed825b54fa60963b26e8258f1aaa096111ac825afc4a2096ba12f025a024ac097cc0ad0258eaea40963bdee0258f5ba809639b2c0258abca00963e9affc5ede2aff178f8adfc59542a7f163b5aefc5e720abf163a56cfc58e9da3f162a56f7c58b35adf162c56d7c58ed5a5f163db6e7c58afda9f176a8261fee3e2dcf450f8bf9f17de2c55ad778b1e2d721876f162f5a9bc58bffbaf162b3eabc585eab2f162afa8bc5853ebcf1611eeb3c58ef6b4f1658aa93c5f190b8f162b3aa3c58529b0f16181e83c58f05bf7162e96bdc5d0a0b771613fa9dc5b9e8bb71616aaadc5d80cb37162aca1e5ec6e2c2005eb8b0bad5ae2c5ffdab8b1fff4ae2fad15cb8b150152e2c2d258b8b174942e2c7d25f38b09075ce2c741db38b1d274ce2c5c9dd38b159754e2c765d938b1f9744e2c595de38b1f5758e2c735da38b16d748e2c7b5dc38b1dd750e2c5f5d838b1fd740e2c5805fd8b0a6d5f62c764dbd8b1e354f62c2235dd8b5f895762d1b4d9d8be6c54762d78c5ed8b3d015b62cd605ad8b17174b62c5e8418ade6c58bfea9b163abac6c59e80a1b166b02fac58b8baeb1618aedac58e6ca6b162af2eac58f74aab161566cac58f59a2b161366f2c58bc9acb1614a6d2c58f29a4b161066e2c58539a8b163d96c2c58ee9a0b1639e6fcc58b65af31667cadcc5970ca7317b18aecc58406ab3163aaeccc58ea4a33168e4ef4c5db02ad3163a56d4c58e9da53162a56e4c58b35a93162c56c4c58afda1317718af8c5c5a0987fb718b157d35d076316184698c5e462ba31612aea8c585eab8313918b8d454462f3905e18b0a975862c55f5a18b08974862d3d6cda35e0c58fffa83163dd2c0c5856ea03161566ff458b59afd163d66df4584d9a7d162b66ef458bc9abd1610a6cf458529a3d163ca6f7458aa9add161066d7458f65a5d163de6e7458b65a9d162fe6c74599f2a1d165c32fb458511aed167cfadb45858aa6d163a060ba4f5a2c2eb5568b172365a2c5ffd168b1fff79a2f1515668b096d69a2c2af5268b15a371a2c2f1d468b0be761a2c7f9d068b09d77ea2c58bd7a8b1d6f6ea2c277d3a8b1f3f76a2c32fd5a8b1e3f66a2ef9143e3d8d45b9e8bd517f3e2b5458ab5b55162f4695458f16b95162c56a545bab59bfcb8a8b0bad42a2c5c8df28b17ff5ca2c7ffdb28bba454ca2c55b5d28b1ffd54a2c7a8d928b162744a2c585de28b091758a2c20dda28b172f48a2c53bdc28b083f50a2c2afd828b09bf40a2c74fdfc8b0a9f5f22daa7dbc8b1d934f22c78d5f489ee458600ab9163e9ace458bd2a39163b5af6458b8aad9163a76d6458a90a59162c56e6458620a991629b6c6458ba0a19162b2a0954fd22c2235f7d1ba458638b69162e469a458bffba9163ffeaa45e942b291613f28a458afcbc91617f2b2458ec3b49162f0e92458bd3b891610cea24585cbb09163a9e824585a7bf116159ebc4585e7b71163f9e9c458517bb116125eac458597b31162ce28c4584b8bd1163b26b4458f1ab5117750a9445abc4b91163abaa445f8c2b1117b08a84458467be1166b02b8458b8697e23b08b0a154c22c2235d08b5f895422f9815908b1d374422c7365e08b15795822fce15a08b08254822c7925c08b73d15022c75ad808b176b4022c7dadff0b092b5fc2c5cadbf0b08ab4fc2c2eaddf0b1d1b57c2c301d9f0b161b47c2c7fedef0b1e7d5bc2c258daf0b291d4bc2c7b3dcf0b0bd553c2ce5f58f0b0a5343c2ce3b5f70b080b5dc2c55f5b70b15cd4dc2d21c5d70b167755c2c2465970be32145c2ceed43bedf3858400ace16175ad3858bd6a4e17530ae3858f67a8e1617aac3859cbea0e1614a6fd858639af616177add858abea761614faed859a40ab6162ceecd858ef6a361613c2f585864cad6162b3ad58585e4a56163adae58585c5a96161896c5858bc9a16162aa6f9858559ae61613e6d98584a9a66163bd2e985b5c987453530b155564c2f3905130b157d292d7c61617eab185afc4b4617cc0a91859ac0b8616119ea1858406b06162b9e81858ea4bfa163e9abe85a393b7a176c0a9e858e95bba163a76ae85859db3a162a568e858b35bda163c76b6858b15b5a16125696858ab5b9a162bf6a6858a75b1a17f50a86858fe29c6fbf50b92c133736ea161542da85ad8fa6a17e50aea858467aaa163a7aca859ac0a2a16d4625f88f942c5e85650bee090e9b74a161002928585d6b8a162ffea2858fffb0a17940a82858b92bf2163e4abc858452b7216108e9c858523bb21614ceac858f33b321610ae8c858ba7bd2163d5eb4858437b52162cde94858ab7b92162edea4858477b12163c0284858480be21618dab8858f36b62163b2698858f1aba216111aa885afc4b22168da68885d302bc217cc0ab0858b9bb421639b290858abcb82163a92a0859542b02163a5680858a95bfc162cd6bf058fadb7c16a3f69f058557bbc1615baaf05d382b3c16175e8f05db02bdc17da0ab7058e9db5c163f8a97058b15b9c1715025788d382c5c8d8e0b080d4382c5455f60b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb614e88ac2eb5222b17ad708ac5ffd422b1e83608ac560d022b1ded7f0ac263d7c2b159d6f0ac79e4c6119e158bffbb8562f6eae158b7cb38563e9a8e158541bd857742ab615865db58562d7696158b15b98563a56a6158e9db185639f6861585fdbe856f45e1eacdd0ac5eb5b42b1e834d0ac2a0dd42b1ded550ae8855942b0963450ac750de42b1d23590ac73eda42b162b490ac28adc42b156b4e0a6885617f6c2158ffda08563a56fc158455af0562a56dc158fb5a7056675255aef60ad7e25582b1ef975b2730562ffe8c15860fbd056ce76b415afc4b5057f02a9415d20ab9056124ae814d20acaa15882b1d2b420ac7d6d7029f815a4c385eb3702b17ad6c0ac7a0d302be5250ef67a0562ffea815ddb2b20562f6e88158e6cbc057ffcab015860fb4056ce7690158f46b8057b6caa015afc4b0056164680158ea4bad93ffcb17ff5ff2c7c35bfcbfae54ff2c5d7ddfcbd3e557f2c2c8d9fcb1cfb47f2c2bedefcb16fb5bf2f6d95afcb162b4bf2c24adcfcb1d2b53f2c55ad8fcb15fb43f2c53adf7cb173b5df2dcf45b7cb0a714df2c7d35d7cb1ead55f2c58b597cb0a2d45f2c2fc5e7cb096359f2c22157ab1d3e58bffa4f979dcae3e5b9e8a8f975ecac3e5842fa0f9617aafde59e0baf7974bcadde58e91a779639f6ede58b7dab7962c56cde58e95a37962bf6f5e58b9da57936bcb0ab36af2ccad5cb0195e58fa6b979615068364d2f2c31c58bcb0a7142f2c5ffdf3cb0b435cf2c330db3cb1e4f4cf2c29e5d3cb780954f2c294d93cb1dd344f2c28cde3cb33e558f2ca2d5a3cb0a5148f2c5bddc3cb0b1150f2c744583cb090f40f2c2dc5fdcb17f15f72c2fc5bdcb0c454f72c58b5ddcb34795772c7d343d59cee58ab5a3b9616d6f6e58fb5adb962c56d6e58e95a5b961156e6e58e7da9b962d76c6e58ffda1b9796ca1d22fd72c79d575cb9ae56d72c752519c99ae58bffbab961646aae58e7db2b9615f68ae5edb2bcb962c56b2e58495b4b963baa92e5c844b8b963bb6a2e5841db0b9610be82e5859abf3962acabce59ee3b7396782e9ce59821bb3963e9aace58bdab3396134a0914c672c2005e9cb0bad5a72c5ffda9cb1fff4a72ebd95c9cb085f5272f1c0589cb0bd54272c5595f1cb3dc75c72cf05db1cb30434c72c560dd1cb09155472c263d91cb1e794472de025e1cb0a535872c774da1cb0a334872ccf95c1cb39695072c594581cb0b934072c7905fecb17935fb2c2acdbecb16f34fb2c2fa5decb1d1d05d26bd972112cf658bd6a3d97b6caf7659fc2add96bf12d7658e91a5d963a76e7658b15a9d962bf6c765fdb2a1d967ec61decfdb2c2a742f59bb658f86b4d93b6cb1cfb4db2dd6c42df5eb658f41aad9615063144e5b2c5eb516cb1f4379b2c2d0d66cb73950ef674d962f5a93658ea4b8d96404ea3659763b0d96464e3384c1b2c258dfacb0a2d0f566f5963ffedd65d512a75977e4aed658b74ab597e34acd658f1aa3596186af565858fad5963e3ed565844fa55962d3ee5658aa3a95963a8ec56585b3a15962ecef9658f2bae5962d9ed9658f57a6596135ee9658f4faa5962df2c9658a9ea25963e1af1658bd6ac59720cad16585b6a4596c3b2e1659571a859784cac165d732a05962c56fe658e7daf9961646de658571a799612c6ee658ea488c9b5ccb0c016732c29c51ccb0a2b7b32c55ad6ccb0b9b6b32c24ed2ccb15bb7332c57ed4ccb73d16332c258d0ccb43d97d32c5bed74cb1d2b6d32c316d34cb173b7532de95554cb09e36532c7ab514cb17897932c32b564cb1f436932da46524cb0c417132d8a6544cb15693e8470996180282658538bf1962f46bc658ea1b71963a469c658e7dbb19615f6ac658b7db31962c568c658495bd1963a56b4658515b51962ad69465860db91962b76a465848db119614f68465862dbe196e7a2b865b48cb6196f4aa98658620ba1962c8aa8658522b219611fa88658a94bc19617e2b0658a8cb419617c21d98c832c5eb5c0cbbda55032eee9580cbefa54032c77b5ff4b0cbb5fd2c58adbf4b1cfb4fd2cb71446adefa5ebd2abe963d06cfa58591a3e9639f6f7a58b15ade962bf63446ebd2c5eb52f4b17a373d2c8d5d4f4b2f5763d2c5a750f4b162b7dd2cb5dc1431bba58bd6b6e9612fa9ba58b3ebae963bdaaba5865db2e962d768ba58b15bce963a56b3a58fcdb4e9639f693a585b5b8e9617f6a3a58e91b0e96e7a283a584b1bf6962a2643a8ded2c5eb5bb4b1fff4ed2c2365db4b14d956d2c23159b4b17f746d2c2dddeb4bc9a55ad2c58adab4b1f9b4ad2c59f5cb4b1ded52d2c5aed8b4b1d2b42d2c2dadf34b0bfb5cd2dcf45b34b097d4cd2c258dd34b0a4554d2d77441649c9a58bd6a269619763b66f8d2c29c5634b1fff68d2ea895234b088d70d2fba95434ba6a560d2c27c5034b15f17f52c751d7d4b17c76f52c789d3d4ba4a50a937ba9614e2aea58fffb3a97544a8ea58b78bda963de2b6a58bb3b5a96102e96a58a8bb9a97494a0b16d352c7ffd8d4baa254352cd665f54bcaa55d52c7d3db54b09af4d52c29bdd54b1cef5552e92942dddcaa5d512a2a97514af2a5f152aca96195ed2a58b7ca4a962a7a7818f152ea895454bb4a56152c298d054b17bf7e52c5be5794b153d6e52c99e5394b1cfb7652c5bed594b162b6652c74ad194b156b7a52c5cecc765b4a5d512b5297894a94a58a6bb92962c6ea4a58a9e99dc3894baa254252e6295f14b153d5c52cf405b14b163f2fc466296cae2e8a59022ad9e3514b1fff6452c747d114b0b1f7852c7c7d614b0a9f6852c5a7d214b15477052c2d9d414b1e576052c2b3d014b16cf7f92c7abc5e79bf259accb7c976e4a9f258593bbc96172eaf25842bb3c9629aec010c792e3505ee4b0a830a916dc978e4ad7258531a5c963c2ee7258597a9c9611dec010e392c7ffd0e4beb257d92c2c7d764b0b676d92c2b3d364b1eaf60087ac97544aab258f1ab2c96111a8b25e192bcc963ca2b3258f03b4c963f4e93258b33b8c962dcea325c7128745b864baa254192fd495fa4b) (ReplayFast.packedGroup 6 0xaa256d1ac211d346b174f751ac25bd546b0aef651ad26ace2c18a358fffbc8d63e3eb23585b3b48d62cae92358567b88d63d5e571ed11ac5ffd846b1e17411ac7f5df86b0b2f5e1ac23bdb86b15bf4e1adaa7d7ac9ec35dc1aab0d61542cc35f21aa30d7f2aaf4358b73ad0d63eaed43585e7a50d610de6a9ef21ac2af5486b17e7621ac7b5d086b0a2f7c1ac55bcae3db8358bffb60d7506a98358f6bba0d77aca08bed41ac5ffd906baa25441af00d5e06b0b49581ac741da06b1727481ac765dc06b1f97501ac7d5db8a9c0358bd6a00d62ffeffd5deb2aff5790aadfd584dfa7f563f8eefd58413abf56182ecfd5850ba3f5617aef7d58497adf562a5ed7d58bb7a5f563edee7d58eefa9f5617bec7d58f9fa1f5764aafbd5daaaaef563baadbd5b39da6f572112ebd5860faaf5610becbd5caeaa2f5629b2f3d58e6cacf562deed3d58bdba4f562df2e3d5e9b2a8f562c7ac3d585eea0f563bdafdd5865daf7562d76ddd58b15a77563a56edd58e9dab75639f6cdd585b5a375617f6f5d58a91ad7562efad5d5b9e8a35532bab0bad72eac5ffd4bab3dc762eacf05d0babb5e57ceae475573ab0c796ceac5be533ab1cf974eac7de553ab17b764eac263d13ab1e4f78eacc10d63ab5ed968eae74555e0191d5f96ab87563a92a1d58bd6b0757f5aa81d5d36abfb57ddaabed58ef6b7b5610ba9ed5dd6a82c8bddab0cbb576ac5aed9dab09bb476ac58adedab1d2b5b6ac22adadab0c6b4b6ac2dadcdab1f2b2ac769b562ffec6d5ceaaa1b5781aa17b6fd6ac548d75ab1cfb6d6ac27ed35ab162b756ac22ad55ab0a2b656ac55ad15ab096b2ac77cb562ffeb2d5cc6ab4b562a4692d58e7db8b5615f6a2d58b7db0b562c5682d58495bf3563a56bcd58515b73562ad69cd58eedbb3562bf6acd58a75b335610768cd58b9dbd356e7a2b4d5edf2b53562ebe94d5859ab93562acaa4d58bffb1356675284d5b628be3562f6eb8d584d2b635660860914cc6ac5eb5d1ab17ff546ae4d5591ab17b7446af0355e1abe0d5586ac2175a1ab1f43486ae6b942ebde0d58bd6a8357aeaa1dece06ac2eb501ab17ff7faac2fb57eab1d6d6faaf3d553eab0cc377aac793d5eab0a793bb873d562f5a8f558bffbdd562ebeb7558b8ea6b93aeab17ad4baac32edceab16bb53aac7aed8eab162b43aac74adf6ab172b5daac7f6db6ab0bbb4daac73edd6ab0bfb55aac5f6d96ab0b2345aac5cf5e6ab089d59aae5555a6ab1d7d3f1764d562f5ae355ceaaa8d565aeec3558b15a0d5639f6fd558591af55610badd55f6aa877b33aab163d5db27b5561376ad558455b35563e5633a8c6aac258deaab091357726d556bf12d555edb2b95532aab0b353628795563df2a5558bd6b1556164685559f488548bf2ab17ff5caaf2555b2ab0c174caac775dd2ab092f54aac5dbcd53dc9558f1aa2557b4aaf155c32aac557ccaad155f72aa4557fcaae155cf2aa855613f2c1558fd3a05562e9e6a9eff2ac79457cab08676f2ac799cd53d9e55afc4a3953dcab1725572ac599d9cab0b4f354f63957544af655d302ad957ec4ad6558e8ba5956115e6a9ef32ac781d4cab1787632ac291cd53d86558593be956172eba55842b9aa7bb4abaa254d2ac2d25d4ab1d07552ac5c9d94ab1d97452ac7e5de4ab8e25051b6c9562ffed255d512a495758aae25585a4a89563a0ec2558b93a09563b2efc558fcbaf15639aedc558eeba7156146eec558f1aa389358abc855662af615518abbd657a2ac78fd68ab1d3f6a2ac7b1d28ab09c7722ac579d48ab1de7622ac2b5d08ab1fcf7c2ac20bd70ab166f77ca761562ffe985584dfba1562edea8558f9fb415390ab17ff442aea895e0ab1dbf582aef5942e7dd0558bffa41579f2ae0558a9fa81563d8ec05584e3a01562bceff958ef3afe5615aedf958fe7a7e56105eef958f37abe5639be4bf4e7cac29c51f2b17ad7bcac5ffd6f2bbd656bcac7f1d2f2b082773cac305d4f2b0a1763cac2f5d0f2b092f7dcac54bd772b1f6f6dcac777d372bcc1575cac2855572bed1565cac7575172b162379cac7c75672b092369caf6655272b14d971cac7365472b16f761cac5edd072b0bdd7ecac77b57b2b0cbb6ecac5aed3b2b162b76cac74ad5b2b1f9b66cac74ed1b2b0b6b7acac2fed6b2b73d16acac7d352b2b0a8372cac7ab54b2b096362cac744d0b2b152d7ccac2c95732b170505f8766562f5a99958bffba657e52aa9958bdbb265617ba89958ef6bc6561976b1958b5db46563d769195afc4b86562c56a1958e95b06562e5681958eeabfa572112be958fedb7a563a769e9585b5bba5617f6ae958bedb3a5610be8e95b9e8bda567b8eb6958538b5a562ffe96958fa6b9a561506a695caf2b1a563d5a869584b1bea562ebeba95859ab6a562a5a9a958ab2baa5617e2aa95848ab2a56134a8a95866887ed3e52b17ad594ac5ba5a52beb15494ac77b5c52b159d514ac3175852b1d49414ac5ffdf92b88955e4ac2e2db92b3c174e4ac5e4dd92b085f564ac2acd992b9089464ae1085e92b3f855a4ac74eda92b162b4a4ac57edc92b17ff524ac2a0d892b1583424ae3c95f12b09635c4ac263db12b0a454c4ac2115d12b1e79544ac243d912b575f0f27622562ffef0958541ac257a22ad0958559a42576bcae0958bc9a825610bec0958539a02563a96ff15c844afc570842df159fc2a7c563a76ef158b15abc563db6cf158afda3c571e4af71584b1adc56150ad7158e89a5c5617c6e7158522a9c56108ac7158aeaa1c563dfafb158487aec563c9edb158508a6c5613521e58f58ac2eb5562b17ff658ac32ed162b5f89798ac58ad662b9089698ac2eed262b085f718ac5cf5462b3c17618aed795062b159d7e8ac75b57a2b9d156e8ac560c131d9d158f3c90c23da2b0bad568ac5ffd9a2be415468afb055ea2b90895a8ac217daa2b9e154a8ac7365ca2b3c17528acc10d8a2bb5e5428ae2455f22b0c795c8ac73e5b22b1f794c8ac2fa5d22b1de9548ac263d922b3bbd0f2762457a22af1158fa6ac4561506)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16e7659ac7d5d166b0bcf799ac21bd666b0adf699ae70d417bd93358bffb8cd63ffea335d512b0cd7f26a83358f1fbf4d6127ebd358a9fb74d63a7e9d35859fbb4d63d8ead3584e3b34d62bce8d358ef3bd4d639aeb535856bb54d63f9e95358b37b94d63cdea5358e6fb14d62e3e8535a5fa85cfbf26ba2355c9af04d5b26bc9354c9ac7ffdd26b1657549af84d57069c9358bffa24d63ffef135deb2ac4d790aad135864fa44d63e1ab834f09aea895426b1f0d051b704d7544a81358550bf8d7c86abe35c51ab78d7d86a9e35fb1abb8d6f342ae358bffb38d7d2aa8e358f1aad8d3ec6baa2538306d8d7a86ad635d512a58d7746ae635b54fa98d613f2c6358457a18d6d462fa358a9e96c7b746b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fff445aea895e16b9735585ad0d1da16b1e3f485ac24fdc16b153f505ac74fd816b0b3f405ac7b1dfe6b09c75f9ac579dbe6b1de74f9ac735dde6b0ad7579ac7f3d9e6b082f479ac59bdee6b1e6f5b9ac737dae6b0adf629a65cd62ffee735f59aa9cd7266ac73584fca1cd63f4efb358ecbaecd62e9edb358417a6cd7386a152ef59ac5ffd566b) (ReplayFast.packedGroup 0 0x545ac5ffd916b)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| neg 118 ||| pos 119 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| neg 118 ||| pos 119 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 43, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩, ⟨(sz.scCapC 15 (by decide)), ⟨extraU0, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| neg 118 ||| pos 119 ||| neg 125)) (b8 : f 8 = true) (b32 : f 32 = true) (b48 : f 48 = false) (b76 : f 76 = true) (b88 : f 88 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b118 : f 118 = true) (b119 : f 119 = false) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 96, 153, 176, 193, 213, 237, 238, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 48 ||| neg 76 ||| pos 88 ||| neg 96 ||| neg 106 ||| neg 118 ||| pos 119 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 96 ||| 2 ^ 153 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 237 ||| 2 ^ 238 ||| 2 ^ 251).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h237 : (2 ^ 237 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h238 : (2 ^ 238 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h96, h153, h176, h193, h213, h237, h238, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek
  · rw [show 238/2=119 by decide, show 238%2=0 by decide] at ek; simp [b119] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, false, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b48 b76 b88 b96 b106 b118 b119 b125
