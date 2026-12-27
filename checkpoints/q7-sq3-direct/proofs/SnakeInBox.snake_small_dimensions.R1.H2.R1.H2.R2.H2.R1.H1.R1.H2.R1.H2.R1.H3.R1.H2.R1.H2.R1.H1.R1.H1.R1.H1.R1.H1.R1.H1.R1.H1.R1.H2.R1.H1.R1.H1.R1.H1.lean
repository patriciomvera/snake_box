import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348900355))) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 88520954929301)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 88520954929289) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378251)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894275589) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 1400875) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925)))))) (.fork (.fork (.fork (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416605737)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64325524299813) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322647)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 114912455614661) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 114912455614601) (.fork (leaf 114912455598217) (leaf 128106595131529))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 121510062301325))))) (.fork (.fork (.fork (leaf 130306155323533) (.fork (leaf 130306960629901) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 61029271330891)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 140243660158007591654981776) (.fork (leaf 140244250521373594038632592) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327135043605))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134705007206597))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 48934106488855) (leaf 65426915254295))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 70925010329689) (leaf 70925010313305)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 65427854647335) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 108807751488355205487820872))))) (.fork (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192107185) (leaf 141303419363561))) (.fork (leaf 141303419363537) (.fork (leaf 132507191877809) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 154751987681179281534091488))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4211007))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4260169) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223))) (.fork (leaf 4424073) (.fork (leaf 4505993) (leaf 4424077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4506021))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319))) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4522495) (.fork (leaf 4424193) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))))) (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcbfd8607742da18208c7fc8a66074903b2c1e2e0f8e07c923e58c6b41f0a1ffe636b31fa81ff00eac0ee603ec03f980ff181eac77a63ee31f7a1cf81d2c0eb2c76163e5c7d70eca07bf03e5f1d858f88c7bc8741075d83c6c1e6d8dea0c5c0eea03ed63ab83aa03b880fac07fac6f55fec303ba1938c6b005b4304118f1cc7a263ab43b403e7d4d6ae3320f9d5fec303bb8d600b680b6b304103bac1fa4878471990fc6aff6181dd0c9c635802da1820811960ed663fd38cc8769d7fb0c0eee35802da18208183c0eaa077183cb81f1e0ff307e738d483f0581dd19e663ab421e01d4af42d7fb0c0ee864e31ac016d016c4608231c321d200ecc078c03e401f301f0cc3f643e221f05c3388501055d82adc141604b6079fa14b0c43a607771ac02d780b685e014723a1c991b5406da0374036cea55d7fb0c0eee35802da18208c6f48e7b03a081d500eb00e9b71a9074cb1bc21e5303d58db0c6ea8feac0f5607a6ff6181ddc6b005b4304103f881f96e3521f7d0edec0f50fff2ff6181dd0c9c635802da025d80e84075e078b03c9c0f2c079843cd03c7d4d72e3320f1d635831a907c082b001f501f5c607745b117c6f03bc12490cace3354533814d014d40e8f03b201e281ef607c603e518d10096d8d0e0a5981dec0ee8b5e05b583bddc0ee864e067982828335adc7b43553883919fc5f7762d76332303ba193afbfd81dd09100b773173214041576055e055702acc156e050805070282cc41c62ed318fa12d80a586314ae1f631c703ba193ae3941001c0eee313420303abc1d0e84b60296621e8429e21b85d521959c0eee2f642ee018c00ee80f4f425b014b0c436e077442985a8dc1f6d295436a223ac1a1e8daa067f01ba01a9e091e447902d883cb007ee42420f77820022ea9bb0860777177a12d80a59890ac0ee8cf3bc250baa432b22ed8176e0c1f0308832dafca42ea9c5c28bb7075381dc30d1c12d809248656716ba16f816fc0750076d83c981f4d856208008492703bb892c08b8629044058101810f4087b043f03abc100c6293029602828c580df8f02c917e0d9a9a620e6fb8e291b03ba2d88117e8e9e4687a1a211a248d13467f01a000d040d0706bd836580da406ae0359036781a6c0d93035e0c5b81754dfec303bb8a64c41c60fa442989e3d138eaa1f550502f58160e85de45c5817e80bf05576c0ee8cf3052f814b81d14ca760e8d60776fbc82d8874f410011754e19c4204025dc0978097b0799981dd137c052c0505189a10b24624c03c8b89f910a6a826c0eee0fa430204099c41c84e24723a39290e4c8a5f0297034cd1b540daf036d03c3d1e248cfe0374037681b66624db893624c03c8b899110a75c3ebfd86077635a2297c0a5c0f0f6fc0a3c490c08102642712391d1c9487264699b71251b540daf036d033f80dd00dda06d98345eeec42d8b03bc10010924880e040781198119c08cf049501dd31044100109248fff2ff6181dd0c9c08cb023302338119e092a039f03aec1d940ecf03b703b881dcc8eea076b388310a020abb02af02ab815660ab702840283814160ebf45af016d08ff48ed371071886d10a6088ec435162336910baa703ba5a591a1e8d12467f01a081af60d3618b709e3d5ed8271e204caf3c2c47607742da02dac1da6e077467983add16ee5f92303ba2d880ed8df7930fe216489a9b7ddabfd861a50505187a110a616a3436a236b91b540daf037401c281bb40e6f095184038c3d460830ec304c10539cb7fb07d21810204c9623452f814b80ec28ec645d5381dd19e661bd30d6233f81a9606ba036418700c39605de426a01910147486a846a921a000d040d9706d3ca6d832b381dd0d7c8d7e434001a080d5006cc065ba2a28190e1472c0ee8a7606358a1fb03ba33cc0c6c04c42e1e814411a9686a646a7233f80d00068206bd836580da40d9206cfca7685d5381dd1a9e0d7b02ef213500c8828eabfd80438bf090baa432b38671176c0c1f0308832dafb0c10011754e16142b081588158c0ac707bf03e981f666166025b186384d6981de09100b772ff6181dd19e65f9204df02828c3020b620a8821f4514bf76ea0c0810264392239292c4686d606d78155814be052e06fd81be81eac89d2303ba33cc4d4009cf053982238bada5c3303d02990809c488bf426826448429812d8c0ee8cf305054a68824921959c0eee12b42df02df81f1604b605b5981dd0c9c078045bb985290b245f8f26a697e24bf0687ae481322958c25a588ec0ee8cf32fbd984f510a60a0a02ea21ae90d788cfe0683819f81a2757aac0eee132309b22c9c12e65f8905b1612cb03ba2d881facdf79c1f560774327040992c468a5f02975c90aefa0fd685d521959c0f48c5e062f83e5cc14004b6303ba193819e65f92306da2c9c137c0a0a303c01e1116ee610d4302040995e7806514b11a1b2114be0cfe07b1b7dde54c57fb0c0ee8b6203f7383e910a616a3436a236b91b540daf037401c281bb40e6f095184038c1064aad1ec70926465737fb0c0ee864e2fc037280b97a08eb052f97871371e5e9423d0a588cbbec5e300374237491ba68a7b029f029f81b5406d606d7824fd19968dff07050381af0757fb0c0eee0bb04df181e00f088b77257d82d880fdce0ce2fc037282fc4d7fb02d4686d446d7236cd14140daa06d781b680dd0070a072d837681cde07260951841201e9ee083bb2560774327033cc0c0810264328a39290e4c86c846d781b6819fc0dda06d9819f8befee0774327033cc09100b77095185a8cbf120f63450509a9654ed81dd0c9c0cf3056981648bf1c04b63043a1810907c2f2a0296028280ca286c8467f019f84d4a607803c222ddc25465f8f2fc492a747b1d81dd0c9c284818c0c85f852fde0785bd81d440edc0f2707c503e9c1fc60feb303ba33cef42c2dac1ffe60594244025acbd465ea22fc8178d41ffe606803fe03b980fb00fe603fc59e1aff617e2cc0b48ebb03c603c6c0f280f2e079783cd81e748790682e22ddae0156b468df57f6c124c8fff2ff6180780ff80ffa075703b981dce0798079903e481f2607d807d903f981fce07f807f901fa11ff68f074299016f0096c5e326f4321560156c0abe194a2214c0e6c8e6e4737a39c91b5406d606d781b680dd00dde0705836b80e0006ee0b5181f89141405b007edb79bd8860093f42410247911d654e4bc976004700803e681fdc07fe077703fd80fb8079c0785a12d810bc05b02c2cde81aff6033e8c00a5bb243c603cbc1e6e07904779214c80b796ffe1e5578dabfee5bb207cd03fb80ffc0eee07fb01f700f3804b6050517e45bfd9660abfd8078c079503cbc1e6e0f3a43c8333a81e3c8ef245bbdf96859702d7816cc0b5f02d902d9cbfb65fde6ff137e7add943ffc0f300f9203fc5fd987cd03fd80f397f660e8204b6b7e5040045d523ffcbf84856002b081588158c0ac7074b03b380ed00f1b07bf03e981f4e07d603ec23ecc0fb407dc477d329183e743ffcbf5c0ffa075703b9c1e640f9307d903f9c1fe40ffb43f123c1d1fb685322d7722af865288e6f65685df6afcf17ead096d7ada096c5e842f4196b443206de81454f01544154c05540b34295b44d4b28c60f180f2a079783cdc1e74ccea078f23bc90c180532b7d90ea703b85f61857fdf7b9352d5d483a0dbf28b51a36cdbef086dabc5d0bab45e5dc0a852f9787197245eb90f2932d3af0d5e8e82c90a1221bdc1692edd41222ee742dac16c426b503c15f1682930154afab4298afae4a97a639419f9352d7dc48d6896a3579e12bed8bf42ae815642f2a2fb595a5162fc5a8e204caf3c0723a1c991b5406da0374037781c3e0db394c104b6050501249ab6ed8044d4b0c1b04390a124864a5e2953e95e03852b83ffc16bc5f4544bb01d041d760f1703c603c6c0f280f2a079783cc91e6c0f372f42dc0287ff97ce0be5c8a6603a403b281e2c0f7e07c583e4d1f2e5e852d688f9b87ff810f00e7c0742074903a580ea40eae475917a16e0843ffcbe3807fc03ab03b981dce079807c901f601fcc0fe707f917c741ff68a532f3c216c2f57c193af5ac14b2f8841d281d9e0f1a03df03edaf4149adc4d72294823fd03bdc0f097a0abd085ea22f5196fc8b8145c4a2f4196b441ddc0f0b43ee03ee81dde0fef2f40a16900b6007e46f79a26f8bb288abb02af0283814164d3e25c905f2910a741320fc88a4f2eca23de9bd725e8142d202d7c0fd488eb2e07b7b6910a62eff457901730546a06d4436c217511b540db205c3838dc1c6c58b20fd488eb0b1187948bd3c8daa036a0375c1c6407360951929f1201c0dd246e9a1b581b5e071c03908395c1cbc5ec342d25e7e82cb17ae90a905e9b429f029ec14fc15f2456b5dfa8e4087a8a69f24099907b7a22b5a23bba1ffe07fc03ab01e601f2407d8bc630fff07fd03b9c1e640f9307d903f9c1fe40ffb43f123c1d974a3d8a1fff7a2e1ffe097603cc36b443ce41ba0882e890651bf5e1c43742374d1b540daf039b0385d74557280bb9ca885052f823acbc09733a091009732f0e5df0878b83e49b5a23e6a155e055a5cb705bcb8a10b62bc595ad11fdd5ad10ffd0cf3bc590488025b02828bcf85e7a0fd505b22b34d5d4859716776e2943ffc1ff40eae07d903f6dbc8a0f0742dd012d808028fff2f1921560156c0abe194a21cd91cdc8e6f6efb236a80dac0daf042981ba00e040e1a0705836b80e0016a32dfea28280b6407e86a570c5b4bc96ce1d463d8ec1811d65e2d0208210923e943ffc1ec4850a05298ea5089bc3dda1ffe096b052b82d78bc648ab605b516ff5085c0a0a05b3944a80fd08f626445482aadd90fef879503f9db5a23fbeb6e76bcabc2521061c6edb9e0e390726204d31e3175705b405b582d9a35bd7891157c3039182029820b5047e78372a8e1f4389236a81b6406d4037554ab852f823ac248c1ba10dd48daa06d901b501c8e071208134a0b8244014b00b680b62bc110721072b839785ed60a162f005dfa85b346b684758a46115571e8614f71e86507688ea884f102636cd0bab42e8831fc1454851445f3298685d5a1799195ca02d199707364dc695448597177c514c577c2164f7056bb748b2708132391d1c9487266d7d836a81b5e06da06db036fc1b8e06e8037a0387c1c6e0dda06d982329b85e28df4473823a8228c1005124c88f2146fa239c11d4093f42082254c107623ee15d65dba460f01d501dc4079607c701f581fc407fa2edea1408096c04560b9c8684c3d287a3e096c5c514679dc4a94279728013a45cbd256397650141404b62ed301170bb3e5d612e3901e801e960f4f079f01e180f508ebfbac504f6022e09aa8bb245c722ecf971eeecb410010924887a043d810f81d1488bf453981304d4c575d90a5d76220a580a531ecd0baa432b231780c600f636a312223808ac06a6483c08bfaec3175fcf45410011754856102b102b18158e0ece2a15040045d5225dc12f40f0f422b0223814e61a98117f26c31c2b975c4bad65d6d3d1505261364175acbaca8f566eb48f6a8787a3c4908ac088e053982a1e91ad75883f22a4151ef50cf38d6b0bab427b0a214b99c852602ab02ac80a5c5ce02e3286e55ba028411056b823a815f48ade02b901799ba0c8daa037101bd81be60dfa04dd8273c51a089fb650ba30e80c4804520459a19980c7c0482146fa37490dac071c072782d1d17ce8b870260012d8080084926e48174a110f4092e075383abc1d14a63c0e8d5c7b05d521959ba305d2245db5d11ae8f1745119e6079c4da7040045d522b181f6626984837955d8200220380ee027d50ec30baa432b37435176e0c1f07afaadec7b9c2ea9ba148bba4efb5d074787a98ec7895712d369c36d80dd00dde071b81c8145fc100517568410436a236ad1b5c8daa036b036bc0de80e4e06e3037b81bf60e3e037d039bc133409cf2e7482be915ac05e64310a8ca85d5a32b90ae40aee02f32a3090c48062213fd8be78200a204c15cc0907057d372f11c8e8724619ea36a80dac0621031101ba01c7c0732064d09bb946fc100517569623235a36fc1516a86e8440982b98120e0daa057d372f115ac0aab02f32188575dc2ae8f3e424991756cac7144282be915ac05e64310826d8b95285561474b0d1c5e3e88b206d5024fd0dd008e751bf5bf0544c2374d1b540daf147d2baf9172408e786770bab455f0157012e612a34b11879488d688dd74dc5aa2d51b540ae6048382be915ad2b3e0924865642df02df80ea00edb079303e980fe007f407f7228280f5c87b84679817510d748d77467f01a080cfd70260ec8078a07bd83e698fb68cf31352a66b545cc19fa0924865642df02df80ea00edb079303e981fdc8a0a03d2233cc096c9a7ea50c0e475302010051c8e8e4b4393236a81b6406da06db01ba01bbc0e370390039881c6c0db3146d8410ad2f5c3f83cb5c4c87ff83fed0a641fb2b6e75c4a450527b4ad688ff78699a1a6919fc068006a7836580d4c0a3a53dd0327850f42828acdca4760d748d7646bba33f80d00068206bd836581b3c5bfbb80b069a6e1021a001b3d0d360802892645d5a241c09040410449fa2b5c11d40893041d2266d0be40bde11370b46832b234cd1a6c9ff9467f01a081a3e0d9606bb832ddad170c8612e64403133596b4c204c6e8eb5a23adab6ae16230f290409895f66efab5a23ffa4d4a0d3606bf0c5b9823c35f81b26316e0ca30f3a667516df0b7d8dbeb96c70fff2df707e285d52195990c20644064381779196e8b8b053b498187ff96fb43ab416e0371f69d6b5a21f92b5a21d6a0c9d6f9e0b6005b203c936ec43c841005175684b62d68a25d8097c097e04bf81d041d0c0ebb075f03c5c1e360794079703cd8b79a0ef26de7a16c00b6407926dd08790ade4a1692cc6c2d9c16c607906dda07928200a2ead096c0a0a2d68a25d8097c097f03a083aec1e2e0f1b03ca03cb81e6c079245af81e41a04407884529d98485b796ec4096d6b4608028bab44bb012f812fc097f03a083a181d760ebe078b83c6c0f280f2e079b012d8b734860c2cee8f1e86d501b581bae0dd2b4eb5b89428082ab814165b8b47872293caba88a872ca609a951de4a56d6811029cc3c447e38943a3c4eaba888532dc2810b8779568382656435f4733239ad1b5406da06eb8375ad3ac149814bc0532029803c4d1de48788682e22baedb0c3ffcb5a20756077301e600fb00fb22dab03f6db6bc8526052f014c80a600f764783a3d8916d45b3b0505010ba50c56d64b6b6db573f770fff2cf08f07830216d4110a757521ffe0b6302d803c1d0fc48532b6010fff2da283d890a600a0a2da3a3ffcb60059dd0fc50fff2ca60f0787ff8285c14a65b36452f014c81eec8f0745b516c0d153c055102aa095b43d1b060a14145b3353eddb29820023ffc1e0edb03421702a780aa23a5912b687fe653d43ffcb6001c15294301f8917568fff050502178889444de07bb2192809080ca7431e017990bfc5b13455784a8d2a8f0cde2656393e07ff96c0d0a645b002a55a1f890dd08a0a042f036a889bc0dff0705113387bb43ffc1e0e842eb5f94b8965bb21c999720588e141529121c8e8e4a4393236a81b5e06da06e3837681b6728821ffe07e86d7702d9c783c3ffc0a645adf2d6f22abc0ab412a35e5a0b96c0ddc86da073916b8063af6b721fff6b5615765adb07ff82d7c7edc3ffcb5a8cbb665bb21c9997216b4e96ec05b20fc50e474dc6952a8200a2ead19f459f842b00159015940acb03a503b3c1da40f1a03df03dfc0fa80faa07d703ebc1f6c0fb7040b8206cb5388501055d82adc141607a16ca615f851df68853042f09a9510ac0b5e07cf219f90d02977b030602be919fc06820b3401c491a1e0d260348836c80dd40491446b5996ad04367e815fe0b5e2d3b01f490b9805b005b183bedb5005a1005050a47594622a3505af817510fa08b8705c58171893908cde2d1c132601eae8a5395f104881352a28280cfc8cff4340a33f80d00068205afd97c82d25a7493ef8926822e1696d091005322d3681f410b6566360ba20b2e2d330165115d627ee4429da608717238bd1b540daf039b01cd21afc2828523a8d1242db21a086b9c3bed16ce07d0421716840b4a48526029815a847abc24990ba25a2f24a5a2e1c17164939466f168e01954c99e21afa19280e6c8e6e46d501b581b960e3706e7838f81c8c05a1423c224c80ba0cb5e195c8e664733a36a80dac0736038e0332d18ec1682195c8b972d0aa39991cce873446d501b581b5e0dce038f01cd80dcc071c039d0385c0b588b574647819281996890e5495031d84bfc8cdb4bdd0caa64cf019281eaec35bb25b0aa602aa55b38557815682546bcb403772a3c21afd67e8b40285260299014c01df6d92d1eaf59fd077db67e516f5484ab3f68b5ea4250b6a1f3d060c2cee8f9e85d5a32b9b34c8bc7060f03098184e0cc7033201d501d560ee203b901e581f1c07d607f101fe80bc40cbf2cf0214c81e0c8a07b29959dc430601f8510bd575216bc59ca07833675d0a03653218ac8e5e46d781cd019548b6305b383f691f9e864a24cf10d6cb25a1ec2091059b32acf03f3db3760c56472da39791b540daf036a0375c1cc60dd3039a4acd828095f854d4a8681434101b302cd0088eafdb08532cd821406bf0c31591cb68daa036a05a8c56b22b5b03f0a28280b653cc2ab2e8aeb03061658516f6075103b703c9c1f140fa707f183facb2e80781429902deacc7c1249111c08bf4bb8a22a80ba441950931598945af82828111c57e16bf5a6a583f3365d5142e0a53050515b294d4a867e467fa1a0519fc068003410343c0d7006ba0697035ac0d2206ccb0294c2a1ebd596905b381f9916ec0b63052b82828085c55b324d490d76444c149814bc053007b923d791414042e2b6dd12a85d5a32b9b1f8862e06310318c0c640cc603ac03acc1dd4077603cd03e580fb40fea07f981780178c0cba065f594b821757e185af032991ccc8e67439a239a91b5406d606d7836c80da8071e039101cb01bd4071c0390839780df007122c8083f79b2060f0a45b383f4db2588526029801ec9085d5afe124c85d1057f96459b21e8a0f0b2a8272db23a85d04258024c816b68b96057705a08200a2d6916ae884f057701041106c2d1ab21e8a0f0b2a8272d18b4d2076c840c46852b82828085c559d24d49222511ad437e0802965504e5a272909ac9ef60a6416a34ca90b6305af83c291fa685326ab357f92c78a232c0e7c0eca03b622d7816c60b5f075bb2ae076b5639d08780e7b03a403a7916c60e7e45bd12ed016be3a6eb1ba8752076f03e2c1fac8b6303c022de897680b5f1f9758d3453303a481d960f87642603bdd0a640b7a05afb0e9ac64a1d080ebc0f1603c8b633016c61de209100b7a25da1cd185d521959b09e58552c61a2edab6142499195c89be0505162c50a6c0a6f07bf03e5c0f88877c429902de816be0f864d9c86cccad947e2ab0b657fa2c5523ac81dd60fd265da07848200a1249124cd8892c31221fc08820e96074fa39fd0e9c85322becaa8d4523a85cc2518828381a1e9668067f017511a3e069602e302e2c93908498466f1229511f43a522c280e8e8249224990ed0093703ae23b691daed85a4299128c4546a291d42e6028382cd00d0f42ea233f80b8c0b8b24e42347c0d2c06a206b50363c0da40cde2452a1261ad160b4b0455823e85e069f390763a30e8b0c21d82b0bb5f865ef80548124c1265650f43be997683e7e165d61620ed1480e154d5676b0ac8b5f0fdd1cc9afc3048805b190e380fa207eeaba92f7c943d0853020022ea9b07e856102b102b18158e0e9603b403df81f560fb303e8a2d8c948a3beab06c8eeb07cb81fb916c60784429902de8ab3c732a1414042e1352a19f919fe8681467f01a000d040d0f035c01ae81a5c0d6b034881b3016bc58204293029780a640782ad1109266c0d224ec0eb89c0361c386e8ac03160511d540f8f03c134a507e7412490cac966802db217300ba88b8b02e3032dd0930c8a5445582d28532e22fe16be07ecacd5067e467fa1a0519fc068003410358c1ad6069118dda9f985bd4b0582d202dc8afc08a6603a403b281e2c0f7e07c583e3c1f2e566faba9069106bb9f1c833f21a0519fc0682035c01ae80d2206cc02db259a0f8e4274a901d5c350a020abb055b8283814164474afa90742074b01d481d540eb2a09957b2421e01cf80e840e92074b01d481d540eb203a23480d10a6042e042b09a951cfe977b033f21a05092284904b34033f80d0408d6024201a781a9606aa069d03a3936cc8a4f151f568d8200a2499af4688cb0234023481cf6075e076581da01dbc0ee307759480d123d5d2608008492656895a3cae9257762bb5a202c080c087a043d810f81d5e080602020249c09280e7e4743a118514ae0d0f43442344919fc068003410345c0d440d47068b034f80d4c06c603470409c142608ff048b22d9c543e88e35378030b80c71518a080084924233023381d6e8ebf452b824590d1c868206892edd824922ea90cacd73d59a9216f816fc0f2607d301fc00fe8078043d2230b814ae16964687a34491a268cfe03410341c0d440d7b069b0bd790d7805de42ea2991517dc0bea054f0275827d41001085c0856042d03be80ef00eb7073f03bcd1024867e422b1c46ab9c03be80ef0078403c15292820022ea91ffe0a572b8795ca4ae4e85dc05d702ecc1e9ec38c0b4b234490d0460c617548bb68703040045d523ffcab428561056302ebc0bb407a04b4b222380d108d1252fd21a000d041abd0359034d81b0e3a5942c22303c13ae1392525ea19f2d2d040045d535bd50810097703a001d081d74075e03c503c981e560f3302ec12b1c0ef08a570505010b85df88b67067f036582cd12752adca8e9603b403dec1f4c0fab07d992b1c1df48a5702170282893008a9e02a88e964b4b559e10a4c0a5e0299014c0adba8eb74217439cab4b15a3eb6cc2a780aa3060a175486566b68a32cc1d5e0bae05d98282a51e55ab0ad7a56c92b641111d0f040a0a2acecaf68753c9f2ab6283d7cab3b26aaad7e8baa432b2307c0c220a0aab6f0a0a2aceca188249219590b7c0b7e03a801fc00f008a0a2af4017510aa226a219a925a59111c0c2e21c926428597098b0ad3056a7651e8784ab4f03f381dfc8f6e47ad35a8014152862153c555a2cd1569b6b4d22d9c3c142d9e223d567414152b221cfc8b671d37569342170e7e98bf977cab4715a3cad10842e0f05484c1def042e0f010e8e6a9c0e8b8249219590b8ca5c21414042e1352a1e10888e8ef6433f21a0514e60cfe034102238098222f0034f034e9315511d0acae843c039f03a480ea40eaa0759159a1141426a54340a1a080d98166813d027a18505128c42cd0565942440a8d4523aa7a00687a344919fc0682068f835cc3e3816da1cfe8a57ab41040042493591d119604660467024ac092c077003ba110141d6e8a57021702459ab4a346a175486566b02232c81966065a075783bac175c0bb3032c110140f088a570505010b808008492449323ffc523a8d0f46892344d19fc06820683819f81a3e0d5306af835a80d880d3606c381ab0181e09c742722130016ce2a0507e9328893c840e674dd481b581c0c560a289503d8d18f62e7e049fa254c093084c20409229dc84402aaa08008fff05d301308102484546237049245d521959abbe8b7f03a803b780fe0440503c02282814ae042e0b4b2cd491a1e8d124617033f80d04067e06b5035ec1a6c2f5e689085de820035780230410010d7486bc4d09a33f81a0e067e068990dd8230d5704abac55da473d83b8eaebd10141cfc07822ae9d5d487659101477bc274a9494214cab844405073f03bdc141426a5433f21a0519fc068204470343c0d9808bf4b340115936ac700c3ae4295c175486566426156d5183e0611075382828085c31d914ff04928505010baad642a780aa2166852b68e9641b369683a46d040042493568510f4087b022f2343d19fc0d960b3402d9e4fc42d9e853d567416cf26ae165c8d5a0cf00cf2054f015440aa83a5954a704014493232b9a50a0b5e29e995038aac484680469011a81276049e03bb020581034093303b523b5d0b600b6a076d21d710a6444742a470700d123c845c02ad111d808748c1a1fb42ced0605c8e664733a1cd11b5406d606d781c780e38073a071790ca56e520ccb4aa6831590b0c0b0e0b43552d4293029780a6405301985154e8aa77554208008d964366328cd19fc06820236034681a4c068182195544050501e380fc007c007df01df90f58842e250c22a780aa3111216d4078003c101de01dee4447477b2282810bd52c668141d320f9c8b6a1df50a07032b229cca48284c10f7701445151409ce065ba33398eb42499195cd50d4533029b814de0748078b03df81f160f8f07cb81f300f8285b005b501f110ef8885e050513bad14a6550f43020e94d89bc072443da21b581c16ea5297ec54b10f690bab4657353890c5c0c620631831980cc40758075981e681f2c07da07f503fcc178c0fc747e9a329d0b600b6a07332399d1fbc8f0a46d501b584ca886d4037b038281c0c085315ad82828a5c2d4b903d92294ca9c654b10f79447062db04845d09092646573529916f605c102e101d441e4e0f8a07d383f8c1fd60fbf43f3216c016d40fd743c0b52dd0c083a534723a1c911c968daa036b036c80e040e3e03808217814145240693983dc9149e0516050b113781ebc8c7b053d823ac28a536c81ee48a4f042f028289f66c440204eac5b51af68cfe0687c4348200a1245092088ea0483841084df1527908780e92075503ac81d34885e7599548021962cc28a90e07ce03c701f800f800fbe03a601df916c60a5703ef35238085d06320e6c8e6f46d5036bc1ccc0e4a1d29ca2282d802da81cfc078003c103bdc10bce61e175486566a30a177017740c5e0318032cc0cb40eaf07e323f490b60045c2a0b81fb910bc44741d16028281e9ec38c1cc621a210d0006a62a3103d8d99a08aab75c50a539551545703e703eed0f1c07e003e003ef80e9852944429c19782d81505c08b80492432b22178a822c4742a0eae8b0141454254533814d014d60e8f03c503dec0f8c5242479f2c64474a68e4747252392d0e4c962358ce236a81b5e0db2036d019f90e04070a071b839981bb40e6f0380838d81b660cfe267014a4c1a660f535c2b902747b3c2ea90cacd41e45db02edc196c0ea78701523088ef0f9f074d83c7c1f9c0fcb03e152148557815685cb63a531dcc8f2f47e543e1c1d3c07ec88ef08cb039f03b280edc0eea0769a3b590b600b6a03b623add0a643a3f223a14ff408b83a2ca7f70aaf02ad3ad2a9f22e94d1c8e8e4a4725a1c992c468daa06d7836c80db407020385038dc1ccc0dda073781c041c6c0db329499338070ae9b229444b2090f21039991cce87344dd4836a80dac0daf06ff838181c2e366013642e7310908e8b608008492428082aec155c0ab3055b82838141e0a0b028414eb1101c080f046581198119e073e076501db80ee00774077503b4d1dac85b005b5021780ed88eb7623a133400ec28a730529813040a1cb293590e8d4b85d521959a71a85dc05dd018b818bc06300659819681d5e0eb2077583e5c1fd60fc647e923d3d0b600b6a042f01fb90f08b1d5223a0e63199a0068847b1a1a0014a72aa6a646536a45bd81d400ea40ede079303e2c1f4c07f007f503ef91f9687a442d802da810bc0fd643c03288988e80e666668036a80f5c8dff05298142864c8cbf6034101ee11a2404d11b2db98ca9af81f380f820fc703b503a681f7e0fbb43c701f800f814c360800849242d802da8a4805242299394b84a688843c043d021ec087c0748074da39f91d3c885e223a022ed99a00688474521a0014e604c1069f04ec842f14b9ca65452996998941310e840f1f43c8b288988e80e666668036a81e1e8dff07050294c0a154a7a08008baa42b081588158c0ac7074b1510878b03df8a0981df21cf6075e03b403b8e91c418100c10060a298c239ec0ebc0ecb03b403b781dc652380ed5530c03e701f041f8e0e9a07df83eed0f1c07e003e003ef80e994a460b600b6a292014bb90ea00752079303e2c1f4c07f007f503f2d0f008fd643d22217874a6c4740723a392d1b540db2036f01c081ccc07012253912640f70b857732552e1297494ba810bd4ba21d254b7208794b72a5c88baa45db02ede1c0d4b710e840e96a407075803cd03e580fb40ff3a47104925d29a391d0e488e4b46d501b581b6406de037401bd00e040e66070581c04a57e892e03a403a9c1d368e7e474f23a1d10bc4499225383a2970ae20150e8d52ba453303c581efc0f8fa4710492432b22178a532d2ab4533829ac0f140f7b03e301f091f0eb17c625391265c2bd4a9c1f3e0f1f07e7504c8af430d709c3a050a1c618ca2ca53c504c652d8f5683c8a1e191e1eba94100a8f12877d01e080ef00ef7a1bb0a064c0752876823393e73990a07a4070501055b828380a10520342170214c0efc85bc19faa588dd29c14c8b11d4a0d0b643f1ea4b28c1a1d29a391d1c94872646d5036bc0db406e806ed039bc1b66527442d907c0a918d2718325012105ad549bd0b643efea458526c42d9074ca935216c83f0428280b640b5f219521f380f82076a074d01e381f7c07de429904a8c7e708853204c2283a826548dd0a020abb055b828380b6407ce03e081da81d340fbf03c701f800f800fbe03a603b4c1f8c52034429810b80efcc36097b5085e871f0a5364c50b7b03a881db81e4e0f8a07d383f8c1fd6085ea4070b5ea469446608013a59117f523242d90fbea916a16c87e341249125c07486c09522b42d90ed3a914a14ca1955487d10a605b205af90ca90f82076a074d03efc86501f7a0b64432a43e701f040ed40e9a07df81e380fc007c003a64fb583a703e1a7dac32b915ec8e1f4388a1c491b540daf06d901cd81cbc0e6a61130401457da15f9612eca9a1ffe09be2826147b91f268f9b43be233e814ae0b6a285481f050f54860c029802d9c866a0f8645af02d8c9114cbee1ffe51c0467782ad81574055e2675147801e0e8a5705b5144a816ce0b63a2530cae467d033d80cf80fba07f783ad81e168ff7077783ff852580ccb45b5142a40e6c8e6f43f223d991b540daf0381036b81c940b5e05b382d8c32069bc36444a23588ddf211ea37a0f0b45b5485fa8bda14980a600a5e28da94625a31a85a4a3270492432b22da8889432646223a3bd90d040a730260880540d220d3a069f8355c0d984b6044e702aa909d88a8a02a2032dd09308cce0250814451a9686a6467f01a000cfc0d7b034d3311857594615a2fe0f52665a02d9e4d55461ca3128b6a02d80eff83d6342a43bf42baca2fa4447477b229cc098243a7282f4b4285399417a522542a416c63d6e0802892645d5a32b91ffe515042e0017081d4c0edf079503ea80fe40fe743fb01e0514ae0b6a285483efd1ebc860c05af02d9c0fcc8c7b24cf2cc051ccc8e674477836a80dac06d4038f0391c0e38041042d022b580bcc8ae7250d353d8200a24991ffe5134440f011a011a6046a0773a20580eb88a5705b5142a40ed48762430610e4516ec0c7b196eb26791cce86d606f501c70099c8ad6168d0fff05af144681e0e8a5705b502d9c16c643352894a285e522511c0938e04604230a22ac08a8044404459019820022ea94c8a85f605f50130852602c7e17568cae688214375184c0c2707832295c16d40b6728549286d1f9e87b04306126790e688daf072f031591416433595a70401449322ead195c8bca05e58318818c60632075983c29194e8a5705b502d9c16c650a907332399d1f8e8fd347ef21ec91b5406d6030601b501bae071e038e1437d11de08ee0208224fd15cc090a16b70b46456bb2f5a86aa18100c18432a219634174a0b629725ebd50cb47792295c16d40b6705b1942a4a0a488d6219ac889a85710ca8a1688b6a02d8039fc1df643351d25a282c1de6b1d51cc62343d1a268cfe0683834381a2e0d1f03510363c1b2d39fa0efc8f9e074d0295ca1524be40f590aeb26a79425116ce0b63a14f0a73282f4a188b4b328c4111c43350687a1a211a248d13467f01a000d040d07033f0347c0d2c069c06af835a81af70f561cfe50694597141a1866a3345453902a6814e60a77029e05a599462088e027b111c04daa077a618fa343d0d108d124b9c831ec933c8b87067f01a000d040e664733a1b181b3c2f5e46d501b5886ae8dd706f5038180e380bce1b49aea7a5ec8efe82002cd152d2c888e027b0343d4c84ae5d467f0261a6a5c13065adc3bc916d43c7a14ae0efb03bf2e94d0b600e47577ea36a81ccce45208028bab425f025fc0f10b2dd0f21040145d5a3ffc09104b640fc894085097c097f074303af80f180f2a079921e211e74ccea281703c79a06e85bc996b4ceb4527932d50b6008eb063d87e3814549b2f194f0aeb05bd01830992a8a4f0789b40880f20cca265fb22aac155cc52a11d6cb7617568cae47ff9356d9ffe8bca06310318c0cc40cc6075981dd81ff487b2467d1403d16f4060c978d0fc745af016c80b604ceb4653a3f4d1fbc8a4f0733239ad11d607bc46d501b680908c4a608028fff27db83ab81dce0f9307d903f9c1fe40f6267e322ad80abc0abe194a21cd91cde8e7246d5036bc0db406de0374037780e040e2e06d701c000ddc4fc703f133f545e6605b205af016c00fd08fdb447585a85760c2ed9123d0fff02e893f28165485b205af016c00fd08fdb447591b9448f43ffc7de805b01fb70b7a97474fc44575cbb287ff81f891ffe05b205af016c00fd0cceb47eda23ac18f60a4f27c68f76867d0223a7d8c2d7888ef065e1ebccdb31f7f4f4a67d522bac992a8aa6054f93518230c2499195ccf4627d113e810a6c0a6f03e44ee7849333d086574117008c28d12434102d789f148eab03b901ec10fc285b21932216c01f9e8a4f07ed223ac18f607ba424201928625a329e9ef6876243b533bd90b64326442d80e94d1dae8a4f076d2391d18f60ec743254085a7b2216c864c885b0223ba293c15760ab3062993dad1d16874e474fa3a3997b008eb888b4d6e65ec1361511d60c7b18ff914007b7c1005992a87ac474d0293c7a3c87b6455d82ab818a63e3225ec12f8c1f768b5f03ef30d814d528484032503999123cb1df46d5011d0108e9ed69d64045c277313d151eff386e124c8cae679d217000b8407f207af23efd0b644db345af4ce7865733cb90cc80eab03b901e990fc28a0b02d902d780b6045181fb50401677593bf10c10060a1d29a391d0e488e4a4725a36a80dac0daf06d901b780dd006f40381037b81bf60e0b06ed01be80e020b5e278922058103539429df212a304e793c290b644e2e42d80282dcc3c2499992a87a243d62293c14164b7343db30cbc08748548023a0b96d6554247a16bc4ef6277921d111d348a0b7599076243b5333790ab533329dd80f3b43d62282c0b6405b06fbf14de9b5309264657214d814de4ea70f550926465722bac0c180b7a264aa2a7c149e4ebc276c13b4d14dc0a6f0fc54e978493232b90b8205c226db0f5ea768a3aae58753b289d7e8e8b43a22282c61748c2a5cbb04014493211a011a6046a049981d890ec08ec765e4015226f3d101163520a0b1e77040145d5a159015940e97076903dfc1f540faf26ef0f578493232b909ec4e96429b029b814de0f7f03e401ea99d3a07c142d902d781f0c88eb063d87e290a28ba535304070285758183016f44c954fc50293c98163e1a17568cae673e21790198e0eab26e193a350c192d8a0fc285b202d80c75408c297590687a344d19fc0d0706870345c1a3e06a206c781b480d7933ee124c8bab4657338390c18060803051386c0bcc8e474392239291c968daa036b036bc1b6406de037401bd00e040e370733037b81c160dda073781c049cac85c002e103d791f7e85b205af01f9911d60c7b0b450401422e1393d102c081a05af010e8e01c2d780802ce44420503a2d1d3484ce02d90eb310e9c8ab39c3b12a32717132550f588a4f25b9a1ed986b82e9e271983eed16be07de604c2192809080aae149508eb063d82479194e8a3f145505b22675a16c0730e8a4f055702acc9c480f5262670f5ba5b9b0d705d3c4e1d07b723f290c9478ce11d60c7b14570e97076903ea81eae8f9e42d902d780b6007d0666ba1f490ab40abb89d304014493211709b864df926f321038127c040a020602d789bf60e9a42d8016c81d3e874e5a08b0e7821d42bac94626cb608028926440f811a011a6046a024f024cc0ec48b5e266f32f20155e055a266613255149e0ec765fb43848200a2ead9b828564056503ea81eae8b5e06573373499ae85b2264aa3e79149e0af647b5a387d0e248daa06d901cd81cd40caa66508cab8557815681576096e025c04a8d99940dd747cf236aa64b42a98889530b2124c8cae66d7a17040b840f5e66d9932551f7e8a4f05bd03dc998544db237330b5e999d064a02420c8185ad4115811768d124341135b963520b5e25ec13671155e055a055d825b809702e5b1e5a0c2e999944be35513040166ba1361516be05b2264ab2f8c0fbc8a4f1354b026186c087b6473522ab80c94048406d90c77d123c8dbe0423811d021d410051f76b26442d80eb31149e0fca455703db90c94048421b02a8f863be891e5b2a0211d78ec1005165c162b19faa23ac97cb0eb29ac807ac593222d780b6005b21c2baeb311eb6cd601eb50b7a25db12ecd16be3d6e15760aae03250121076f113361ffe0fba07f783ad81ecc8ffb47cd83fdc1dde0ffe269993255154c0a9f9a910abe179512a38617813080cfca8fe2d2c888e25188343d0d108cfe0340019f80d380d3e9a791026579e4b73820022ea9365a09ce172ea99094de030d105eb2a3f857582d7899d68aa6052783de908b805b002d903f7d0fd484840475911685ca84d2142ad02aee354c24790dd08dd246e9a36a80dac0daf06eb837880e3c0e570717839789a108a0b03d42c75473188d0f4689a33f81a0e0d1f06cb01af2683417446c7f33e6141607a858ea90dc91a1e8cfe06870345c0d440d8f03690223808ac7c16124c8cae457f9165115560a7e029f0332d5eb2893f45cf033980c4006226d19297264c90fff0799233e879d4e94d0fcc8e47463d823ac1b540e370b45384b4555b8c08200a2499103c081f02340234897b0247a08028bab42b202b2c102e05e1193d87d0863d823ae280530a80b641f9a660c05b21daf092645d5a32b9127ebcb426500b96c0ddc8caa4655b26780db40c7a073909aa419968c8e265a817990fa48b5f0fa105b20f210a9e02a8859a13ff20d9646cba1b311b34af4c467f01a000d040d07034f01aa00d480d7e069dcc9d85af8792863ba1eb853f031dc7968aba21424316c17c20bc35139cc356933c4c160fa10e1f15ed4c730b4b21249175486564687a1a211a24ba59467f01a000d040551053b814f01a3e069c0351035a81af60d8f06cb01b481a7c06c606cf0bd79196eae66024c3212911561f3c04e74c29854d4c7182c9317e8200212491754cc570b4b2343d0d108d12467f01a000d04067e06870347c0d380d7b069f034d85ebcc42b04e70177961a20bee02fb1308c40942a2c0a8c0a872616a100109248baa432b2343d0d108d12467f01a000d04067e06870345c1a3e069c06bd836581a2c0d27069f034d85ebc84986215832dd97d8088b02ef22e3809c2894642fb0130811c4881244538108516be11fa63ab3086153c0551982b08eb6603431f42e20223886ae898605e789db99062bd5540c410010924cc174699a1a6919fc0680068f834f8658812629812bda20b890c7e2cd09ff912b6836591b2eaf77467f01a000d3c0d4697eb07b465fb1b978200212491754cbf804092229c09a408bb4270a222c130c04ea024c2bc350d208bea03402f0b82610111196fc192a5b0c10011754cbe944d30134809c02f0d440922f3d866c269813dc30d55e1b0400620121385114e60ae105ea42a863087364737a36a81b5e0e6607251267876fa0fbb45af87dea19acbd18374237591b5406da072381cd81cd6c17e2d2cca3104470343d1a268cfe06838347c0d787c7236668ab3605d0401449322ead195c8c6203d92aba11ccc8e6b46d501b680da80dd706eb05a8c25472da2880a8abb95a30b2e95714ab81eb50fff07fd03ab81dce0f3207c983ec81fce0ff207b123fed0fc4853005bd12e5508028926455f0ca510e6c8e6f4739236a81b5e06da0374036b80ddc16a396d14b8825c732dd90e4ccb73436d036ccb51c3ffc95a20fdb65c482d7c3f44c070fddc2abc0ab40abb0951ab96c796806ee65bb0a3c182fc5a59111c262d46892e9654c84868204f7034d8270c2ead18260c170bcd040144932391d1c94872646d5036bc0db406e806ed036cc092084914473011d0aecc294e5aec183078f42dea58752871d4a4c7592054b30b139d4b1f65a4c465854f059a13ff20d964366236695d3404e4467f01a081a0e2f0d434f0352c0d480d3b14b42c13c509cc99162da868206bfa34480d220d0a88f10656500a92cd11a66869a4ffca33f80d000a8a034e036581a7c09ce21a50cb7820022ea9813a84e1574d0269c5e1a881245e78112013bc869e469f234fd19fc068003410351c1aac0d4e14b70aaa85398130488cac3a721bd2343d0d108d125d2ca33f80d00068206a381a981a6c2e9a14b72f0d85d5a32b9184c0c2703b903fdd19f405322581862a8785a2dd877f4396d1cbc8daa06d781b501bae16a30951aedf855d02af85dc8403a0924caf31755049245d5328c4523aaa35255d0343d1a248cfe03410347c0d2c06980351035a81b1e06d2069b035cc959205b642e601751171605c624e421261914a847c0455823e84ca49f3902eb0131255cc1e9994628bc6546f0d8226965a8e0bcc8621513112a31330129f0193632aa16be05c4958d0532880b0492548ea9e8053d00d0f4344233f80d000d1f06938126108dd286616cd2ade1356138619f4c10a16c44ab118b709ed14c06a19f885f0d7b467f0343c4c069ed217548656462f018c2553c1a9814e659064bde0a73050f2352d0d4c8cfe0340019f81a3e068886e54a9843fd03fdd16cc0b6287690baa432b240991c8e8e4a4393236a81b5e06da0374037681b664465462f0317c0f0887fe4328a4a8c2d464a7c036421b291eee8cfe0683819f81a6ec11e124c852e5cf904e444e3a1181130f0de6175486566536817790c6c49870328a1751190e58320cacc99c432202e685cfe194608008baa42b081588158c0fb305d78176a5244164808028ad314740d09c57bc1f390b6805b002d901f711f3e85321d29a18200e488e4b4b11a1b581b6407011d25a2ab814160a73716f2a3516eac9598306014c8a8842ea994308bae05d982dac94688aeb94790b671fa5291d47ff834490d040d3606c38303c4bde139216d43f1a1b2c9679941304004249236590d988d9b467f01a081a140d0f034081a4808c096930230aa43c24c453e5521b0d7e0a0c16a6942921ee195d0a4656e78caa85b507e186491b6a829d321a85b54a118657237e80e6ce05e5d6408ca6508046485b1c9a98200a24990894089708230410859385a98dcac100109248d9743662366d0d0006820685034b80d020692024c211e8122c9e90446d022b8409410010924c9f224ea21198119c614a08008492432b221e810f6087e04030101008bc8d0f43442344914140cfe034001a081abe0d6a06cb01ab80d640d36150502c1d17160cb745cd01641163c8c3b15c7040045d5326a912ee05d81778228284c708d364341034482d26a6060ba524e6546a0d0f43442344919fc06800341019f81a3e0696034e0357c1ad40d960343034f80d5c06b20363036781a6c065653d01217491128c7204891229643441d0814150f9e523ac89f4687a14e814ec0cfe173310c7d9216067e24904939863d814c0655c19590ba88b8b065ba30ec19140a8a19c50bab42e8839990e688daa06d781c881c8e0736073b039780ba005e643109be4832b2174817340cb7453b031b8185619a208008baa42b082b1817760e93076702ebc0bb4042e0249219591ffe0a0a0b4b222381a1e868846892344d4bf48cfe034001a081a0e0b8b02e30347c1b2c06b206c381ab0196e849842c22303c151c273444eb8aaa82492347c1ad4495142e30b9ac093088ab163d049242ea22e6c5cc48498422325fa8200322e10ba88446035d235d90d78aa35467f01a001a0e0550033f0349c1a260946422f2235d498410010cac8fff065ba58511b2c8d974366222ac19fc068003410343c1ad60d8a03408a47508bcc8da4503022280b020c3f440922b8858f4100109248baa468f81a581af60d96024c222ac151c2946242530d411024a957061d822280bbc845e42b4013192bdc12490cacc8b3245c3231d19fc0d0f068d0352c523a854e02a8123cd19fe8681434001a081ad60691036601261196e88ab066fc8da82002124917548656646c0585109308cdf034821a450d0006820346035ac1afc48da422a0204911b40916447fa3228146405de4263050e822f216042c8410010cac88ab022f222280b020812447987a411a5c8d2f43400341c1b2e0d6e065ba337c2c84124917548656468f81a581abe0d6a06cb01261196e88ab066f8a5180b228bf215c705d4435d233f80cfc0d1f915f0492432b22e6c1734584208008492424c22e6c53d085d444450a8d51024854e53b1049245cd017510b8c04984455b20d948ea9e801a1e868846892e96519fc06800341019f81a3e069606a3836580d0c0d270353034d852dc278721f5a652846b02ea9523ac47013d00a8d41a1e86884689233f80d000682033f0345c1a3e0696034e0357c1ad40d960343034f80d5c06b20363036780d1c0d36242e824590bbcc3cf04e3a26aa433d0d4465bc2ea909a805f802fd023fd17369ece1754b2ae0cad1bc342d243fd8200212490cacc84f065ba2e680ba885c6024c222ac151c29e304092262a426c2e2c1856a942879e9cd21d1e042e8fb70492468f8c33d2bc433bc0ab047a923ee920a8096d20e21ffe0f07452d0ffb860b483b860b0314818960c4f06092f0a935c89adc4d6a294823fd120ad525848184505010b80f040784077bc7f587ffc7a385d5aca5118f607364737a36a81b5e0702073301c001c940a2b428a228590c94065445ef0304c2f3410051756900e467d01cd91cdc8e6f46d501b581b5e0e1f06fd83928204c0afa4b43a2b5815ae062602f3210410be8083b135c89adc4d6a294823ed91fe814151fe21ddc8b6b1d6f47f403c101e1087683c2e08008baa45b583fd80ffc1d2713d00988588e007a84687a1a210bbc89b6027f233f80d0004e6033f034f81024a99645e7b0e5a3ed233ea1fec28298dcc3ffc1e0ec7b823eaa31ee3d143ffc8fa432948f450401439b236a80e040a2b428a220bc082088460423817440e6c8e6e4737a36a80dac0daf071b839e81c160e3e038011d5c8ea80a165f7b0cfb87ff82bcc16d60ffb594a231ec0e6c8e6f46d5036bc0e040e66038001451892a19521ffe0dae46d7839bc201c32940783a2dac7fdc3ffc0910473f23c021b511b5c86d846d5036bc1b6406e8038101c281ccc0e6f0380824798e82848406778403865280f7643fe01d581dcc079807c901f601fcc07f807fda294a35b41005124c8cae4b518588c371e04914e0a84cac0dd08dd246e9a36a80dac0daf06ff838280e3c0ddf070301c701c2e474142ac11d448eae0ccb43390338c8ea88b5744838120809080410449fa2858144c851444198166a196c32b919a40cd3168f0cae43390338c2d74100517568cae456b02b5c0bcc8410448391d08142c0514463f02cdc199686720b59064c650b472b1c25c70282b911ce42d4616230248abce6377c2ead0da88db353eda36a80db40aef0374038dc0e4c091e42f322d4818fe2d1a8e3446b0235a25a8d08640436036a2bc712c640daa18bf0cb541c3e0e56219c82bd915acbd020802c6dd0b1189f6c09229e520995840980dd08dd246e9a2be91b5406d606d782b5c1bfe071e0391038181c2e0410455fa241e37bc3ffc0ff80756077301e601f2407d807f301fe01ff68cf38d6f09264657217448dd00ccb463f0c97c2a9416ba08028bab42b902b980bcc8410463f9d638657219d80ce816ba080289264483812080820893f42e40226e196c2ead195c96a34219021c80af40578036a236ad1b5c86d846d9a36a80dac0daf06d901b680dd007020385037b81ca40dda073781c040e4c091e548c21210142c0514463f031fc199685e6454b033ac0ce86d4e0a5804b6050543b48b1189f6c3ca410262d0f0872176b90c94183627db0f290b9e980ac259c155e097304b7012e02546ae5b06eba1bb11bb48ddb4377236a80dac0daf06d901b681b7e06e8037a037dc0e040e1f0717038dc0e40072a072d837181bdc0dfb0705838f81ca40e5a073b836b80e000df6073911860123e88530b518ad6c8b9e0a0a07ff919d48ce60ffb42da07e283ad216d03a64100108028bab6317a1788177c142d232b81e380fc007c007df01f911f8c052c218c218100bfc0bfa052502858144c84c004178bbec4e688410441da90ea32aa16d07fb5194d0b683e6a195c85d102da01ff81fdc079c057f918e41996968a431002e5c0b28062c551a8a47518540d0f558b233f808ac214e03510363c0da41e442e090401463f028ad105e435c420822278186c2eaf5774a61a8200a2ead8c3c05e6463f828ad0a28882f04cb02f8817bc0a1642082273c18acc32f021225d385d5a32b9184c0c2705df8183862b42ead195c8fff048381210123432d2450b0104461340a26428a21300099804ca0264031f8141445f0460f03098184e061403aa03b880f2c0f8e03eb03f881fe487fa02f103fdd18ac89bb06798183909fc0aeb0f1387a685d5a32b90bcc89cf0665a32588bce885e22d145b585d5219598b7e86200b4522e5c0b5005aa14650168509b80b870603a1810204c45d242ee02ee819640eaf03ba45b8a2e0917348b908eee42da0ed382002124910f4075a429627348a16917110f1c85b40f39065662da232da1c043e690a58a49e1ffe07fc03ab03b980f3007d803fc45b487ff916d18b2e1ff215fe57ca0800c59a22d1116b00fc8852c21d6abbed49843ffc0ae42662057d2409851940ffb47a7214b008ad0eb617568fff02d402d482d140cee43f1217f057d43ffc0b680ffb4b4522bfc0b5057ca8aae091e4248a241c0904048407bd2293c8b040abf4385238591b5406d6036a0375c1bfe0e068a510401465722a188adc8daa036f01c080874bb06441781c0114568daf063f039bc19968cde054b01ea16468e98208028926465721b501bae0dff039b01041127ec5284208812801c0ea9f606d78c5b40de037e345c90332d19bc0a961c3587a88493232b90dd08dd246e9a36a80dac0daf036a0375c1bfe071e072381cd80dc00ddf070301c700e740e17071783978157ec528229a014516d5e0a164665a2a48127ec34845c9030d86d270cba17568cae42e8831f818fe0ccb42f3219d00cec0ceb02d722fed06dc1005124c89070241012100820893f450b03de9082204a005132293c53ec04c018b6b80985d5a32b9184c0c27030a02efc1fee8fcf626e9120489c088eb063d913a48a0086e846e9237591b5406d6036d037fc1c0c0e6b89330401448f21245120e44f746d501b780e04328608750401436a037fc082084181d83238190e0886d6036d0399c1c760ca745a98b46855784a8d79680dd746ed236a81b5e07020380449983d82294e232d1101c7ac29c80ab40aab225c81ec114a644c703dd212100c9444cd4374236a81bfe0e0a02853a94848f2239c648e8daa036f0399a253ce980888007a6604ea181062da8c5646bda396d19fc0daa0687837e88862118211d60c7b053d912511bae8dda4dc7a36a81b5e06de037401bd00e040e6603801129c86b80a16145504014242019283f34891e4653a23a81674043a42120211c16b68a4a596b0e3f8475831ec194e851443250a168493229c80a7c093f4241024791ba68dd646d781b681cbc0e6b062b2329d0c08064a03dd2293c88b6bd3262da8d7b46bf235fd19fc068206850343c0d22068486e50532759906de6239439e83742ede11b540e4774a7040046bda35f91afe8cfe0341034281a1e0691034210dbc2304124914e62f5e426081a0809c8a734468901a4471b07fe671ec7fe608028ab6055f040393cf887364737ab9511b540daf048381ba00e040dae03800ec18208459a10d98868264c905300299077a8242091e852f014c00f6cc1820f5904004249234cd1a6cb8f6067f01a083ff2867e068f834480a74a44a2d260461444529f6822909ff82e4383485d521391138e84c4650f0baa45e98c355843c138608028bab62060272d139495fd220ba36a80da806f61b1f0c2f4082084de420e0301857d41ba01c6e07200248a4a8d0970096e06ed2cb491b5e071a36db0def437c236a81b640dd7037504a8c248ca8de194414ca1bc42ae979ec138513e684ea04e98e96445dc640d4d7226b7135a8a520165c050487e90f9b45b5877c949610eec1ddc0f0b47fb01ff81f34096b021743e894a30a73d08d8251a8704088e0b4b2343d0d108d124689a33f80d0006820683819f81a3e0696034e0357c1ad40d7b06cb01a181a7c06c606cf0bd790d780400424921959365a26d504e709bc0196e8b9a02ea21718528c049844092a10c151c1e90426110d5d1224a68a19e60b6b075b81e080f080ef7025b10eb94f401e27136a89a954bd222fe6d78cb1a86c4cb1a0a600c7b1aaa232ad15670d660cfc8d0652b6a33f81a0e0d3306a58bbf11a94a5ba0dbcc38b1b7d0400424921198119c08cf03b0a245914e604c119028d1b822b263883ae22d9c76bc3a3d8dcc1e0916c61fb263aa3d3e1b540db20723839a8a7cc36a887088e472c070eda45af8ed783ff4335850582ea90cac8c1f03080184a1b9c2ddcbbe50dd4200410784094cb6116f4c2a608a8a43a08c0c31908c3436a1e9704924230b0db8b174c7154984100108c084614453398898ea8e6311a1e8688467f01a005e128d3e301706820689046082dd4320865722dbc90dc2359980ccabc200c14a80a503d4a1cce9b2e14570baa42ef231c817d60bea21a822e2d967c1959196e8b9a5e070b8b0617831ac334430bc0a78276a0a826216080286ec46ed2376d0dac0daf06d9037ec1b5c0df65d6f0e4a59142555837081bc0c28431fc18fc18720e0007064f7d0678067902a780aa20aa61d2cb0b082a42d49844f823b84a943bf916d43eee0b64faca0ba2165276f03b6742ad3b9983932588d0db40db356b70b9a0ba93b7876cf0d0f4689a33f81a0e2e66035e05d482222930824922499195c89be216ba2aec155c0ab7050581e8963aa398c4687a34491a268cfe03410341c1a3e06a206b50363c1b2c06d2196301af02cd007e46170a19980a780ccb5d2ca2a2c150e049843db21280171c064802ea22e5c16bc0caa4733236a81bae0de2038f039d8127e8cee4310017306d181f7a09248656465ba151874b28a77024c2b99811541f3c6509040060c981df985848a9e02a8859a13ff23a5912b68366d1a14069221632118508c08826526104e1420030874638a204a16bc419703f222d8816cc42434699a1a691a6c8d37467f01a000d040d07033f0347c0d2c069c06a38357c1ad40d7b06cb01a181a2c0d3e035301b000d8c0d9e06890355c1aee06ca18b71095808008492432b30a18849085d202e302e2c09308470065ba2a38848a8c2e214382049115c1e904d0b820fc139c0b1e42c089db822429e4824922ea90cacc27702ea22e6c09308b9a029d032dd2d180c6b02ef219450c888be60800849245d5219590ba405c605c581261196e8a8e21302100884b28baa432b217580c6c056805718194517b68cdf02c0058e846f909690c6c065142882321c509c2ea90bbcb2ca061daf03824921959849284c421242171817160498465bacb28151c0651450d0aaaa1238b9882ea42e2c130c32ca063986518200219598438422a18b70a545138e84c22116020490cfc8681467f01a081ab60d63035d01a440d982a0a02ea22e686b2232de175489aa3321049246bda35f919fc0682068781ae80d2205d445cd9d1484d381348547c27b84e749a0c200410010ba441b520f9a1008840ec21204e3ac5b90b8ca7da08008baa420f020f8084004d204d5066410924865647ffc1fc8200212490cac8fff0270a991452a2841e041f0108009a406be4340034b81ad60d8a02c8a30fd0ce005c64aeb040042493071d1af686be46bf235fd19fc06800341034281a16068a034f01aa81a640da6069d01b300d08081242610138509c8a645064f8171883aa8498590732628249219590b8c0b8b024c211c0196e8a8e0671211201056858204eda27bc4e74100162dc295144e3a13081024867e467f0362c0d90098605d5219590bbc8bf30328a333c098231ce08008d1f434821a4519fc068003410358c1b1606c806b5836280d020d7e18b70a545138ec1a10409220993d7c10011754841e021001348135405de42f6019455cd216460c9c05327a3d0892053b894682440b9210c9c418b03db2297816c640840fbd418905b187de82d2102610aac053003d63055014e604005d7a27fe44ada416d467f034681a9606aa20ada2aa911b4166844092365d134e06800270ab6c90d50050c62d9040046a7836582cd00aaa46ab2355d0d000682035301a3882b688da048902049134e04e142860a3682002245911ec081244c3813850a30143a09248a9a054f02a280a880a8703d1303948292049845af4130820022ea91a3e86904348a33f80d000682068d034cc1a9606a8034081a90813aa96e1786abbf117dc0beb04c38204911ec091642860a3a820022499195c84a00236024fd8236410a4723a1c911b5406d60733039dc535e40c64665a36590ccc0cfe12c7c10e820021959195c8e5b46d5039d8535e0ccb4333032dd4b1e0d96467f034681a4c09165748ae9c85d522ead0cac8cae6075233f81af60d96065ba1998171c0ccb464781888173c0c564677230a81cec8daa0733032995a2e0c6702f3219a10be80d9f42ef21a0809880d4e0a230d1a069982459146604c109c3040042492375d0dd88dda46d501b581b5e0e5b0733039dc1c9440b7024c211b016ce0fbb45b7903191b2c86cc467f01a081a340d4b035501a040d48091654d4a23d9821c1959195c8cb7433302e3819968c8f03110329918ac96b00633830a80ba8a1502d110bab432b232b91a3e86914349233f80d040d0a06998352c0d480d9b204eaa5b8196e8b5e05b38bc350ccc0fbb42fa0332d0bcc8c8f031e0ca685d521391138eb047426238f18657302110aa40a5705298293c7ece877e43d621ed9155605ba032502a4c62948ccb5d29a31dc1c8ea9df194f0a0a1fb3a2a1815560aaf1fd70e94c80f49ba942dd3f5da03aa385d1b5e07341faf154685d53011d179c406203d12bb751a1e8d125d2ca33f80d0406a206bd834d80bbcaf685322a269817d4cb42124c8cae42a502a580a90093f4665a1ed90c30063a202a83eed80a0faca16de0b920aa3219b95078399e638c8e664733a36a80dac3b5006ff838186d921eb2175685e642fa0fed17f60849245d522d9c1f768b6f0b158cc5c2a8c8e664733a1cd11b5406d606d781b881bfe0e120394039d81bd40e06038e01ce81c5e3fd35ff72bc350bd00bd31ffc01e89801804e14699a1a691a6c9ff9467f01a000d040551068f81a881b1e0d9603690349c1a7c06c606cf0355c1aee0a77083718b18200a2499195c84d0026881ed915260a920665a24fd18ec0b92033721890235685740208222dc5a760893118f040042a40da6c0f6c87ac453987ff14ada20da44d3b3079ff5a15207f281eda0f44af684699a1a691a6c9ff9467f01a000d040551068f81a881b1e0d9603690349c1a7c06c606cf0355c1aee053c190ba22bcc58c10011754bfc303d12bb751a1e8d12467f01a080cfc0d7b069b01779659a8baa45e9bfbf82a40dab00f6c8a167ef50cae42e88bb751a248682069b013850b2884d11b948bbd43db4fec116ce0fbb45b7b55483bf216e9e034391d0e488e4a4725a1c991b5406d606d7836c80db406e806ef01bd00e04070a071b839981ce60dee06fd839dc1bb406fa0380838d81b66fe1a0924af5e57a62df840d041ff943d621a4414ee0c7b1b4d8dabc093089530a993f6f4302018280c103f7403bf2fd6d16de393e03db2285813a43b5003d6231ec0a288a27447784ce82dd0fce17660b83d1e7207a2976703eed16ce077e42dd0a8f8768e1eb23c8453e67eb48dd746ed236a81b5e0e6607250e94c3752b1c605b781df916ce3eee7de4860403050182074a68e474392239291c96872646d501b581b5e0db2036d036fc0dd006f406fb81c080e140e660739837b81c1606fa0380836cc096c3f3744298fce52546f8ea7c7485ba4cc13ef907dda2dbc7e50077e5aef04a8c5cb6ba651d710e8b014e40a1603d62e15df80c295c7e480abf45393d648200a2499195c855a1f89ae49d18f609cf4653a323c0c940ccb450b030d865588a275952b90183d6214287dfe291d45d52343d0d108d125d2ca33f80d00068206a3835ec0d4c0d3604e3aa5b9f7bc1e897a40e2460aa20a7613d009cd1098828184ca50b2e1f7abeb2974c05de83250a4a82dd3b3082dd0ad653304fac41f7684b61f6f2fba510a63e3a42dd09951354cfb7c16ce077e42dd04a8c638cbb781db3af2d114e4efbe16bca8fa0f588a5305af032b976f03ecf4723a36a80e140e6207330996019568641466bbeb48aa3239990e688daa06d7837cc1bf40dff0705039d81c2e3ec1442989951f1d4fad114e4055a1f5d01e89402a3eb50f6d36a204e78f9317d6a3bd90f6d3a657d650abf5dcc82d9c3bf42cb816de162b0a690790829f2b5545dbc0ed581ccc8e67439a236a80dac0daf0371037880dec0df306fd037fc1c140e27038f039d81bd40e06070d81c580e380e4f072b81ce81c2e0e2f1f1c81eb10a140a53025b0f8f07cee0abf57590f90d09ec3e7a062b2f9e018542eb54260829cc08a4294f08c105d11b33859482e8bde085390156808008401449322ead195cbe3c1f29ada8814fe054003d1213a07aea093f4665ae2453ff2256d05cf0323c2d140cee42f3218904bd00bce1786a99150980098705f3a13d11024841a5e9b09cf1f21af9317b2c077e4b512ad65d0742ead3ff21ffc5d7f2ba6809a02f0d427f22f3881441e897aea20150ffe21ed909a0064a5bbf08531a08810b83bf431ec7c643e3403bf24a8db30425ac085cf8ba14ae0a4f03bf2c7fc3db4f7d515340a9e1f13a15687b4a29180efd0bab465721744157eaeb21f0caf77c7bcc0ccb42740f7740b2885e6461ba02c8200a1249124c865646572f7dc0f44b1d50543815181516398c43db2343d1a26864a067f0341c1a3e0d96035e01261196e84a005c701998127e85d44665a256c2d60a5d24525210a10a442ead0ba2f7ba175685d11edea15685d643de15ef30f7ac0bcca8ed0b2906211aac2bc7d11de04da4d490cae42e88f77c199686227bc13ddc0f4535a90b2905d1195685948619aede8249224990cac8cae58ea8e6311a1e8d135d2ca33f81a0e0551029e029dc1a3e0d96035e0b99809308cb742ea2254c19bc0b87049fa332d357cb693057f897910c3015ba124c8bab465722afd6d3636914539014f814fc07a24ffc895b4127e8ccb57b422e78191e062002f32da30179c0a161786abd51322c2499195cbd965b4d814f814fc369143d1224fd19968a8705cf0323c0c40368c0f6d07ac42850f5d509ec36a204e7813047b1a8b266d0b0bab46572f619177c0621062b2336830e42ead0bccbd4445e70bbf15e1a8cfe1322a1a701b2c069a44e701a001a7c06c618eb230bd92e41249124c87a25e9022a1c151605f4064901ed95bbe8a4742680242c5b64893f467f012812c8418101834060a03040e94d14ae0e474392239291c968daa036b036bc1b640dbf037a037dc0e04070a0733039cc1bdc0e0b073b837680df40e6f03808f5080f58bd440503bafe82a702a79ea04da6c09d0e49e0924865643d6214287a4084f602608bd7909c886820699a1a691a6e8691069d034fc1aae06cc067f01a001a0e09ce06a381a981a3c31d654d4812610a880a8e117ca333865bc1e897250f13a195c84881e0301f7916be0fbb5e7021810183406081d29a391d0e488e4a4725a1c992c468a0a06d501b581b5e0db2036d01ba01bbc0702070781c281c6e0e660739837b81bf60e0b073b837680df40e6f0380838d81b6612a302cb0e0f40f44ae9e1e720b96d71800a7203d62142814a638915e2ba2a1c0a802e9b0f6d0a8605558e12c708e1eb20ba223564b158d55176e02b5905050f2b8797a8a8605578f31d1ccc8e67439a236a80dac0daf06eb81cd81bbe073a070b838bc1cbcde96195c8cab4655231ec18ec067403d62332d14a6213278e52e5b1e5a053710e6c8e7246d501b680e1406ee5cab0e66439a236a81b5e0dd7070bae5585390156815563c300b0186f7c78b83c861e4f832ad39b80c7b03db2e15c76a01eb208028e664733a1cd11b5406d606d78375c1bfe0e0a071901c200e380e171c6001658789a07ac42850104114a6084704230ed400a441eda195c85d1053d815000f588a531e39a39990e688daa06d781cd81c5e0ccb42ca230dc18ac86221e3887a28e6e0ed403db432b90ba20e66439a236a81b5e06f606ff838280e6c0e2f02850332d0b288456061b8118118aca572031003399ac7c1744788c873446d7838bdb1fc1005139e3c4d02082b524108e084603d121488150e1eda0802882e020c02d190b428c7612ef854285d5a537119568caa4a0f073701cdc8738431e031590f6c86d606d90179918540a8706fd837d80c0407a25726aa3b827f41005195c8e474392239291c9691f246d501b581b5e0db20615033680dd00e0f0385038dc1ccc0dfb06ed01be81cde0e360665a32a971800596032401eb10f6cb8571da822a1c0f44ae4d5483830dc161c058602082cc2108ec1686195c85a41d7903eed76603b781dcda29c80ab40aab1db3aefbd1c8e8e4a551f036a81b5e0e620733039bc1956a658066b864198e606ea477988e66439a236a81b5e0dff0705038c80e3c0736073b0385c74ca0b2b1bb401ed90f58b85705050ed4117568a871c7b01e896d4404c1174d0bd3109c2af0d426802f382050bc7e0802892645d5a174419568caa4aa32edf46154864a064901cd91cdc8e6f439c2e15c0f6c85e646d501b581b5e0db205ef82f8c1b7e0e2b071701c801bf60dae07150c8b456b20a0a1dd022a1c0f448594548421058129c04104227213c16a4c17444ae4046144430a4202ca4ee64772ced9e155e12a3572d9ba99dc68b96c157e870a470ba36a81b5e0736039a154685430ede5547c1ba91dbea39991cce8daa036b01b501bfe0e12071901c781c0c0b2b761d0bab4655a32a918f4468e76e21eb20dd08dd646d501b681c8e07360735954685053b6895ada1b511b5c8db346d5036bc0db40e5b54b50a5376c5193e02482241c2a5415442a8d0a7302608ed403ff207b642722991409082f0d448f231bc11ac836a1bee86fc46d501b580e6c0e672a8d04004539813043ff2256d12b909a181024844408c304004723a39291b540daf0731039981cde26580655a32a918ce06414325019980f6c8a73026087fe44ada20da500509a198284181074a68e474392239291c96872646d501b581b5e0db2036d01ba00e04070a07058384c1c7c0e7706ed039bc0e020e3606d984a8c1656266045050ebf5150c0aab1d8701eb114a6ec02080289265d8301041108c37f5448f2152881d41005105c082f048f228990908285a0f588a730260b1bc972da29c874ca37681c2b81ed90f58baf45c7b2f4c8ffc895b5823c2cb8747e05b6435c235cd19fc06820689011701414046142302e8b00f4488a7045536388475814f875aeba534723a39291b540daf037401c281bb4a462124c9e420b0186ea42ab0247a5cb63a530a7ca6ea40e6892a351e504014493216c816d405b01d25a110008820742074b01d480814040c03a7239fd1d3e8a0704df0ea3174a68e474392239291c968daa036b036bc1b6406de037401c080e140e6606f7037ec1c160e6f03808ea4874d6855a04b9810e8753c0e8b4529ba9a863d823ac0a28a8dd142d0e8b42850e9c11534201c0747219280908291e150c0aab05578e4f87096385774e11e420a7ca8d592c060e66439a239a91b540daf06d901bd81bf40dff07050385c1b7c043a44b98e9ad150c0aab1d3a03a2d14a6e9c211d61b33448f2147850b43a2d64c88a7303410355d2b442afd14e43a6507472293c74c080de0c9404840523a24790a24142a150e3223426887fe42cd089c7591786cc8687a344d19fc0d0706cb01ab0ff9c58d05d5c32b91ccc8e6746d501b580e6c06fc3c9b0492432b2e61d0b7c0b7e079303e98195e078047e5a3f591414e8ee18341e420b1586ea5b03426f808b83a2c1cfba294c149e07ae43dc231ec0c9404841ce62329d155e0a9273370bab5d07218280c1005e64723a1c911c948e4b43932588d1b5406d606d7836c80db406e806ef01c281c6e0e7306f7037ec1cee0dda037d039bc1c6c0db30951b83d8f21053e563981ba907332399d0e6892a306d501b581b5e06e206f9837e81c4e0736073b037a80e2c0e4f039d0385c1c5edaea080087a45ce7a1810181c316d4f21053e51af68d7f4b0186ea41ccc8e67439a233f81a1412a306d501b581b5e0d0f06a581ae81b16068406ff838181c2e04614230217510c7036600453815440f5c881244c381048288ce6a4739839920f71064a02420e6d51ccc8e67439a239ad4ca88daa036b036bc0db406d406eb837fc1c140e32038e0385c1bac12a30523ae30028542ead194e8caa431e018200bcc87244b11a1b581bdc0e0b174f0a4a85d5a2abc732407b84549019280908399b1c9f2329d19548e6f431e0182175fc24991ccc8e6b46d501b681bae0dd6049fa239c48f41344138eb65b069b21a081a2404004230a1181114e044410250bab5b260df7d0c08060a0304017991c8e872447252392d0e4c8daa036b036bc1b6406da06df81ba01bbc06f406fb81c080e140e2e071b839581cb60e620733039cc1bc60dee06fd8382c1c260e3e073b837680df40e6f0380838d81b6638165c6a83bfd0ef00efa05050e450722a04e80779ae4b5150c393e077b21344138e8d334ffca33f81a8e0d4f1ca001de914240c7b051ba1908653c29d80a74e4e6195c8a9303250332d18ec329e09248656477b2e3d51a668cfe068f8365809308cb744a9833782a64e49c0a14077a5c940805477b4192996042499195c8c7b0653a323c0c940ccb450b0cab414fc32ac4513a2afd128e08ef1759022783c98133a09ece442526a8a4f063d8d6f477b41005124c8cae5c7ba31ec6d368ca742ad0323c0c940ccb450b0cab1144e8947047781300127e8410427229cd112a6083b0699a33f9b1c4e3943bd41511c76c2ea9608e89c7558381a1109a80d0a06bf85de8699a34d919fc068206890118108c284546c71049245398bd79098206820272234480d220d3a069f87fe5139c04ec44458118112ae1262254616235aef0e0f409d0388b453902aac7180050a05050e30c716e879143c32c2b570100a871e250a531c2bae0207adc100518f608eb148c024790b2c084605a32106020841428716087a043e8a3d59701020151ed538a907ada3ced70102f6847a922a1cffcc1959712e26a107a3a13914e68b80817bb8d3211a669ff942220222c0f3c8cfe134122a280c2c32de71228a9e054382a2c098232586483040052b687fe409c889c744c3b0ce855fa2a187096384605050e13970fe387a535003d5914e60a536379040045d5212f01e1e8a533ff9092646572174470d2093f4473824796fc6848405c9017200a98861c0675816503164bda164687fe608028926465722a5c090404b20549025881996891e4333031d811d404104212054011854385545278294c7a94e1480f3cb7e11e77065650a70d215187c32de0f2207d11c240f47863d823ac64be329e1eb68a53643904015a6501041133c084604f3a2479186e08e74929092646572e0cc157e8a9602a50332d127e8b920473b7e38200a2499195c8aab148381041105c0418048f2e0800b2c0b4642d0a194819ac25df0665a24fd0c44ba76124c8cae5b5601208090809cf049fa26ec0a822f4319970f9f078f83bf91f948b2b095189981141438075bb403d6914a604c104472734824232268200a32b9157e8a861bf78dfd40820882e0417824790904048402a6228580cb80c8f051301904653c1005120e042402d622d6d0c94ca92124c8cae454b015280a900ccb449fa28581edc8a4f1b600df847ad410055216254a14e61ff95e9905d11be0a391d1c948726585da36a81b5e06da0374038b81ccc0dda06d9832ad6f940efe47e524a8c4cc0ab596c7f1e4208f9231ec0f2207d1061503d6d14a60a0a699136541bd203f290f220eff43e88d55137be235655ac828286f6014dc439a236bc1c5e05d16c7f07365099036a81ede8e660527832ad283c0c7b062b2d32c7adcdcd02ca46ea46d6a92a318e60dbd46e08154647332399d0e688e6b4c9f236a80dac0daf036d0ad646ccc0df306ff8389c1c64071e0396039d80dc00ddf06f501bf01c0c0708038b01c701c9e073a070b838bc1bac04e8057f0dd7d6cc00f1f059583d191414045602302343d1a248cfe0341035ec1a6c316d1bb40c5281edc8a4f026889c78493232b91556053e053f0da45127e8ccb4241154d849322ead195c85d11b85ad5510b28b7271b9a22aac6e820c5652f40dd0c40260ccb462322e3c0a820c9205ff8b4ec127e844e02410162916b6859c123d04014417899a85d5a32b966108cda0587030c80b0c08e70665a1799123c85a142d4168a8493232b9157eb7290665a33ac152e0c56449fa2c380b10caf2171e0c765e710bab4657230dc18acb71c055fa279d69940ceb04cf22ef86234249917568cae42a0029fc1996893f4647833a80c40201342410179913c40be605ad2a3f048f43c7c1e8c8f5a45050115814a633af08c107364737236a80dac06e80733039684cc08cab46552ad6461548c920647846a8dc842ead6dce873646d50399819568caa4a7c8d99819240f1f02f32282818f4dafe2a8c8e664733a1cd1327c8daa036b036bc56b236660371037cc1bf40dff0713839d81bd40e06038b0393c0e740e1707178dae81e3e0a0a1b5fa32b96d928aab6d2f0926465722afd62940a9602a5028581996893f447332ac87ad2294c64c886820689291d82e88d5516d58059444e7b685877f2d55129f2873446d7838bdb43c2499152e0a935267092646572da8915560a9602a50332d127e8c76061b18858493232b9157e8a7f02a0024fd535e332e195c8c7b1b4a82afd6d228a7e4cc309264555a9379356823bc5a3c2499195c8abf429f029f974741005121605ae5744a1098a7e4174408b8d8fe08028bab46572d9d10c4825e81b33a18840c4405e64665a15b014fc0b8f05f3aa4211066266a17568cae462b230c80c3405e64665a3248152c0cee575aa91f4173c22ce51de2eae08008baa42b081588158c0ac729df0c7b148c223ac63fe0aab4d49067e4342233f81a140d3306bf8c5b44e3c1b511b5c962b06d5036bc1f948e6607379546860d0d8810ba23633077f2d5512c561e420a7ca1cd11b5e0e2f1b1a02bfc2ca41005175689ca44e5a26b809ac59aa08008492433f0347d858cd7e5acfc2ead6c4cb61c44b9821bc327c27d204e52272d3f3c0cab465521808b4d4c2ec375231cc0951831692ae8d82e1f948eff4b158ad6d1ab4d84d1c94872646d781b681bb40db309518ad6cfcf46ea4639812a31b05a1b512ae80daa08d50c5695ad89981327c06e84a87b1c695ad84a8d1a9c10010924843c043d021ec087c087e049781d281d4e35f70e990b26194f32bb82d903a6d16bc0bab5ad6218280c1005e64723a1c911c94872646d501b581b5e06da0717038dc1cb60e3e0737836cc15fe0a0a1ade35dd95ac962382e882da80b600e7e474f2588d56b20594045fa343d0d108cfe034001a881ad40d3e03590d6e40c5886564657230a80b088b0a42b302e2c196e8cde0665a535511d631d61d15064a194f0d96467f0343c22f41959195c8c3a058fa164115bc0b9a065ba19981996862212e92121134ecd5512c560aff6b510c3718ad0b6a073f28d5956b205d102ca216c01c5eb1e21d3d2e761ac50100523e41bdf107c231591cccb33f46d501cd84c4a899312e7841085c5830bdac74cb003db41249161685d44449162d8200a2ead195cb5711aae236a81c8e20f84733a39a90dac0db206f501c701cae06f804e5ac2fc17c4061c44cfa31d80cd80836020e0b478657217444b980c360655283e11c8e8e4a46d5036bc1bde070a0717037681cde09cb4665a278c0ce80abf5759059487330cda918ec32ae0910c35a5d76aebe4555815214994cc7c08b809be0493232b9096c0a0a19c40d0996a0c8b7b02e001708170c075103b703c9c1f140fa707f183fac197609d26a790b631faf351307dfa5a8c0f02b52d05b183f5d67680c5b462d2cefd1b540e37072b0cedc30e4100515a6351b46d50391c6a3e872e436b01b800e2c071c0589a1685082cca8218b68c5a57e5a5aa0a0f410051c3e0e2b071b8bbb0162685a14419041082d803f5d67680c5b462d230a8677e8daa0733032ad18f60f5e4529b4c89a7023b2861c630bb18c30be1c2e800c5b462d222382d2c8c2a061d097711a1e868847332399d19fc068006d501b580d440d3e039b01c700e420e570815040c04bd00761475fad0d408ac336748190c7fc76342499195cb47345758d2ed14cc0536053781d201e2c0f7e07c583e3c1f2e1b3919b2a16c03f1487c459da0316d1854d322080284165d5132644539813040d040d12069d034fc1aae06cc02302a68d2cd01ae6139d040042492c2ec5f0e0c5b462d230a81874141e59a9039991b54073608180cd38690e349d443d021ec087c0e87445f2343d0d108cfe034001a881a7c09f7454d2f7b98dc82da86914348543c223d3d111c1696422b0343d0d108cfe034001a881a7c1032081503ddd63fe3d8e175486564308b1da83c321159359c22382d2c8d0f43442344919fc0680034101a881a7c3264454d82a7c5cba89de4261026fc3a3e13f268b296a303c701f001f8c07e003a601f381f7c07c1185d8be1c18b68c5a444705a59283c8d0f4733233f81b540d96039b059a020601b2d0f45344218718c2ec630c2f870ba00316d18b4941e47332399d1b5406d6039b01c700e420e5712f40d0d40f800fc603f001d319b142499127407c15a1ba36a81c8e3014472fa36c81bce070c2ca506f2038516528200a249917568cae42e88cb6912642fc8432e01871172c05f00e5cab4ed303c2b982084cf8c682a337359908cdc009100c5b462d2c2ec61243367061509771661407c003f001d319ae42bac68208eca19b3a12211ab4d0250e902f87062d29771382a0b6a1cfd31b905b5016c067ea0eff43c201de00f040efa03be01e003c8433b41971253e518b68e6646d501cd82060cd16124c8cae51ab214d814dc0a6f029c03c581efc0f8b07c783e5c126c093a032f019843f149b334acd0cae45bd833280ea2076e079383e281f4e0fe307f58198067500fbf42d803f5d67680c5b462d230a8677e8daa0733032ad19548c7b032503d791ee48a5302608805464c88682069d034fc139ca68e1756871e0723853e51cce86d6038e0cec917568bdf02f82580872dacc5472f4179917fc0bff36d50d0f4689233f80d04067e06bd834d9988c10051756b030062d2c0d11b540e1f07330c16d0afc8afb4655a32a90e488e4b456b82ffc18f606d606d9010411c160e5a039901c040850084f0573031191936850a02a405228200a214c10bc042e19b9a3efd0f02b030062d2c0d11b5406e8070f839980afc8afb4655a2b5c167e04104427a8df99b80c24846ac1dfa124c8cae4537029bc1274066166710bab46f7839592ba43b4d16d43ade66c487c145b5077c985d8be1c18b68c5a4615097711ccc8daa039b040c00a08334e19a90cd290ef08b6a0f1d0492432b216f816febc8a08008baa42b102b18983ccd1516d407a2444702d8d35ec3bcd111c1696422b0343d3d289aea1756941e42f3239a90c000db2037c09ca8200a2ead0f82b321180a231691c8e872446d501b581c3e0e66070581cc80afc8afb465522b5c17fe04104573010a0109ecc625f0eb01b0f8306d446d9a36a80db40e5b073301c98e5d4148864dc371d0dc88daa06d78391c0e6853e608008baa58b68ac1c09c8af37138f089264830fc645b507848aeb8cae846d08128200a249911a6075c4d9987628493232b90b8005c207af231ed8ef42499195c8536053781ea918f66cc617568cae4631031980bc007b25974232ad65ba8a7b0733a13390dac37aa17568cae463101ec95de89b2f19570c5a4a6901f497c3c138513e422ee18f60cab4d978a2a985d86f7d80a414c98c1424382d641b68707436b954bab9d23318c0560802934e124d09d309f5053c0617866882722271d1314c33a1754865646bd83659954435f862dcbd7a111608bb4453813e187f41005148c8a47442709ba8473895298628b9d865668daa06e38396c6198a8292cef0dd7039b0c3315db659de105e133a18d6caa60c34c9f214fc0c770a29053e20850636065ba32182ef410704cfc977d331c2499195c86760259054c84932252c2274391d1c94872646d5036bc0db40dc706ed036cc5cecc33264c232ba0800849242330233c0ec284c1027227f3828742ea90cac8c1f0309328084d305de84178a2b84db8a4a82492347c0d2c095a09310f5f52f80c7595e56139214fcbb3e11d60cfa063d816f0168c8e37438e238e91c768daa036b036c80db40dff06e90399c1bd60704048f2329d099c0a2a451f8a1686bf0c5b57af429cc555433dc0cf4332e157e8514451f0a16832b232dd0c700a8a45f30492432b2bd795ed0b2174341034cd0d34a2f9469f833f80d000cce04ef2351c0d4c04a15d0b092646eb837fc1c14093f42852ed882492c8ec62da2f5e57b421a0990cc12491af68d7e467f01a080d54069127230656429e032dd0d98af774341035f98b6c2499195c85d102540336c2e5436bc0df4273e1bdc0e0b174f052285438134415549ff904e3a1aa95d0cc5b65ed08a733ff30b8a128d069109c81ff98249219595ebcaf770341032dd0d220d5702a32f3b82a22f3a8547095a824c2255c12ac10860a4c052c19018eee94f00caa834001a982874293c14a60ec643b0a1005124c85bc063d823ac2c560cab47332399d1cd68daa036b01b681bae0e32070301c701bac12a3048f2120409080906049fa16580820853e13568b4685f3056e8f21053e51b5e1cd22c3ebb12195685a24733a1b5838e4c7047a5cc6ed088c41ea0a64c71a0982a68e0924867e4340a33f80d040d0f0348811852c5e11821cb68e5e46d5036bc0e6c073402dd154682492118508c08887619f26034d202747d11540acf52fb1ff909c9044602e30b0a82492195914cc0a67029a029ac1d240764076581e281ef60f8a03e303e380f940f9662ad0b7a18cea5a8d0da88dae46d9a36a81b5e06da0733039bc0e4cc17e60e2c1b60800b19504092c34508880d3e483c046182690229c08c0a5ea13e7040058b6a35ed1afe8cfe06850343c0d3c068402302c3458b7cbe1c61760c5a586f967785bd314b85bb85a8c2bf4a38470fc36cd2026c31608008a0b079f2bd795ed086820699a34481a7e0cfe02302c3440cfc08a710251e37175530de1755304917550baa467982dac15548ef74355235591aae8a5f0297033f80d00068207a9a3d9d0cfc0d7b0353034d852d01ae7608f312442930293c0a580a57052983d9d1f348ef747a9a33e989c45a8d849424990c94048402dd032a91ccc87344735a36a81b5e06da06eb8385c1bac12a3048f22afd11ccbb7216bc312703e0216c00b640f8743e121928090808eb0655239991cd68daa036d0375c1bacb93a624a30db1f0f064a61cf3107588d29eed0d108d12434001a081a7c0d3661ab04d24ff9040045d525a591a1e86884689a33f80d000d07033f01ac80d58081245552222861ca856805d382f3c585cc3f42d2c84004687a1a2119fc0680033f034f861a2204a1754a7bb4687a34491a268cfe03410341c1ad40d7b069b01ab00bbc8aaa44d502e98138e85f605f5011502c8c1f092c56c3721954aa374ca9098a04452734985d8be1c18b490235302a5dc86070302c2ef4c35877bc2d7839a68b6305af8c10877bc5a8d1ab42ea9130c04e445e789da826101110276422ac24c41348409411104ef41005124caeb20b368232908c8af35127f06d446d7236a81b5e0e5b073796778adeabe2c4e5c10053f262eae612032ba18b68e5b472f255ec1b540daf176581cd80e68c17e5d9a204a08c284440445a964879583ccc3ff2a4be613a2eae175686d446d9abc711b5406da072d839980e4c0c5a4655ac26c6554316918b68bfe54710401420e011d0513410052b7a89cb4264010a0208432b961088e474725236a81b5e0e5b0733039bc18b48c5b4655a32a90cd444a21756b05b46d501cd860f287344735236bc1b640e5e038915b48655a32a924703074523f0c5a85d5a15f960a82bee08028e474725256f0ad2c100560b68daa06eb81cd82546305f4735239ad2b168db2036d01c481bac55f617568cae4655ac14865542ead1c3e0e6602bf22bed19568caa45f1818042f3431e818ee535a11bc204a175484c1100a8bbf1139c0bcf53470beb05f70a3782002271d09c889a704c3881282990c0711ab410051bde0e1f04e5215f915f684282cf506d446d9a36a80db407262bad06d40723850792d50c0561cb6a90c60370cae42e88be1c18b48c5b52ee239991cce8daa036b0391c0e6c071c0390859dc4bd005a243360b968b2316a3872da39791b540daf072381c442cf81006124c8bab46572316918b6941e47332399d0e688e6a46d501b581b5e0db206eb837fc1c140e120387038c80e3c0722039601cd80dcc0dea070301c701cae0de6070b81c485fa0afcb0b2a85a982d46165212f40408c2060093f57f2a197019d6061c42f825e48200a2ead195c85d10665a1740188c866c030c02ff80c000bff169d81041099c0846173f016b80a14059602922f8c85d5a2bed2be0168705ff8aea85d5a2b4c1864bbba124c8bab4657259185f0e0c5a462da97711ccc8e67439a239a91b5406d606d7836c81bae0dff0709038c80e3c0e47039601cd80dcc0dea070301c701c2e0712049fa408c206025e80665a31193afa0cda033602ff80c000bff12f702bd915f68ad714b505a8c099c2f93055fabb10095cbe42124c8a920259028580b5c0a2702cb096142d141005175684c804c9165788e606f7d2af6bb2e175484d1100a8138514240bd3051ba2fac2ef42dd9099410010924887a021f04ee85d5236590d988cfe0341034cc1afc2f5e44e3a13911d0e89a6332106f6038f039d97b341391130cbd96173c78c208008baa42722271d098409a602692f448340834d81afc04e444c32f4285d5a31690c5885ee0c3908924de104004200a130009840a2a4409223bc1076104208008baa42722271d09840986026a0269c5e28177a0c4413fa1754af150bbd06f4038101338515cbccc807410c8b1946ad424c42a2c4d5c78d8703418683374261c5e1c177a112c0458082107364737a36a81b5e06e806d70ad6420d2417a352c1a6a1bae958c06ed21bb91b5e06da0725039c97904223854b85a5a204c59de1be60dfa51810474082106d446d9a36a80db40e5b03930409862dcbc44200435fd10248d0a0d0904e444e3a13081354204a17548fff535b0d4613ed2ecc17570492468f81a8809308a8b045509f7832b236580da40ce2196f0f3a077796a3852b8eff87ffa9d3833f21a1119fc0d0a0699835fd777c2a4c665c2ead195c8c62063305148505292f8505295182f322ffc57b410052ef8842415ed0bab44f5227ad09d0899620510e6f46d7836b82d4615802b3515802b5d099613cf045608c10a92127f0730436d0dca8423043a82408a47872da39791b540daf036a0375c1ba62b5b2d430b8f357d0b6f3c850887093105e64723a39291b540daf072d839bc201c18b21bfe0e0a05252292d14b6142a3f1e179a124c8dd7144c810050da80df306fd01041139e91f61be60dfa04e789ff8493225bc12e424fe1bae8ddb46d5036c81bee0df6027409ea841789e6824922499099c0a73053b81de909308c7b173f2c8d9740040182580cee847b081290f58a46850381305322c1340134c04d403d121ed90c940548148d053a02e30223c4a3424fd19968c8f05cf0cee88070abf837b038281374292a19fc35ee1426143a08028a47429221520108e26ea18d632de0a7c08ee145704904e63104285d5a32b9184c0c2718af0401421a1f8b836a236b91b668daa06d781b681cb60e6f0393102382e302e2d733419591ffe0cdf187f0492432b2347c1b2c558a09248461423021118095812622d2c888e56390e474725236a81b5e070a06ed04a8c55fc1cd91ce48daa036d01ba00ddc12a3123d2bfa17230b92116d405b41e1707e445b5877e8200a249917568cae42e88193819f42e00436a236ad1b5c86d846d9a36a80dac0daf06d901b680dbc0dde071b81c801cb60e6207330373c1bdc0dfb071f039181cee0dda037d039bc1c6c072608180592954ae0c5a5509015700aac0ab202980297851848876443ba2ef8105c0418020b011880a0089ff460301808139e8ca6461b06f910c828ccb5511a24c812a48b9f4487016685adcb5f41f8c07ce03c701f800f80074c076983ef80efc896b05b382d8c1f7687de4200a295c5b582de103d6214c03c8414f94733236a81be60dfa039b0a84808208418532b2dbe05052dd8852f0b74d3c8414f94285239991b5437fe5b7084c416e7233f81a1e5a5a14bc0a464f21053e553be382a0d380d4706cb027382cd02dbf434001a681aac0a7314d1a2aa91a7ea96e43410d4e869f29a38505029cc098226454699aa53434d42ea90bbc8d7b467f0343c140ea4761ffe0d3306c301385138e84c4181f04004200a1249175685d10311018905a908736473721ce154cc8daa036b036c8179c0bdf0619818601c6e07200733037ec1bec0cab44e7815580a600a5e05038b5240f5887b64208229cc09820411169da2e59094029d6040921a054ada868202a201a4424c42ea917568b6a02d8016c81dfe8e7e03c001de01dee078403c103be81d6e0efe569c230e80c44062416a421cd954cc8daa05e702f7c1ccc0cab4653214980a600a5e032101de91dec8a070260829cc5aa005de46bda35f919fc0682034f034e94a4c302c15be2645426a034cd17ee8cfe0d8328fe080304014657240c119968e474336019a81b540e37169d81041108e042254f104014417010605a3c100517568cae567e237e91bf68dfe46d501b581b640e37073301c901cdc073c0a6e214980aac0530052f01de91decad1702f323248194c866a168c8104108222cc75a2504014212293b85d5a32b917be061808db0ca68200a2ead195c841104170106029aa0ccb466f0323c19dc8ca645cb8319c17be05e642fa0b0510aa805501637233f963fc1005195cac0a566d053483c8414f9462d26ea41ccc8e67439a21188118c0daa036b036bc1be60e32039b039d80e380721070b8a8480820882e020c0535419968a96055fa27fd550a273e0802852602ae0155815640a630298029784c34077a477b210410822082e020c01058598e2c815414acb8820022ea9154e1560468fa1a4519fc0682069981a041afc2b07040921779134eac2209248baa5640a1cd91cdc8daa036b037781cb60e6606f70316908c405004268026ed0be80c9206532319c591005de46bda35f919fc0682035d01b380d2206cc0b340b24c0ba88b9b05cd012610a74b2320924892645c38171812a4049844a9893f832b2b1fd196e85d20cd10c0e05670131058e08bdb434d21a003604b174140eb10a08008baa432b234cc0d7405d445c5832dd0d9886820340835f8102485de44d3830380988271a08008baa432b219f81af60d96040921779196e8570060702b381716066842bb236790d00358a124c8bab46572391d0e488daa036b037781c6e0e5b07330373c1bdc0e3e0a6a831691996a9de42310323c12640952428023299121c059a0aa709bb85d5a32b9586c0ccb430c019a829aa85e6438e232480dac0e67194d0baa45d5a195919bc0c8f160e236a81ccc0ca6463382f7c0bcc85f416068b0512cd00cb742e9029d80cd086ce46cf233f80d000d7b034d2b4985d5a1bd81be60e76067722e5c582885f454ad06565606859a0196e8b8b02ea242215aa42ea91b2cab4d0d992bfe42930155814c60530052f098682c80877a477b228280822adee0ba214d20f210aca0a7cc249917568cae42e88122056ac87364737239bd1ce48daa036b036bc0db406e806ef01c080e140e2e071b81c801cac0e5b0731039981bf60dae038001c681c9406ee09518ad64576e8cfa0299032a955d08bdf03350a9990bcc861c43120324c19240a1602cb0af0017260641453d82afd0a94093f44730254909e4289a0802892655b081041105c0418048f257c91264881e096c2b9907e301f380f1c07e003e001d301da60fbe03f2233cc16cc0a0a148ea343d0d108d12467f01a000d04067e034e035ec1a7c06b20363034d81b2609ce5491040142d8016d01fbe8fee077701f700f38075a07cd01ff81fec0a0a15bd21560156c0aba062389868082084110417820b8123c8484050b03de9144c0a4f07b32223921f42ea91756a0dc461d018840bcca91d45e70343d0d10888e067f01a000d380d6a06bd836581a7c09ce02ef259a04de00adf0b22a9b55321c1005124c8846130d224790a9445860802886b51f70401442f8219c2084403808b8ad2217548d7b06cb017792cd02b0752f585d4867f01a081a660d7e158385de825b0ab9d0b6005b402d90ad001fdc075a56750532159a240c1560c8e9b4f210e9e95830acc0566c853256690eee07cd2b2082e88473018b4ab27564b05d1078fa1e710f2285320a69079082a8c8c5a439a236bd5434174455128e4746d5038b82ca41f700ffc0ff605052b168687a1a2119fc0680034e034f8d3e41001523a8d0f4344233f80d00067e034e034f8139c088e04eda9bc00984a9021816271e181ca5ce195c862208182332d1c8e8cda0335036a80e040e66157401e701f340ff603f525a590a08088e0687a1a2119fc0680034e034f8139c09db42772130014e62ac01ecd053219570cae47e301f380f1c07e003e001d301da60fbe155f2188820608ccb4723a33680cd40daa038105a590a08088e0687a1a21546a0cfe03400347c0d380d96069f027382cd009db427727c7009800a7307dda1eb114be08eb14572aa3062d2396d0e5c8e5e472fa36a80dac0daf06d90375c1bfe0e4707030374c0e68070c09518aa240fc88cf305b302d88141427b447ddaaa283ef41744550e8daf06e981c001c0e0e4a039a0aa240fc88cf305b302d881f7687de42ca238b90e308daa06d90375c0e1812a3050509ed114beaa06195c8532221105d10717859485d5a30cc14fe2a230bcd0cae44758a46115560548054b028581996866a0a290cae4311040c119968e474392239290cd40c3606d501b581b5e0e6606fd81be8195689cf02ab09fb85d5a1cd91cde8daa06d78396c1c94102818b50dae52ea100e83442420c585439981cde07260531964a82f3226ec1866a30208c2888a0223296482002175116168b0a5505216300ad004144c71040042960a54516c427a013cf09eb84de00986140c08128723a39291b540daf0733039bd354c2f7c2f345a8d0a6455ae08008492435d21af119fc0d07033f0347c1a260461423022228088c08ab022a012610f140f7b10250926449fa57c94ffa165a08008492443d021f808c28688468921a000d0406ae0359034d85414161208028cae4423810884c3489fe454b0a0284e7ca6485d54a4bd1a6c868206892984820023ffc16d60b63060782b8d0840271e523a8d0f467f0347c1ad40498445582e6cc044100109248d7b46bf235fd19fc068206850343c0d220684023021261114c204a173608ab02ea25d8c22f415a0415c12491a3e29524af1071e46d50e668200a391d53888daa04170372c23c422b811e695e21ffe29cf467f034cc1b0c2645060784e4824922ea91a1c0d1f06bd812610bbc88ae047982b8813541086124c8cae4723a1c911c948e4b46d501b581b5e0db2071b81c801cee0dda0737838d82be4893f4665a16590a940b9e031116a982ef2303d1af68cfe1b0d053a023602aa9122c850e45178a13853989da824922ea90bac05680571820ad111e049845cd812a80ba88581163d098a13b704014417820b94c8ca4f4569417440a600c7b0655a399d0dac0e06038e01c84145694d505a3a14f85cb4118508c0844602492a475115627b2525f04924687a1a2119fc0680068f81ac80930858442510b06826204e4834103448b4b42e2c4bfe1262098829684270a28b8509c298c2c8c5956175484c4050f217a02724100109248656465ba95b41b2c8d9b4409233f81a140d0f034909ef023041001092488da02360204911e612621754a78d09c90d0f4344233f80d00069c069f027384ed439f916d61d6a092486564b1d0171817160498465ba2a3811e6256a17b40bd209c9040146572211c5084986a0a90054a52670a53052b877a849fa285811dc145208a8204a08008baa425e291b82960295c785c32b90cd8066a0b410492432b2299c0a680f9a46798175115548d7a46850d5a823021151310c10011754897709c30926452f823ac157e891e429f1558824c2118108c288a6044508128fc78e6f86d506d4820b02479108c104215fc162a08028cae4423810884c3489fb43110273d0a80332e108e042213f70b360b15086308210cae46eb81cd8254616a24665a374d152c0daf070b8abf836d0e7294769028861b89cf8657230c818ac862231e505745039092644750a37d0904093f444d817204a9436a81c8e5a0a123e855c091d052e0242091f856b823a815f4857e42472a2fc2bee8b5205a321685172419020a0084fe4459a273d09040c33504f092645d5a13f913fe86020459a258c090416ba4f9209bb04e784fe849322ead11d4048e45a9057c9168c85a142f90253d182410053cf827fa0200a249917568cae436a0375c0e6c0410495185a8915ae08ea0aab837491ba68afa436b036bc0ae4071c070b817994e64862209d58ccb82a5093f8657217440dd00e56072d8a0e0123e96a24248231590c38859c0376225b80cb806d6071f039180ba016b217568cae470fa1c410e24a66b46d501b581b64055c055d015581564052e036a01b881bae0de2037b037cc1bf4071e07238398c0e6c0e7606db81ce80dd4285e45730241c504a88b2140e053f00bcc8ccb430c26768200a249908208ad7047501239090408b3049faa145139ea809044d083a84fda80d122245df11c3ea66b46d502ae81c8e6e6e14c499ae1c3e8daa072381cd8201c5a0a14e69b0a1bf686fe436b036bc1cdc0e53503506d60e7504014b11857f53ee432b90dd00e5b0b512247d18ac86ec437721670186c06d6036d038f81ce4281916b70e72436d06ee862b278d4247424991c3e871246d5036c81bae06ea049fa239c247426d80c429cc2180e8c9619970baa432b2115008c08d0f467f035a81af60d9602ef232dd15c40b9a061d8591861b0ccb85d5a32b9132e05e642b90188439c80c56461b0277c1996a44445cf168a861f8591831f0ccb86d501ba01c6e07200b5124d551bb484b806d7836b80e341b6d08210401449322ead0ac80aca074b81f4115f48e1f4389236a81b640dd7037504a8c0922849044739558820821b511b5c8daa06d781ba01bb45a8a111c0a73132108bf86f7a1be12cca8daa06d9012e00da80dd70375266085d5a1b511b5c8db346d5036bc0db40e5b073781c98201c731e0a14148a131c1042114c126208a811820cac8a9a053b028ed190e32de0da810420a589e7e115616461a668498467f0d1f84c3810011754865644c5010500bbc8c0a04e3a2fcc0ca28c73466702e2c585c9d0c24949dc020049df539642ea908c28d0f4689233f80d04067e06bd834d84f18a78f426201779181409aa138f0baa539a2991537dc10011024a65244c38181939a41001092484540455820494ca4849844c3815a011b620ae17548656462f018c01ec6a5ef0447029cc4c840a1e4b4b2352d45129a961114044613a909da508a8081252f4a6218200212490cac9a130b9c8118109308d0f45cd833f80ba8867e034b035a81b2c058105c5820490b208b1e465ba20fc0ce07a4209248baa442b09a9511740cff4d0985ce40d0004984358035ac173605d442c09a1a842d09a950cfc8681467f01a081a1e0d2606ad8358c0d7406910366022fd1156985e08c2a19f09c90c56430c134a8429214011b768daf0dfd0400424922ea90cac888e136a8684c2e7208bf4687a1a211a248d13467f01a000d040d07033f0345c0d380d6a06bd836580d0c0d16069f034d80d5826a504e709bc0196e8b9a02ea2171809308a8e12bc22aa914e60470137d2145811fc883f041f01645138e8c3b030305de820022ea94dda8f52461d823dc0bbc881242b402618415c30bc0a7813ba0b382d6e0caca6d50d09822fd1a1e8688467f01a000d380d6a06cb01b481a7c09ce065ba2e680b2085d442c0040a809dc8f52454d0321c67141001354e124a1ecc8eee03ff03de914e6200a044705a59117ea6a54455a58f820021249119c07614260a69392f7a68982002343d4c848cfe04c5a600822b07a503d4e8cfe3efb079c45b5877887f722dac3c041f7116d63bea08008baa425e025e813ec888e4d470401441b81070515c1158d20432b919568caa463b91b68b988400850b051492f508bf826087ae82608f3b82608f5682ea21158d09c10010924887b0743a40c83a34100117548561056302238583c100109248466046783afd0ec28ec64f2c229cc4b24143a1e9ea59f42688f7782002215809c2841e08c10400424922ea90cfc0d1f06bd82049093085de442b0229813548686124c8cae4665a32680c7c066e45c9024fd0904048e459b0b5b870fa1c491b540db2036a0375c0dd412a34cc105410cdd2627195d062219970401449321241092284820483824fd08e41042195c8cab4655218e88db43999284064fa08008baa5310a343d1a248cfe0341019f81af60d36040921779130e26291755045213f70b9a0b230d0f4344233f80d00069c069f262a8539a639853982238401422fe17548fff0217011811a248682069b0361c09c884e145f70c0f84471a9987e5a2d9c3c0427382764139117dc138619cc0cea16af0a6304e5a48e1367a1be2080084924230a118111140446045590128200a1088108e1402093085c6022301751117e8baa432b22e680b180cb74583a2c2914f405ea0b82894686d50e47820822b9857b4543c733436a870fc118508c0888a3a3f067e10250a8e196f066e42d12150414fc11e208008baa4687a1a2119fc068006bd81ac80bbc8ac6160f04c11ebf04c11ec7092644ad8257c55fc552069b441f435148a24687c2ead195c863c063b101d84932977c168e84a604a38abf84932252809502afe195c8cab46552507918ec0ce607252332d1b5e39be188c8cae4675033982d7411704b72a5c64733239a91b540db2036a0391d2be42ead195c8caa4a0f2339817fc0e474392236a80dac0def072d0402c623496c11c8e8daa037a037bc1ccc09cb4655a31ed2b3c2ead0ba2141e439a239a91b5e0db20717839780df0071204e5a56f52bfa060002f322f8903242ea90cac8c5e062f818c01e9e8f7747b1a2a1c149c0a73051ba28791a9e8cfe1a970d1f09310492432b21a050d040691036601261196e853a0545256d8493211e1126404a604a395498493232b90b8005c20b4106f82d31082b434421a00343412491a3e06960f480498830e22f884e5c344d40148d07067901ab0555419f90d028cfe034101aa80d987fce0c78267e14a623f603da2916c482e24d952a682bfc13a40401453988bc01e7ea48846d501b501bf4953a08028724439321b580db40dfb06d9891f42084100548282547128681041200293d61756a5210a0f2399d1cd486d606d9037a81c9e07120bbe01f0510bc253204cd029cc488205e6431e015b018642f9e1754a000461b8221813ce84614260026791a1e8d1245e7033f80d040d7b069b0177909a813861c8e8e4a46d5036bc1b7e06f40715839980e280cab431e02cf8167e099e1288a30dc4f3c113815fc058a43120b1385d5a174449ea8e474392236a80dac0e1f0717039581cb60e66124a01cc819568caa431e02cfc17fc0c9b430e0316d0b288ae615f50bab4a0f2399d0e6886d606d7837a81c9e249b07178397813340a730447091040bcc863c126ea30a8487c902a442d034f920f05a5a0ba20c5b45f3a2b582ca4100548ce883b125ea9324283c8e664735a36a80db40dfa06eb0247d1094084e04fda41685d5a391d0e488daa036b01ba01ccc0732048fa32a9120e0bfe1937040045d5292411c8e872446d501b580dd00e6606fd81cc8123e8caa523e823c8120e0642079fa326d150e04d102fa028ed1a9e86a8467f01a001a660cff035f020490bbc885a04c504e18370037a80df892460c780c330655a7e3062b436fc0de80df7044f200084e9029cc490422f0079fa91f51bf48daa072b0396c1ccc0c564655a18f030e491e91b540dfa123ea4408b3c0e5e8200a27fd109613fa080286e8071b8396c1ccc091f462b2316929f2084a02c302c380b42a2f002cb23cfd1c6689ff436b0dfb8200a10410da88dab46d9a36a80dac06da0374039981b9e0726480b040145d5a204c082208ea12068905c484c8c2a1219090fc13a40a731223a36a81c8e05e6522088bc048883cfe1b6c06f4072b23b08371037e8116627fe0c4222f01e7f08860200213042054869e469f233f80d00067e034d0204910ac09a709c30bab431e02b6c18640be20619832ad1cce86d606db81b8008a020ea17568c56520722ef80c780cab4733236a80dc406f606fd01cb0137608b304fd8c46850583cfd14e68bc21bee86fc46d501b581c8e0e67283d0a7348070e5b472f236a81b5e0dce07238374c0e6814f90487891f85d5a315945e00f3f4310817990e4886d606e3037b81bf608b304dd89fb85d5a145846d28abb11d0223a847981cdc47332399d0e688e6b46d501b581b5e06da0705038c81b6e0dea037e01c700e420e57072f03758123e848402cb08e9847a00c5651e90179919260600148d063c056da07591e688ec10c787fc24766100608028e474725a36a81b640db6037401bd01bee0e1f0717038dc0e400e56072d839981c6c091f4655a12100c78059611d308eb5476089e6461b81070af94266c0c388ada107505d1062da27a836da099b041d22b682ca41005083405a14af922c3c1624316e0802a3844723a1c910e4c8daa036b01b680dd00e1f07330382c1b660cab42082319c120c091f429122cfc09a00428057d01f0510bc0a73026088be4270c100517569cdc47332399d0e688daa036b036bc0da80e0a071901cb00e380721072f01041120c0a474291218080c9409b302f3216580c781ff03721040151b0073711ccc8e6b46d501b680da80dd646b304014723a1c991b5406da0374036cc0920849144831615908888d4d1d667e1a17568cae5172a3078184c0c2703aa03aac1dc4079607c701f581fc407fa05df81788197e1c150655a32a9096c0c67063d81ec1465e0c5642808282c141c0a0f055702acc0f4c8a7302608294d1934396d1cbc8daa06d78375c1cc60dd30b5107e6864dc1005124ca2f003dd27e043f3486e846e9236a80dac06d406eb81bd81bfe0e0a0719036dc1bbe0dea038e014280b2c099b117c88c08082089ba0475014890902093f518221068129e168610748b3b12a5083b048305dec0a449668026808bc809c2885e0fc30d33434d233f80d000d4703530284c50f42bac111c6cb608008a87100aa215810b4177b0409259a00cfc8aaa467f06aa8200a249917568cae4fcda10f010fe04400220811080e7c0742074903a580ea40eaa0759010280818049a024e087d01d1ca2030ba00580c37be04904248a23ac1d168a4e1103853711ccc8e67439a239a91b5406d606d7836c81b9c06f606fd01c780e440728073b037a80df80716038e0393c0e7406e4070b838bc0df0090f42d2089250cb80666063b08a1045100a0a025b089600bcc8c92114aa282c0e8884dc100aa301d10bc05721d350400462b230a814e604c104470803513bc8856042d01a7910248cfe0cfd0cae45078315919b483ba17568cae42e8830e844da8a0f04e5a56f5118e1e4c030001379133e903004fd02f9818b68abf466d816280b40859445a90afa85d5a1744141404b6112c0179917fc0bff0310817400e88845605aba40c90b3806a2457d033f81d348d0f042f0460830c08945141c0ab304cd019b90b3c2f9e3c98099a053982f9d40140ad6074d22178b4b41959195c8ccb466f0323c44648c3a031101d11150e0a0a025b01158206486a246a3233f80d0006aa06cb859a0196e8a7615550bab465721744443a8a0f04e5a56f5118e0c56462d22f880bcc899f4603030dc13c60abf433b02d5d0b28859c15f50a0a025b08848442e84dc454b09ff84ff01d113fe40e9a442f201585d5a282c155c0744426e033b9402a85aa042f0301c2bf03a6a0e6c9c8d46d503998a7cc32b91c8e87244725236a80dac0daf0374039981b9e0e6f0248232ad19549219121f0cae5099087a91c8e8daa0733032ad19548c7603240ccb85d5a32b90ba217400b0186f7c39b884904248a39991cce873447352121011d60daa036b036bc1b640e9f4745a1bd81bfe0e0a071901c880e500e7606f501bf00e100e1b038e0393c0e740e17071781be00a14059610c4a140414160a0e050781420155c0ab303a22266814a604c1025b08658433a0a464268026e9180c21a54314086ac4102332e0ba20c76033722e3c0b3c0afa0b290afb074d2115810bc04604270a34490d0434da17568cae43240324c199685e6430c219385d5a312842260bab4657217991374063c052322f9d0c90059e03370ccb85d5a32b9096c214410ad0332d18ec1e4c02820223842d0a17644e5a56f5133e8be602900168119b62afe1756899a10b7017990c300be7456b016c074d418840e889759022b059a037227df617568cae462b2316919b4066c030c02afd0b4085e64290814800adc8aee180f0cae42e88197015260648055fa29190a84a14610a4208186bb21a006cf436592eb28cfe04450343c3a3e11820c44062013750bab426c169c85d5a32b90ba2212c0665a2a4c0c900b9f055fa291919dc85424300041b40c4405e644dd2263c27a41cd91cde8daa06d7839981c94737217568c76030d02e3c195691f207332399d2c061bdf06d501b5809228c5646ff838280e2c073a0475816290cdc850a02b602aac0bcc860005ff0a468200a249912ce09730557815681576096e025c07f310878087f0220011040e7c0742074903a580ea40eaa075583ac81d66040a020620d385d5a32ad195494dc431e01cd90bcc8daa0301037bcadec32b91ccc8e674735236a80dac0db206ff81cd81bd406fc037c02858199689cb4d99879300c30267e0ba2059418b5051146a5a1a9919fc068006cb03558ff9c32b9137c0a0a10592391d0e488e4a48f9236a80dac0daf037a037dc1c3e0e560733037ec1cde0cab4655231ec0c780c760745a80001996861c4529819202ef80a7307472807074d432b90ba217400b0186f7c3fd88e664733a1cd11b5406d606d781bd81bf40dff070501c381c64071e039101cd81cec0dea037e0386c0e380721072b81ce81c5e20490747281c90cb80648104021210122e0596104182e582d3c85a2463d818f0400020330add05d1103e82e7c6774247d148e88eb0a150bab4311018800bcc89ba031e015b014948484048b816585a3432b919968c76100581744111c205b074d221782d2c86884340034f840c6059418b70cae4615018600cd8102a02b703a2d11d62d1e0ba20aeb02e80815413fe1b3b0e89204e432506e5509080624048fa53f45ad4812d0c421cd90e890bab4e4785e6865721458149e0a160d9983a2d40000a73100e03a692ef8088e10198332d0ccc200a045fa11580e8889ff44fda18844ddc2ead195c865c1015872e40bcc861c03100c5682d206e55191e2024062b218883fe41d121756861c4312017c00c781ff0467722d3c57d432b910bc200d0665a80540e88862213ff04d105439ffc85d5a31590c4005e6431e015b05f3c199840145a5a0c3463c20cac8d0f4689a33f81a0e0d960356059a0196e8a8a15550bab44f3227a917c4267a14e604c10270a34cd1a6c8cfe0341036581aae166815550aeb0bbe1e1185d5a1744186405f0395b0bab4655a32a929f21cdc0a6e2319c18f6063c0747239b939361c8d0745a1799149e06d6074d2247d0c040dfb042f0235813f6074445398130409a205114270a1a990d001a6a17568cae4fc30705425468dd746ed21bb91b540daf036d0396c1c940e720a6e23098184e315a1ffe0ffa075703e4c1fe41c150fd907e6d3f464a8e08028cae455f019e819ee0ccb439b239bd1ce48daa06d781b680dd00dae0377174186ed21bb91b5e06da07251b968723a574d1b54570a2bd05b86124c84904248a2418090208e70b0e893f84d781360b35414c814be3d9a1b5e392a1e26864a0f251e340e690430082109264657214d814de6cd217568cae463103c29382a32ae1e0c8ff743dd27054819c100109248baa432b219f81a1c0d17068f81a580d440d6a06bd8363c1b2c06d20f95235d90d000d27069f01ac80d8c0d9e0f9c87d3009308a7704a327d50196e8b9a02a3030f819c48591427e22fc8084005de4409230b8f67c2ea9185e09de4585a19a114360bda05998c72820022ea90cac8b9b054587a413e780cb7429e030bc13bc8b0b420a02f681024883f3c650baa461f07cb4671412491754865645c581718357a163a065ba1261187c0ce24f482164509f885a63d5b0492432b27c703e0a85cc02ea22e2c0b8c1abd065ba1261187c0ce245a59e908249219590b8805d445cd82e6809308cb74d72830bc3e108d0706b382c2d0b300b2f04a3219a11a568d0a0da30d2a0368064404a341001092486564b8222e6c1734163a024c232dd35ca0c2f0f678204909a41eec45b5010b00ae01eb84210a1a0008fc8d56052782a1c55547aed3d1a1edc4359235991ace86b4434001a081a0e0d0a06ab036381a5406d003509eab85d522c2d16149ec4058b019a108428bd7048902b49128c8d5e4341069482002130813bc86a04350a341c1a140d2a035a02519104e2c2e17548d9f436821a081a0e0d5e035002b4917b4277a3d7085b643400d72868b0349c1a7c06b206cf0251913bc8b0b4334220a81436238a0a3405fa0c8d05c60c27a29dc0914251a08008492468781ae008c088bf42db2244c1114044602150204919fe8681434001a081a5c06910f4904988b34271186cb42e6c1516256a1736256a3c4e1cf20b6d0400442b8216c4094100109249e3144670233c08ac1e490f2503bb90a580b6b075ba79f02c4679ea157c132b201d0b6b075ba7948372a9b8b0dc784cac2d4486e846d501bd81c14071e073b07940388c0656465721a881a9e0d5f06b5036580da41e54065ba199817160ccb42ea22e5c3cb00ec642421e56826882a1c51b4325c152678b61734054635db0e1f4a10174f835e2341c1a26711219968c3602a009ea867d1e468677833cc1ddc9e420c7d1da48b3422238bacc32b91c8e8e4a48f9236a81b5e0e660737832a919568c8f220d060635cf06d61ba50dd346d78e5e82420a4a8eb106568f149d27854b8242c192e168a02d72292915cc26ea19e60b6b022b0684c2e721c4d442b011811a1e8688467f01a001a2e06960351036583a788d160693834f80ba40b9b05cd06b84cc94193829f28e664733a1cd11cd48e6b46d501b581b5e0db2036d01b500db80dd706f9837fc1c24071e039101ca00e58073606f501bf01c0c0e57039d037981c2e0e5e038903758372a8b270e7a876383bce1de8476503df8e93c7794657432b91f2e1db80665a323c0800840145d5276903b741c0c0274075ed179c0ad6057d22b7815cc04104208877390ac20ac6077d210b8a74c100117548fff0e93a2ecc0f088456052b810b808c08d0f4689233f80d04067e069b0361c10248c0f026909c7874b03ac8d9e42ead195c865c0333031d83afa05e642fa015c819240afa42b302b5c3b4e873e074b03ac8eccc1005124c85d13b0f0400424921198119c073e0e06011581d6e8a570217061442304195908ac1a130b9c8744d10ac04604687a33f81b2c15593a79092642e8824ec126609370e01812e8c01c10413a6a093f42e801504172405ae4337221380c4846ae17568bbe3ac10401449322ead0bcc8572031002be9180e8c56456b8187108209d350427026dc127e8b5b450b0753514fe0b3702ce01450094872b2099828ae3aaa160c3abb0cae432e01860dc842ea93aaa166802ea21ae919fc0d6a06bd9d4e85d52365d0d9886800341035ac1afc173a0b230401465727510199686200603a3159109c10c30c390cae42e8819700a8205d0055fa16b9090c15320d2c06a206af835a81b2c06d20b341b0a849322ead195c890a02d7212b812c604b205cf02149157e8ccb43000336862b41158342617390e79016d914ae042e0de90460820021249115408a70409219f90d028cfe03410343c0d22108408c3040045d52195908ac1a130b9c873c80b6c842e02302343d0d108cfe0340019f80d440d7b06c7836580da406b20409217792cd0170444450174817340b0b46158cb783b703e9c1fd66cf2092486b846b9a33f80d0406a206c7836580da40d120b3405c11117e8b9b21090401472da39791b540daf036a01c4424e2104217568caa4e418cab8e608732439961cd10e69812d8e67c1f0916be3e1e1e3e8b5f0f231ccd03b61b3c85af83b58d9e41fb916be3f4a0fa28b5f1f3f108718ad04014248a124108e4090608210b2e0e55a29981d940f1607bf03e5cd9f4507862d4174415ac063c0655a39991cce8daa036b038c80e38072102cb02e582d0426784f3472851c3e974006d506f0d37560dd70db5a3a7d16c43ada3902873e03a103a481d2c0eb2367d0bab439b272341b54091f4733032a91956863c059f817990c022bea15ac0aea15f50bab439b239b91b5406d607330373c19548cab4487a18f01926179a377c9bec424407030375604014e21a36a80dd00e3703900717112ce12a3425c037691b5e0dae038d06db40820883b0e3322d881f3407fe02e616e683b603f7d1f0e07ee03e881e4408ac1a13067985ce4e26c70600ed80fdf47c381fb80fa207910e20212d808ac1a130679858752e72083b0e23a174817340b9b0d7085decd96c685d19fc0d0f044708bf86eb84a8c3830076c07efa3e1c0fdc07d103c8812d808ac1a130679814b02e721c2e42e902e6817361ae10bac9b2d824922499342e85d4467f02e1c0b8c1abd068781aa809308aaa445fa254c14e40886049fa239c0922895246e921b586efc2d881f3404b62e5f04014733239ad1b5406da036a0375c1bac12a32e8316290b0186ffc29b88e6646d50375c380612a32d8504014493211a011a4247e0802892645d5a1cd91ce48daa036d039980ddc0caa4655a18f00bcc8601057d22cfc0922891f446912a3825b06f0d0c9c1bd945b183bdc0f0805cc2dbf0cae462b230d819968c8e19dd0e5b472f236a81b5e0736039a14dc83b603bfd1f0e07ee03e881e4414ae631a1a1e86884689a33f80d000d0703510363c1b2c06d20693834f80d8c0d9e035618b28de003bfd16d63f7e16c60b621e17040145d5a57c00afc8afb456b02b5c0bcc8bff062d2396d1cbc8daa06d781b500e6c07340208253701db48b621ddf0dd74377236a80db40e660739154685d5a15f915f68ae602b9056b80bcc85f018b705920b41190483f322d7c7ebc2d7c3e2439c8a6e42ead0afc8afb456b1694883e88bf86230c5686eba58751b540907264f040145d5a4a8d12dc04b806eba1bb11bb48daa036b036bc0dd00e370390036e81b8c0e3e06d701c68116c1b6d02082241c15cc0852448fa2be90b380ad60b4c8b5b8475057dc48fc4a8cba7c2499195c85c102e10b5782808282c141c0508055d81578155c0ab3055b86d490878073e03a103a481d2c0752075503ac8367c1d1209b8301e36908b7b03a881db81e4e0f8a07d383f8c1fd61b3e1e951afb453301d201d940f1607bf03e2c1f1e0f97079fa12d8d9e436c8735422382eb21668365b0a5702960294c0ef88f9b43d5231ec11d60cab428a2399d0dac381a09248baa432b21158342608bf4b9c8343d0d108cfe034001a580d440d5f06b501b481a4e0d3e035701ac81b3c1b0a42e902e6817361ae5065ba1261128c8c2f03342277916168b3205eb995a8249219590ba885c605c586af409308cb744ad230f819c484fc42c8a2d2c17ec6ba22f9485a40c01864f10910193e0a980662833168b2e0ba784cac331e862835770c3e0671213f10b228c8602690ae3860505de827c0aaa82492195914ee053c2c210400424922ea90cac88920224012611a3e86904348a1a4919fc06800341034281ab60d63036701b080d020d7e06cd82049196e84d2029e030bc2cea86684b4602c58162e0c9e032802fdc2ef431f833742a2c0a8c5852096c1ab703d4261782db433cc0a586ad214ee2aaa080084924d2603a1c1d7e0f3e03d201e800f0c0f4b07a78223834f68454045586a542ec28cfe033f0347c0d380812424c2273810b404c2053b85a5909d8868843400d3e8200219590ba40b9a058d82c680b181a85065ba55750d988cfe03410343c0d0217302d2d053c061782c291ac686b4467f034280d3806a104e704ee824925ce4342608bf4687a1a211a268cfe03400341c0d2c069c06cb034f80d5c06b206cf01ab0139c1a6245cd86669093084c2053b84ec824921959195c85d445c38171817160498465ba3378151c0ccb44ad22aa911e40a73024823ced1ba48c7e036b01ce8337412490cac84560d20068c50b7c0b7e03a803b6c1e4c0fa60d0985d485d521959183e0610030902238117e8d0f4344233f80d0006a2069f027dd153413ba0800849245d526821080c087a043f024b81d5e08060202022fd1a1e8688467f01a001abe0d6a06cb01ab80d640d9e0ccd01641163c8bef15c70d17034b01a881b2c5e36080086ba435e233f81a0e067e0689822fd08c0888a042b08128200a1249124c8bab4447022fd1a1e86884689a33f80d000d07068b8347c0d2c06a206af835a81b2c06d2068b0349c1a7c06ae0359036780d5806bc0cd6866a50ee819cd45cb81748173604984250029dc128c8aaa446b02a1c09228f774374212101b5406e206eb837881c14093f44b32116910960ae6052522be90c9853aa0924892645d5a1751170e05c6024c2254c1516095a4555223c814e6049047b1a1ba11ba488eb06d501b581bae06e006ef81c70127e8952444fa2b5c15f48b4742b9031fc2f3412490cac8a67029a0aaa8200219593324880f040382028333405d445c5832dd0a8c0c3e067121645190c2b8e0cac85d205cd032dd0a780c2f0b4602b48585c124931ba195a130c177a2a1c168749aaa41c036a412d8cc341005124c85920ca5990482492195932b28cf305b303f2c1e3e0f4647cf83a6c1dac0fce07e901f08111c04560bac85ce4117e8d0f43442344d19fc068006838345c0d2c06a2069f01ab80d640d9e035e05e350ba40b9b05cd01261196e8a770617827792d180b0b42610ad283d421d681ddc0f9a03ee03fb80f380ff603ff01fa90b88088e0bac859a0ca1c54381c3e871246d5036c80da80dd70375151f82492195908ac17390c9208bf8735a5408a9cc12490cac84b60c7a0640d0c9c190f077b81e001d6e0efa03bc03bcd0f040784073f03bf9111c05c4022b05d642e7208bf4b340343d0d108d13467f01a001a0e0d17034b01a881a4e0d9e035e05e3517360b9a024c232dd14ee0946461782cc833442d9c14ae0fcb078f83d191f3e0e9b076b03f381fa407c2318d059231fd190045b582d9c3f543bf916cc3c2e1756857e457da15a8b4a4387d0e248daa06d901cd81cd4551a165c18ae31df0ccb431f02e3c337412490cac98d1077b81e001d6e0efa03bc03bcd0f040784073f03c2d08ac0cf30b9c822382eb25ea62f1a85d205cd82e6809308cb7453b82519185e09de48150130847142dac14ae07a843ad03bb81f3407dc07f701e701fec07fe02170115808c097390687a1a211a268cfe03400341c0d440d8f06cb01b481a4e0d3e0363036780d5806bc0b34012492e08984f2c5b049245d5219590c9c16290ba0053e52d0e8e664314031381b540736073b062110b7c0b7e05bf83c981f4c07f003fa01e010f48888e0217011582d2c8d0f4344233f80d000d6a06bd81ac80b208b1e4583a2c2917de05ea0bbd0b920cdd049245d52195930c098684533814d014d6078a07bd81f180f940f3e422b02238117e8d0f4344233f80d0006a206bd834f813e684ee42762269817ac177a080084924c2ca21e810f60ea707578609c45fc16d91de68d73422b022380d040d12117f040042492295c308284660467010b82d2c963b122d089f12a5089205d52195914ee05c60555225190a8c046c065ba30bc0cd089de42f60c72820022ea91ffe042e0c152177017740bae05d983d3d2d2c8d0f4689233f80d04067e069b0361c181e09c74272213480984204a30420f4b0b4b2343d1a268cfe0683836580d78601209248baa432b2115808c08d0f43442344d19fc068006838347c1ad40d96069f01af030128b9b0b5821261183e0612053b8222c27746011175486564308018442c8459a0b60c1005124c8bab42340234808d40933049b85fa00eb88b6b05b383bbd1dae97400bbe053e51ccc8e6746d501b580e3c169e456b017991924057216b70bab465721744092286e846e921ba91bac8daa036b036c80db4071e039101c700e4207120735854c01dde8b66076ba5df02be48ad602f3215c80b588b5b467385d08200a24992f7c8468076d22d7c16c60b62076ba1d711dde960309230492432b25e0119e60b6205b302dac1d3c076c03f603e1c1fac07ee03e881e441e8e84b6044705d6408ac1739045fa343d0d108d13467f01a001a0e0d17034b01a881a2c0d27069f01ac80d78178d42e902e6c17340498465ba29dc128c8c2f04ef240a81616882a11c50492432b21751171605c6065ba12610a8c0c3e027e22569206404d211fd04b60bba83e1c1fac5cbe0b2459ae080086cc4baca1a080888068110250b5f05b185d2c2e9c5cbe0800849244550229c2ec28cfe033f0347c10248498442d017182d2c85d44689a341c35e4100109248d0f035d011850ba8885a02e310128200236590d988cfe03410343c0d0208bf4230a229cb9845d20200c3bdd1f3496e10f85078047e5a5b847f74387d0e248daa06d901b501bae06ea0af61616870fa1c491b540db2039b039a8a6e418782ef410011a3e8691467f01a081a1e068102302215810b4204a092486564b7c83a780ed807ec03f701f441e8e888e022b022fd1a1e86884689a33f80d000d07068f81a881b1e0d9603690349c1a7c06ae035901af02cd0170442e902e6c17340498465ba29e8128c8c2f04ef22c2d1054098602cc0ad285d5219590ba88b8b065ba30f80a8c04fc48190338917e6191a16be0b6302e605bc42ddc8ff643c125b847e741ff91fa496e10f090492432b25b7d2dcc96e107a323a6c1dac5b6a0924865643d421d681ddc5b6a2c5216032d850492432b23adc1de68e7e022b02238117e8d0f4689a33f81a0e0d1f034b035a81b2c06d2035e059a00ba88b8b02e3032dd09308c3e02a30164519c485a612b516a7080306564657253e51ccc8e6746d501b580e6c0e76039d05ac00ba88b8705c5832dd19bc14fa19970656465722e5c17340cb743330332d191e33ba207839aa2c16585a0802886a043104108a6884018951857b09aac2ead2d245a1e0e3807212be509cb44c785e682f905e6830105e68adea596c4e5c22380a0811860ae4179a088c11860e228e2646d781b681cbc0df22b910c2b031a0668864b01880677429e833442db80afc840145b7167b86850692870fa1c451b540daf039b03978b3bc15f92be00ad708210cfe1a350daf0e230c5b48368c5a85d5230bc0cd08b0a4583231a817ae044815a50972022608ca8569857e82f32264c208419590cf00cf2196f092646f7a1be11b540db206eb81ba82546093f424104908200a2ead131e098e02f3226c82084100510dc0866082109264657217440a6c0a6e049b024e809742afe195c8cab4aba0441c62b42dd8b15c2ea90cac8bb205d98cb782608a1e8200a104110e686d446d506de8a6e868e82492195917360b9a024c22e3865bc18280c10179a08029026421b100284550222c24c42e6c24c416582d0c36cd202606d446d7236a81b5e0e66073794dc8725257a11b5e0dda25470daa07330caa8200a375d1bb48daa06d781ba01b5c0491447504108249219590b8c0b8b024c232dd0d248d0a1b370b8b196f16030248257b109000dd748b4036a81ccc53720dd08dd646d501b680e6c0e6b29b9040145d5a56f5085009b20a750afa82c902b5c15f495f245a905968657217449f6c2ead15f6857e457394ea8493212410922848022c3040144932391d1c94872646d5036bc0db406e806ed036cc092084914473823a8127e848008210cda0a850bab46f78396cae4410051c8e872646d501b680dd00def06d9812451396883608210c5b462d256f513968be2030005e68200a1ba01bde049044270283c4e5436a81b5e06e8070f8376815f692a304278490857da15f918b48c5b45ff817c02f3410051cb68e5e46d5036bc0da80dd706e981c44ac7c10051c8e8e4a4393236a81b5e06da03740387c1bb40db32b1f0401439b239bd1ce48daa06d781b680dd00e1f06d701bb80afc84104951958186d50e5b8200a39991cd48e6b46d5036c80db406d4038903758820420dc248c10051ba6071102482213c57dc396d1cbc8daa06d78391c0e6c0734247106d446d7236cd1b540daf036d039981cde0726247106d446d7236cd1b540daf036d039981cde07262a8d049842e70cb78249212d012d412620cac8d6a06cb01639173432de090424fe08028926472da39791b540daf036a0375c1ba6547e180c2d6e195c8ce606750b5a825905d082a60abf83410d7786d78dda85d5a53d465741005124c87364737a39c91b540daf036d01ba01b5c06ee2a3f04014493239991cd68daa036d01b501bae0dd62a3f0bab4655a32a9191e0c920a8d85e68200a24991c8e8e4a4393236a81b5e06da0374037681b6604904248a104109044a7e17568cae45f1818e81996873646d501ba01c3e049045ab0afa85af150a86d50736848382b980920903d15f714d0425b01404141607a0422b0223829cc22fe0db409072077096642d622aac166c19ba152e0b9e12cd0c760cdd0bab4655a32a90c78468e19568caa4647832481996863a0bcd14d042808282c0f4084b629d30ad60bcd04560447011811a1e8688467f01a001ad406b2058f21748583c11850d04344a17568cae4655a32a918ec063c08698ccb8657231d80cd82d1e244232ba086452f2080292700a5da33e8157c100e43ee21cd91cde8b6205b3016d01b540daf03e8a3e7d0f9c86e806d704d55086c104208028cae4a552391d1c94872646d5036bc0db406e80733037681cde0db309518104129324ab208028cae49c7850ad10a6143c09518524418ac8e5b472f236a81b5e06d4039b01cd00820843603e7216c00b6805b203e8a1f7124363e7e08028bab4657230e828e88daa036a01cd8082084360417810600f9c85b402d9012d8210407dc47cfa1e812470862203108399d199685e6436b018f81c9e2f9e080286e8037a01c281c6e0e4e072d8399818b6946107cfa2d980b6407dc43e7248e1086c0e6f49a584108200a249917568cae4a0f01f7119e60b6202da01f450f9c8436043902bc8082084b60841036b9274a07a046d7818841cde05e64665a18f817ce9442049fa239c17242d1e0904054a048f22afd11d605401335040146eba37690ddc8daa06d781b681cb60e6606d7039c818ac8410491c010d80fb885b40f9d141a062b250400fa28b6205af81f711f3e941e473324f691b540dd725470bab4655a32a90c78444208028e5b472f236a81b5e06d406eb8374c082092a325590401465721744187413ea425c04a8d1bae8dda4377236a81b5e06da03740387c1c6e0720072d839981b5c0e72062da1041247007dc45b3016d01f3e87ce44750164815ae091f457d22d480b428b46466b0b968200a4f441f3e8b6603ee24f68247087364737a39c91b540daf036d01ba01b5c06ee27a504014733239ad1b5406da036a0375c1bac12ac08210401449322ead195c932b09aaa1ba11ba48dd34375237591b5406d606d7836c80db406d406eb81cb00e380e170389039ac08209238047501f7119e605b403e722b5c096c0afa42b901799274a0ccb4623218f8168e8b92066d824fd0a942afe09248cae4311033ac0f408abf45030115814e40b1f46b5235ad19fc0680068781aa80d2008bf42960111815548a8b09310cae461504b7c0fb88b6205b3016d00fa28f9f43e724c982540136d431204dd42546132b09aaa332d0dd086ea4310036a81b64070e0389103986eba1bb11b5406d6070f8387815f685722073040142e884d2826aa84b80951a375d1bb48daa06d78387c1c6e0720072d836b818b4841042c9023a815ae0b96048fa2be916a4168608028926424821245090408e70475024fd08208dda46d78dae8200a2499175685d10374237491ba686ea46d501b581b5e0db2036a036dc0e380721072f01c4808208c5a447502b5c0b240afa42b90179917be0be205a3a20e9129e2e5a0e6c916846d5012080dd0124208028cae4429810d810e40410436a236ad1b5c84b60505036a80dac0daf03740383c0e140e37072b0396c1bdc0e3e0729037681cde12a3098384c242540332e195c865c26090c3a0818042083d04249917568c5a42c902bc80af012f3048f2239c11d6093f454b82e78157e85ae42a123258843c249917568482024201230127e92ea02f32325897342ead17be0b4745c3907c85d5a17990c388c07453f81371152c2afe080289264657217442398128a47332399d0e688e6b46d501b581b5e06da036a0375c0e6c0e7606ef81c701c5e0dd6020824a80199692a309562214c10ce0436020b020b8083007ce448f212d80b6005b203e8a3e7d191e048208eb824fd18b485944587025490b428aab02d40cee849321241092284720475024fd1f3e848205af87d18493225b8097024fe0ccc4a7a08e424fe09248656425b01410111c058446b1a1ac919fc0680068f836580d100d76065ba22fd0cf00b9a04558423c2ea4100517568cae4655a32a921ba066a05ef8332d0bcc87364737a180419240daa06d781f451c3e0dae02d802d7c082087ce47cfa10d815ae2bea0802892646572204c246e896e025c02af8127e8dd74376237690ddc8daa036b036bc0db406e8070f8396c1ccc0dba06e3038f81c8c0e4a07390490122128bab42e882d8816cc05b4084501f451f3e87ce421902b98123e8afa456b016700bcc85ac45ada32582e84315918b6923803ee216d0211407ce4219112788950cae825b01005195c919544298217c086408470212021180f9c85b002da016c80fa287dc47cfa33e823cc11f2090c031591cb68e5e46d5036bc0e6c07340655a32a918ec46da17568cae42e8830e8210407a04311018840bcc863c0655a39991cce87344735a36a80dac0daf036d0389c0e6c06e0038b01ce81c5e0e5e06eb02bf819968c5b448f2165111ce0b8f02b6019b90b148540089d0cae4723a39291b540daf072d839981cde0c564655a32a918ec44a2195c91cc08ec230e823ae90820723a39290f408daa06d7818881ccc0e6f238911c318b50bab461d042080f4086210818217990e6c863c06d503998655c32b91cb68e5e46d5036bc1c8e0736039a110888830cab865721744236a8e474725236a81b5e0e2e0733039bc0b288caa430d0323c665c2ead195c91a208d5236a80e5007360665a18600bcc8c92180f0bab42e8838b81ccc05944655230c81924179a175685d10647843751ccc873446d5036bc0e500e2f0603816511864179a08028cae485a2452911e4084a04830241c0900084e07b521f4516c40b5f02e601f711f3e8cfa08ac81639163c8c3a022b01e8122c00c5648b4045c019968a960280237e91bf68daa036b039980e48437618ec0c360655a39991b540df306fd0273c4ff424990e6c8e7246d501b680dd006ee212308e7127f0926472da39791b540daf06eb8374c848c19591ad48d6b435b233f80d000682035d0365c1ade0b4e4645832dd19e40b8b0ba90cae424821ba11ba48dd34375237591b5406d606d7836c80db406dc03710375c0e3c0e47039b039d80dc00ddf072b8385c1c5e0e5e0389039ac201c110f062b2449c0fb88caa488a03398665c249917568b6205b3016d00fa28f9f43e722c9c15cc0afa456b017990c000bfe0310821490b5c8963116d0bab4655a32a90c740bfe0bcd0cae431204415164e07ce42da01f71195690dd03350ccb849322ead195c85d1086e024fd21da0ccb430d033680cd4061802ca22afd195605e644b1012c80fb88ae7042922d880c0405ae0fa30bab454b843740fb88b6205b3016d00fa28f9f43e722b98173c0afa467722b58192c179a21ac2eae17568cae48600332d21a407dc4655a32a917be0c8e0bcd0bab465722d8816cc05b403e8a3e7d0f9c8ae602c902be915ac05e6430e2325814fe05ae433b0abf8657215040c34066c0335030d8113e0cab04a921f7111ce0b661f3f108e080704288092086e846e9a36a81b5e0e47072f0316d18b48c2a061d040c00f40888e022b10458200a2499120e0480042781f450b600b5f03e723e7d15f68e1f4389236a81b640dd70375024fd11ce12460b8c12620e6c8daa03740387c8434241c16c41f4619fc1aea1866179a20ee0b5e09210446093106800d650456050301181163e90411a1f0cfe1a1f088e0583211850d6486800d11040144838213c0fa2907102d807ce85af0afb86d506e8867f0d638457849885d5a32b91864061a203b0401449321cd91ce48daa036d0371c0ddc0464446522128825c1005124c87364737a39c91b540daf036d0371c0dd00dae0377011911194841044190224c1236895e127f0458048da252c49fc316d2060316a08b024fe0b088b1f48208d638240893f867f0d6a820821245106e15fa0dd48db20e250dd6092108e6127f0bab42f3217c00afc857c45b98aea83250caa85438134427e42ead195c86210311017990c30332e14e604c113bd06210bcd050220370bab460b030482f342ead195c8c5b462d230cc186c05e643100ccb8543813444f9c100109248fff07c901f601fcc404a0db41c9a102484984340a1a08348c32b919ec067c1997040145d5a272d1394898e04c781358135c05e6420821c990db436ce

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21517 25612 == neg 8 ||| neg 20 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21517 25612 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b40 : f 40 = false) (b44 : f 44 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 45, 65, 77, 79, 80, 89, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 80/2=40 by decide, show 80%2=0 by decide] at ek; simp [b40] at ek
  · rw [show 89/2=44 by decide, show 89%2=1 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b40 : CertH5.Sinz.extAssign p w 40 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (40 : Nat) = CertH5.slot 39 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, true, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b44 : CertH5.Sinz.extAssign p w 44 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b32 b38 b39 b40 b44 b48 b96 b103
