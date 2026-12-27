import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 110512261111943)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 118482109704489460334379140) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 9346855575561) (leaf 44531361898505)) (.fork (leaf 44531361882121) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 31337759301653)))) (.fork (.fork (leaf 31337759301641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 97318121824393))) (.fork (leaf 128104984289447) (.fork (leaf 128104447385737) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 61027123585039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57730333810761) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 119310502109321))) (.fork (leaf 119311039013001) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 131405666967695)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 114912858317001))) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 123709085556937)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 51132995625029) (leaf 51132995624981)))) (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 141452438435198677238186132) (leaf 1761367))) (.fork (leaf 65427317923927) (.fork (leaf 65427317907539) (leaf 65426781003847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 52232641437727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025179297) (leaf 123709890961569)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084387)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148707174052606756504830124))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))) (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 70926084153425))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 2023543) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310192311) (.fork (leaf 151729562420147570182111414) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))))) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4243725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4342047) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4538761)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4489633) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4473301) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4489693) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424173) (.fork (leaf 4489709) (leaf 4456943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 38387613732) (leaf 38521847846)))) (.fork (.fork (leaf 38656098346) (leaf 38790381618)) (.fork (leaf 39327498320) (.fork (leaf 39595999320) (leaf 5374525))))) (.fork (.fork (.fork (leaf 44834103871) (leaf 45639508545)) (.fork (leaf 46444913219) (.fork (leaf 5751477) (leaf 5833407)))) (.fork (.fork (leaf 5915337) (.fork (leaf 49263829579) (leaf 6095583))) (.fork (leaf 6103631) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x52e47ff23ffcbd0484a9039901d401dfc078a43c603c7ade7411e90a5c8ffe47ff979d9116c08fe039703a7c1d8c876503b45bce823d214b90c908ffe47ff977850a2a0a2e051781ce00e74075803c003d9c0f680f7703de23dec0f7c07c003e0811f011f6064c03271779c1edc8f87433a0276c0a5c8ffe6f0a22fec17fe05fe09c8a14501ade86b846bb219d819de067c06838343c0d6206b403628359c1adc0d8f067b978b114ee0a7b02a0841d525040edf46e3a1b951b9cbdb908fc81b440da80daf03dd237680e44071a0394177c9fd4410010a5c8ffe47ff82c6821865deb076fa129869aab38a422d21438143e0c7a031a1786516b6141a0f753e88621b2277c13bc35b5274d0ffe428a02c686914052e6ef7a29dc14f60541083aa4a081dbe8dc74372a37390da206d406d7837680e44071a0394016b020a03db903dd250090d528d57433b033d80cea068a1b50214380f52d652494f5deb163a28ebc5799333a0b5244365f2da2d5c76fc2b181f0e85b1033a014507ca12b120a5c8ffe6dfea16a4bbb08731078303c7c13b76dd2080288f6429723ff91ffe5da04208021ec09120e7a03a2a3a3c0e900e9625a2b2ca01cfcdbec05ff817f827228e9a46b7a1ae10d728d7645ad819d819de0679033e0397d0e848cfa068781a440d5206b10366019f81a3e0d2706b3835b81b1e068c0365033dc79e491fe22c604b8c23f20a5f05330287eca84100511ec8fff2ec12209c117c08bf04870243c1cb60eb70763a1d981d9c076903b5155f80a5c8ffe475da3b5d16b6074e43b0370910a5c8bfb2cbea4e450a68f3ca0a5c8ffe6ebea3f3c13b76aea0a5c8ffe47ff975d90f988f9e03e95bce829723ff91ffe5c122eb7a18b0b79c1fb21ffe5c5b07eb03f680e880f7a07cb83ffc09945c6707d7228985a540fff07eda14b90ba48ffe47ff816b8181e05b003f121dd913b604a62ad634e5cba188a86053b829eca932885e043b885310da086d246d3a1b551b5c86d106d301b500dac0daf06df037680df407220371037e81c9c06f9071b0d8bcba5407a569fe214387ef08f5e42c60e40d1f748c6e289621915184c51fa0a5c8fff026e174781ebc850e275588dc11a1e8676034e01a82e8e4261c294b59a608f4852e47ff83d7909e408da249d813c0ba208525024035a643cd410018b5c1c01420115e88324219251ffe5cb7442f021dc42988ada02b701b410da48da746d721b441b4c06d406d7837981bfc0708038f01c880e5206de037b01bf81c2e0e27037281bc41c9c0e3611089734c0f4adcd7275588dc11a1e8676036417360150e8a470294814b01ebc865a446d124ecadbe8cb65607053aad23052e47ff81438ac103d7a0a5c864947ff23ffc0c4404dc29fe214387ef08f5e42c60e6681f74d12c6e60214800cb48c2e463f14a1847b22a1d0a540a56048b21728114e24b742be0585829723ff91ffe5c682e4621370a7f8850e1c0f23d790b12058c1bfc8d73c935224a747dd21b500e000e5a2e5002a1daf38d74a11ec85d24324a14e8147e0520048b219690b920c7e0337219150c3c063804fb013e0494085e14237148ea803c23d90a5c864947ff81e95474486d4037281bc40e000e4e2e3aa14381ebca069029481358150e8a3f0290024590cb48c7e6d654ada4324a3ffc148e0529029603d790cb488da249d95ba4adbeb7f976f935cf4423052e47ff23ffc158c24bc428a171747d6007a542765c5c84eb96fa6ad6414b91ffcdbdf029723ff9b79e052e47ff371451f0d6f3a0a5c8ffe6e0ba2b18b828867405ad971080ef20eee2ca336fb013ae04ec0bff433f8297217450c908ffe426501450b868860a060b01fb8174e05d62c14a13b2c26414b91ffcdc232e1495f6999f889d7027604e457d603cf21e8f052e47ff21f9179e4139104edd5ac8297217490c928534029a96519ab588c5f0318018c40fc8946e5b1111ac2ca33482c3ed41fc88a83651a0ba48fff05dd818201d1c0f9b07ef03f5d0a5c8ffe44ed956b11dde84a62e010daec3ec43ff927228b1a25a3ab5856dfd6f5cb7f08f9b07ef16f04777d6fd11e0c0f1f2de08edaadf823adc0ed25bc10e9d0fff2df181fb01f2f6faa0a5cdbc01ffd5bc1448b0ffe456302c68274e2d2344ef3e02829723ff9b7b25bde43e85bceadeda18b0b7821de60a5cdbce1ffd0e962de68e5f829723ff91ffe087b072d81cc40e888e8e03a50276eca3414b91ffc8fff2de0a39e81d6e0f0603e503e5d1f3607d004edd85885135bbe84ed01806ad6446b00ba2864847ff96dd0b7605bb2430401828182c0e8f03b35b14aad622feedd7c3f3ed5d43ffcb7568ec76dd38ed787ff96e991fae87f0433a5b738324a3ff91ffe5b776db9a14f00a7c0542033a033980ce20fda03a283de80f98065a4392a39391c9e86d1036a01b581bb406fa06d381c68b6f48ac609c8a1ae51aec8679033e01a3019ee11fe08fc96dfc163569ee0a5c8fff028703d79ac8e79ba1ffe4ad150a60fae87ff83f6d1d3553621e35121e080288f6429723ff91ffe5af442c496c75104e045e045f022fc08c0048604870243c1d8e8766076701da8102e040e2ad622fec0c4c0c4f2cbe83aed9588885e0265012980b1859d5475f229ec0a82502103b022d58b68e850e03ab3353a690c10010a5c864869c186d3d473036ab275581d511a1e86884344b35380cec0cef033c81d590d020d26034e01a800d900cff06cd01a14927646cc027816c790c64261b029cb5b7d0a028c760af8acb900ca284020457228ec22356b00647c17450c908fff2d7b96ae8b61c860a060b03a3c1efc07ce03f702e9c0bac584c1fad0401447b23ffcb60c8412024401d151d2f2a821ffc8fff2d8003f680f980b1ab57f05d24324b651918be0630065716a8d1ffc8b175b450ffe43a402c6a810417490c928fff2d61a2eec0bbc0608060d01838195e065803a403b38194c0fd76ad622fecb5c007d85cda4b47858f16b30958ca14c436821b441bcc0715039101741191e86392d62223d915dc48ae479ba1254092809df136d040142a091bd50da80da7037701c104298b38a489a1f7ab574052e42535ab591dd0e46829723ffc1f5ccad942875a5a87ff83a1c0ec407e643f4d94687ff96abd1cf6075c03e621f4ac3fc19251ffe5a9f465703a5c0ed407ee07ed291311c8e86d42d5113f6c3ed4b3f41f7e858e5c130401447b23ff91ffe5a66456316a18ab5893a805fd818044aec5a8e445f022fc121c597d1d8f0fff2d4481d141ef43df45a4708f66c3fa122258e417450c908fff0305030581d1e076607bf02e9c0bac58481fad0400423d356b12722acfd1f0584ea01ade86b8435ca19d819de0679067f0341c1a1e068203460116508b4c4cb63150fff2d2816974b4be585807eb12b647d743a3c95b239fa0a5c850e2d2a03ffc0e8a0f7a2568a3d7971da3eba11ecd87f424412c5c73f4100511ec852e47ff81178117c08bf023001218121c0ec743b303aedab58c8e7256222fec10bc5a30428801438b3008756436a02c78b2144d4e06dd81bc40de859d542a0b892829734e0c81c2075466a702c780eacda07075f36828a0a025e9433b019d40d020d2603640e6ed0d108689606e033bc0cf20d4e0359036680d0a5021022cb1b300ec0b2e4232b10bd129848632029288cad30dc34590cec50504bd35a0412ee967aacf0411e90a5c86754677219e10cf486760677819e419ec0d07068781a900d040d27035081a300d3c045956d80b4e965c804990292858f1480cb1de16ac076051e52387d0e2086d106d301c880e3207263b53245d423c21be91bec88da0368836980ec08718039283918ed4c14b92c9e59a32ce1a1438b3008756436a164289a9c0dbb037881bd01c9c389261b7a29d81336733aa706075466a701d59b37286d407170393886deb3981c8d071a072389bdd347e863a1f2101d8111b459af2a4e84788687a1a250cec0679069301a700d4006852a4e811658cac32e4368d0ffe42c6018986bb08ebe436a140840e3426f74d1fa1d81a93a0632031d16600369ed38311cc13aac1a1e86884344a1d510cec0cef033c935380d0206c806cd01a140eacc6cc249d8986eb6fc14b90a1c22be0ead052e47ff22ffc0bfc060109c8a3b5d1ade86b8435ca35d90ce80514033b033bc0cf2067c067d0343c0d2206a9035881b300cfc0d1f06938359c1adc0d8f034601b2819ee12e303a7247e423fc594f42d482d6c8b183b9e03b02fa5d14be0a66058d57ca87ff22c680a5cacfd099601d519a9c075642873bef87ff363e51d0c076103c401f281f2c0fce03f4156b117f6549b456302ffc0bfc060109c8a1fa91ade86b8435ca35d90a2806760677819e40cf80cfa068781a440d5206b10366019f81a3e0d2706b3835b81b1e068c0365033dc25c61b7a03baa47e423fc59022c86a38b90da805ac22c612d1d5a30c2b01dd807aea37caf8140b1c1f720ba48715471721b440da8071807238d81137bc14b90b520b5b22c60ee780fc2be97452f8299abe5414b9b1ca8730074f03bfc0f040f1703c7140941e0e876c4f8001e450ce805b1294032b110a1c214c527b0efb82e8a1921b0fe8bb6062d0316c0c5c0c5e064f01d241d9e07c203e881750192c588403eca1fc50ce80778426501450b16285892c5aa2d5cb186043a0297212988544a4e4450f96254d454150420ea85cc2076a371d0dca9072442f01b440da80722038d041406366323a1f8e8b5b1adab2eea06d414b91ffc8b1a021d012987348d8a1483aa1b950da8071a02d60c93020a058951edc8fc7ac4f03f1d16b70a8a0a5c8b572c4aa287c4bd28676033a834584bba795eb12086856c47019e41aac93aa08b4844528750d07434221a150cec0cef033c819d41acc069206ab4097856301fc50b6204ca243207788200211e9b0b08408043f01ce40e7807462ad632da00e7cd86003a6219d00b624ac4442f014b90a28214c59c00397949ec07414878a12981cdc8b560342a143811b4ffbe1ffc8589062781d310ce805b12518a1452093c17450c90d82042ed01828182c076407bf01f38174e05d60777361201f5e8fdf42d8c865856303f7d0ce8052e47ff22c68094c043a028a160a5265813af59a482fec28d685361dce2277cb06090755edc8fa481f8ca398b05134852030a97a516b6067607e3219d6c1451c1a031414b96692146b429b0da819d56068948ba90ab87ff360291d5e07b503db156b10ee0d80b49c8a35bd0d728d76433b019e40cf80d070346033dc16342cf219e34b47a95f8f6f87ff35da5158c57952bff01dc4ab5886010bff01dc836f413a89693040042e8b5f690a88054502a302a3cab8a8bfb07d3219d00a2857f0021d57ea82d48159816ae4a4443e430369adac14b938e404a60567a1aa91aac8cef033c81ac80d0a045a50da8515d16b640da1acf4a44aad624e451ade86b946bb219d80cf2067c068381a3019ee579b47ff32d1d16342cf2265d0400423d35ef03734d7b202328231c0980040a424022adc159e842942ca943d82002239c08d813484205212c4153c041c4567a16810dac100108f49b9a42328231c08148480444f82adc0c908ffe55a2824e90ca28c7a05bf85ed10b2a0b2702cb02b3d0c4c32fe18dd59a21ffccb47458d0b3c8275042b0a9b50400423d21024116e045c045d83ad8ab588ed645fd84e450ce80d6f435c21ae50cec0cef033c814501a1e06b106b381b281d36d7762419a16240874193f5f493036a157419210b520b5b0dcd23afd0ac805650597a2d1d0b44859946678197081655d9d1d6d3d6eaec88544279587c6aaed22fecac7e07c52458a16a41dccd75b428a0fb6829721328ae3484a20543029dc14f6054102e6041d5129e0b9709410371d0dca8dce69cb81b440da80daf036e036f81bb40702039101be00e34072825a72778416b607d56b99b5cdd0a48571b0f5907a25264abf0c5f8e3cbe0a5cd71b03d6213c80a1c08da2b3835c740f44c6561264b5ba45f8609fa607d08fec82601a5f063701124155c500d0fa904dc2b4056d9ab23a4a7829735c5d0a714e5e0a5ccb4e433a02d6c16be07d56b3695a300f5888da0a1d95b35148e04a60200217450c9089e62b6d95ba4369ed6df60980343d0d108689463b831d80cec0cef033c8d4e91a4c06c80a61233fc1b34068505e382f180ca295f15972022b921ee0402088d11ed442f833b90cf48cef067b0349c0d42069e0af894c08da7a93991a1ec0d809e104dc27a1b31009d5636ab241b01f51a7328676068786d3d1e5eb93842c4cc7382972129813cc047a4297217459d5636ab2b56247b50868085f033aa33b90cf486760677833d81a1e0d4603588349c0d42069e0477213c0118e04804292858f10a72c5ae22fd15f1829726d3d1a1e8676069314e640f44d691436a0369c0dc006f806fb8b49509e45698429286cd51e5e8917762b04014297214e529848a370af8b03e8b5fc1b940de20dee03800393a07bc27f8ad085686426e050ec75643cbe0f44943c63c50a76029482958acf81e8a0a5c84a627558daae6dd41925acf056686b3924a7829722178094c392151bdb3080797c1b5018dc4bb60a5c84a61b5585398297214d40a1c565b0f5924d609a105d25bfc81915141c064002830283c134c8dda436881bf00e3012cc48c908f64324b594c0f44943c10348261c0a52f44209b9590e0ba48649590c1591d14ac065a463701915141c0640096604d082e92c76d9830898e6427143b0797afde196b68deeabc648b16583016a416b453f86af4814b9094c1b2529cb958c50a18488e59175628453b829ec0a8205cc2a45a2e5c172c21cd9837052e6b03a14381eccd61c15b18d711935206d4037881bd00e013a96429886d043692369d1b5c86d106d301b501b5e0dda06f3037f80dec06e50378839381c6c560915b1cad8a7f21b0c84ef4fe1847b322381eccd5ea03d424600130e05291ae221b500dca06f106f701c000e180e4e0543b57c115b4056e275928fe5147e96de11ecceb25b4fa188009aca5b809d504dca67705400803a39390da80da710a65231aaf0a19d07d34857c9588a14c46d3a1b500dca10758ea5040042e8b56b10a8a0546054702a3c080c05d505d781f151f4c867402d892b1110bc55c747ff2163285ec14508f24873e0f8a8fa6429723ff9ab6285a905ad81dc5163404a6021d0d70128ae86aa46ab233bc0cf206b20342886d422d41dc5087455ad1d200f8e82c74aa08200a23d90a5c8ffe47ff95288aafa8827045b01178117c08bf023002438121e0e5b03a803b1d1d9c076a040b81038ab200ebb458d01d39094c48e76cb10ac6293883af9163e557e2562221781dae867429fc214b9a0a885360971a1b210d948676033cd05a82d88ed787ff9559d0e600e9e077f81e080f10078a43c603c78a04a0f07690b12b110f22852e433a01db10a28214c6940303f5d05c17490c928ffe47ff95551177605de0657819601d1c076507ebb55600fb08b1a99c50ac629388b6e8a3661f7a1ffe551c07ed01d101d8c0f7a03e601f98a7f4d235426e154c4aa8a8ac62a4d24bc829723ff91ffe0fae6074a2c680a640a67029b014e025c6ad2c036421b290cec0679034a019e089ee44ae7c050ffe42d49549c9a34c0e9458d04b8d774486ca486210c387ff892f10b5c077644ef01450181e54a3429723ffc0a1d3846aa1e8e8603b083e580fd2551342d4933f1158d526e1ffcc8c8458d0b33a66f4100108f4d4fe445b811701d5e0eb603b403b59aa0485a902d892d9c75d5540096303aea1d3685ac532105d24324a3ff9a98654cc2a6ba2b18a9b0d4ef462f818c0195c0b1a16670e6da868c3ff9a9d68b1a16674cd5829723ff9163413a816671537c99c854e042530fe9c99b52d1e2ffd53660a184ce42a6cb2d1d4aec3e265b7b42a7906707c48d9305d24324b346d9a348bbf062f818c0195c527107dfa2c7e8b8c3ff90e72073c03a50b3ad0b180b1a073fb205439f416a4a97e874a0eccccfc829723ff9a96c8ac627d0333f10a700b1a247387798297334690b6254a4428614fe11f4e07f203e201438a4e20f6643f033fe0a28a514327ffa137295341de98b253eba080288f64208012240e65343a39740b560ec14f260fad5110448b0fff2562216a4a9228515039c83abca57e3dea1ffe548e68a18ec687ff9522da2861ef20a5c8fff28a181d101f2e077662c91512c1ebc850e07ff926a46b9e4f3e47eda2feca7f8b7f92394a1b500de20dee072d151c10e3086d106ed2d3682e92192593588dda46eda1b441b4c06d006f7837d809e4544e2a2e2259c12dc04d602f0a273d187c05fa480b08f642e92192513ee84fc42489257818dc0638048b219690bc2893e061f066e82e9213143ce0e1ae1ffc8fff04ff0d7110da80dee072703f6d0b5c0c0f02d80dfe4a82407a55fbc216301f74d42e42630263849ac09a746ed21b440dc206fc038c0e40da83490120ba489a646ed21b440dc206fc038c150910c8012cca835040142e921925142e86455b17a216818dc063811ccb80582e9219250c800c7e0d9d817850cb48c26700708f642e923ffc130e09a646ed2376d0da20da6037081bf00e300dbf06fb01c709a1a079a42f0a259c9a0a8638024884fe87ff94fd03d2c3ffca54c1e960ef2077203b88397e917c3ffca7dc8544073d81d709ecc1f320a5c85d147ff94e581fb40745076383de81f2e07e607edb4e5c0a284ad942d4816b80fc4bff01b5593aac906c0fba69df210d023da86754677233dd0cec0cef033e0343c1a8c06b10350835d8a7848524046d136d80a72c5ae2620117e42ee54f00a58d4baa0ba285f2a60f047a447b219210c928fff11b82343d0d10cdbe033b033bc0d90068e29cc83d790f3489df051f0259c617286d4037281bc40de80e4e04d70e4e87fee04d8448b21969110c092e0333012010ca288c7568f047a66ec852ea9c20ffe8200a23d91ffcd346422f022f8117e046004870243c1d6e076a076bb47910ce805b1042f14e0d189f239e0ba284ca241b014501d7c8b1f281081d8116ac14b127558daac369ecdbe0687a1a210cec0cef034c034d80d3806c8034701ac809e0535942f901771178c0bc702f214d8809a94c120a5c86484292023682c2ea4e6429ca119418ed166208f4852e696305de9a5908524052701d590900a2be52462231c0da80a7b15a3a1c281c9c0e560443388f82e921925a67c8c5f0318019581d2e4f490fe5533b474381f2a79354cd0a66c5337295fd31aa95d8e9a873d01ed698dc14b90ba28ffe42990313c25c686242473a1b210d928d9642ea82ebc1f4c86760677833d8a5008d77069b81a680a24060247ab225dc80e54af00ba2cb06246421328911c05a905ad01f9559164eab1b5594bbd0be4353a45e302f1ca60e1b4f69605304842f847b52b14130a08f4852e47ff26d3d1a1e86884344a19d819de06790693034d81b3406850261211306b8e845944572189421ee8dcea57a52c6297514514a287402608f4852e432423ff910be11ed433aa33b90cf08cf7433b033bc0cf2067c068d81b301a4e0d370365035d82e260651696422978149c0480446382db8568e84540271230d8188c4b60197f10104b764d22a960a47b50cf08679034c84d48da7a4884687c1ed4960c1f12a5748fa6428a5280a58301328911c0f66641b01444429887e043682369d1b5c8f3b436881b501b5e0dda06f301bc41c6c09ae9fbb052e6922a297c0a6205320292140e4080085d147ff949f90a88054502a303adc1e0c07ca07cba3e6c0fa00f5647d321448a50007c54e39085100ad086a946ab260e90cec0679026f026e8137e0d36034290538563016c656cc17490c928fff26891121c2d14526f42ef032bc0cb00ece07ebb3cd43ec43ff90b192c5a1ffe525228c2b49a90eb93cb2080288f647ff94969117c046004870243c1d8e8756458f03b5d0ce805b10289145243a743ffc9e4c4f9742d4923209594224568880fdb82e9219251ffe0c5f031801958195c076a07ed3460d163c07795b25d172a91501de41dde522d456301db0a19c523c4783448783b881dca918417490ad80abe126b124f02f0c3ff91ffe0fba42c64ae082a135d09122a1d38960c1dea7c2c50ce03b8d185829721298a390885e021c810e80868085f290f03c1c1cfc07c5a30b0fff290aa12a40f04078803c521e30958885b10f2305d24324a3ffca4148bbf02f0019540cac0fda6562216c43f943ffca39c50ce2900a15101e0c07ca07cba857e553c10010a5c8fff2243849a508148455033aa33b90cf086760677819e40d820d27069b81a640d9412e328eeb47909faa07cc2568a16a49f2e850e089b347447ff4100511ec8fff04138243c1d8e85b1954f0ed707d383ffc1fb6852e47ff320c90b524f974287147400c508c3696ad0ffe4623913682e922ef80e900ece07cd9407c934c17490c928fff2883a3078a36085de05df032bc0cb00748076701e301f360fd768a58d92c2d142a2c03ef21f610fe0867402d8c4ee87ff946a109520750077f81e080f1050310f150400423d217450c908ffe686714604a30a854502a302a3c100e07c54e39015a10d5286aa46ab260e90cec0cef033c818701a2c06c8067f81ac80d0a1fd80328a1169088c8cb7065d812302cd5121c2d15346a0fa0168a0fb505d24324a3ffc158c516f462f818c00cac0cae03b501f401fb4d14b1b258a8b01f7e87f242d8d0d087ff945810a880eb7078301ed40f940f9747d3216c4163c4ac468b0a1432419c145214f4100511ec8fff224394519104e045e045f022fc08c0090e048783b1d102e040e076ba2c780ce805b128a58d92e82ac3ff9189d239e6c96501468290ebea826d14182a10d73e56b41504935241d60a5c8fff07bd01f300fcc0fdb683d944410b524f974286014381ebc879a44ef8c2e5147c0967036a01bc40de893de0c928ada056d821dc429886d043692369d1b5c86d106d301b501b5e0e370391038ec1c9c0e36288a226380c80064545fd231b8960417490bc2a4d6031c0bde829723ffc95a2cae34286014381ebca14c683e0da7a81c817490c928fff287921778177c0caf032c01d201d9c0f9b07eba1fc12d14067403ec22c780b624ae22816c4ef820021745a19c50e642a2815180fa050e703e2a71c82d3815a2158d4326890e168a2870a1da8a1783aee0ba4864947ff9433d177e0c5f031801958195c0fda43f921f69163c05b12571140b41f7e85145ae950bc9a350401447b2104009120e7a968b0fff285e215101d6e0f0603da81f281f2e8fa642d894090a05a48151f1d047a447b214b90c90864947ff9121ca0ec0ec707bd01f300fcc0fdb43cd341eca05a0fba458d942190b524f974286029980a1c09df07af2d711147c0967036a137510dca06f1037a039380d8286c244d70e4e87fee0676067781361122c865a468b01b200d1c08860497019980ca2848045b712d6829723ffc9588cae34286014381ebc89df10a62d71181ce93da0a5c85361f77a14500b532b66080288f6429723ff9a09a8827022f022f8117e046004870243c102e040e076ba2c780ce805b1282b214d825c6c8e7436421b290b180676033c83af90a280c0f0687819e2811540b41d7cd04e27d721450181e0b562810876082864fc1829733f540fd407c407d3916094e728f3b42d492dd47dde4f2944ef814300a1c50111ae7926a495ac1075a0130fff025481d401dfe078203c401e290f180f1e281283c1d163d40a21ffc858c099d0315d26447f620f22867402d8ca6b85633b998297214da571d29519b2819261d9c05d24324a3ffc0bbc0caf032c03f5d0fe087d842d8819d227a43ffc1d8ecfd49f5d483267ea81f109ff03d9a1ffc8622038401c79219c3ced13bedc8a08028718471b21b441b5e0e0706d7069e42b8c1ea12300052904c391ca5304a06d463b30ade10a621b410da48da746d721b441b4c06d406d7837681bcc0dfe037b01b940de20e4e071b041d495ac4fe003d4246000a5303de09b809ae079da277c147ce3e60ba4867402d893f55177e4f4548994f2a960d0401447b22098104e08b6022f022f8117e090e048783b380ed40817020703b5d0ce84fb042d881d390a5c850e03ab2303c4922cd4e036a0d92c1b7606f1037a038b81c9c0b1e075f25ce90a82e15a1d76b6570e9d052e47ff33e5d158c4f9d27d1a22d81634074e4253010e9ec94100108f4cb652074b33f16cb01de608008fff04070396c0e88874a99dd0400423d23ffc9ece843e043f0396c0e620739039e03a180e888e8e03a501cf90e98aceb433a016c40b124ac4442f039790a5c8ffe42c6012981cfe88ae5704a1a150da8067906d381c101c360711038d01a24368a047850f40164443de0741451388af811b439ba09953d960fa53cae1ffe4f58445b03a7c1d5e0eb603b083b190eca0768075d23b590b632c620ba4864947ff9121c9a34cf3e45df8317c0c600655032b01da81fb487f24607814500ce805b10322b2b116bc61c8a0a5c85395b44a1a9108cab3320ba4864947ff93cbd0bbc0caf032c03b381fae87f0433a016c49604b64b151644ef87ff936c89e5287cc47d3a16c642fd3c7c2ffc4f2347ff81f99960c1faa0ef48fff256ca16c43bb414b96c9604a61aef83ffc9d4807ea07eda1f10579607e0644f22d680fcab6ab15b193aac144c047a429733aec1ecc88da2775b36d80a480539662001201125c089b277e0da811a1e867698a708f6467728e6119de085e079da347c935235cf04b3824e9122ccad60ba422df80b7806d49837047a429731ad49da686754677219e10cf486760677819e419ec0d0f036081a841afe06ca034f023b908cc08c70278012010a4af39223da36a051e20343d0d108689433b033bc0cf20681069301a700d400d66035b035f80d900692069f81ac81b340685269bb38582784d7110da806e5037881bd00e000e4e083a92b5a752c23d90c929790032d21358148c3ff8122d0d164346219d80cf20d0f033c36a09ccd0f3b87ff8303c0a284db307bd01f981f748b1b256ca16b80fc4b6ab27162217823da86754677219e10cf48cf7433b033bc0cf20cf6033e0343c0d820d1f069b81a841afe068c034c81b280d3c0d76272703d795a54047a447b23ffc66e886d4037281ba80de206f406f701c001c9c0e5a11089397514ee0a7b272f01e955a3689ae022a93984481e048044970245972741e6a0a5c8a4e0527b6a584c3cdf8a72d214a46d0a2a1e08f4852e47ff81e955a36cdb7022a814e5481e0a37024022359bc94100508f4852e42e8a3ffc11b408ee42330231c09e0048044970149495a8963c429caf3910c740c7704bb028dc09b8089b02ee213500f3485e204e32277c2d08061804d32e01559c8376a1ffe23981fd431c2047880d0f4344a19d80cf20681068b01a700d400d66035b035f80d90068526f201e9513bc09e69c292b0526a94d6087ff813c09a6e0f5e42948d711130e06d4037281bc41bdc070007270884481eecdf8443b885310da086d24368836981bb407220371037e809a0cd0d49ad05d24324adfe4134c8dda46eda1b441b4c06e1037e01c600e384d0d02f0a25b80c700aa705ef21915184c4bba08f4852e47ff813700f3489df26df0259c147c4dd407af223680a480539662005a32629c23d91ffcb5c4436a01b940de206f4038603938135c22111c9d12d5109b084d9448b230780af8049e049f018a10c302c3a0a5ccdba452f0293e63ec11e90a5ccd670a730a4795b5052e446d01492617c16c644f4100511ec852e4324a3ffc104e045e045f022fc08c0090e048783b1d102e040e076ba19d00b620c0f028a12b1110bc074e5b25812986bbe0ebe5516136280ec0b5a502af02e1c7c2a1e5f5af421c4116ee0da60393065a91cc0fea18e1036ab11e20343d0d108689433b033bc0cf20681068b034980d3806a006b301ad81afc06c80349034fc0d640d9a03429357c461886d4137ba68fd0c64063a26b323a9913bf34b22fc330be0ea8cd4e03ab31b309a6e84f05314a5d7853d815049a58075466a3211989a9c07566366134dd560a4d521314c33e82972192118ce04f42ca31e55437e237e90da20da6039101c640e4c93b209e04d3703ab27955457c86fc46fd21b500da20da6072701be80e4407191ec989fa8297217450c90c6cc1e72229780a4c05250bdf819459792b03a0a5c84dc269081d5911b40524029cb30bc98804c53444dcc34915f21b501b7606f1037a038b9c355217e46443ffc1f5c87c603ec03dbc0fac0ebb03ed4cf28200a23d90820048903a44b458324a52950c80362f4322a5c7d18dc0c3e0cb50649431c012e00c8a84fe463f0233d0cb48c27295d052e47ff333b80f8c07d807b781f580f08073e04ed922c5999ccb7642c4b444829723ff913b60b1a16758f8142d14448726691338d73672d2a99c0b9b425a38eefa66a9336d0fb8858e25a38775a66b2af2d5b7a851404ef3eb0a6674cd083dca1638968e1dc210ec2bd05a512c74453fc8348200211e90a5c864847ff216a499368738075703dec08f808fb032703db91f0e89db058d02d6c53d887ba476fa2bb82d7c16c70253010e8272c86a94355235591aae86760677819e419ec067506b301ad81b1c06b2035a835ec0d0a068a1a6aafea10a6c050e0a078102908cb2df60a5c8ffe44ed92dc41d7407c607b781e101f5e073e25bb214b9094c4b7522c9014b96c9635df03ea23ed90ce80b5b028a01f55982284dc0797a50ec98e68524984306484687a1a210cec0cef068b01a700d900d3f10ef97cf847b214b998444c2f051f130800f58850e1b55814e598804c3444970226c98a68676068786cc528f888ee46772217808c20cef0bbc8347c20ea0916449d2acfd0b780b7e28fb0648433a81a600d3806a003640585d983c1c9e48f68135009e010f442328194524788b3e065d01544e3ac14b90c9088c7051d823b91a1e8676034e01a800d9004f0158190f4823d2120120060d164911b6a0829721921143e04661b45814e511dc8a3a028e0343d0cec06c8260f0651846d01eb16172926796b7047a468b03479bc441b941c5c1075173d040146d381c68494e84144828013198e941e8928784bf1442f047b55a4a86754677219e10cf486d4033b033bc0cf20cf603728343c0d4806c10350835fc0d94069e083a92fdc79e03cbe0a5c8a47029481eb10a1c08da79cf04004297217450c908fff25dc2100808d84bbf44ff014388d6a23ec11e20fea16d560d0f434421a250cec0cef033c834580d3806a006b301ad81afc06c8067f81a146b8c1b35446392f1c09e03ce4429301945170c39b80da846588297219210a38053942930194573700c6757ad07ac42948261c63c4ba16482828fb883ac100108f4852e4797b2e350a1c08da11e208e607f50b6ab02052343d0d1086894232819d819de06790340834581a4c069c0350035981afc06c80349034fc0d6406b506bd836680d0a2769447b8149496fa85395e72213c1560a04f44c5107ac429492e25129ca8c611eccb81083a8245979e085211db3a2678fa9c1b950da8071a082839bc8200217451ffc8c57422d2106431bad9be25e716360a5c84a6021c81441379c3ff996da8746058d2b628200211e996ce4b63443f10de072f4100108f488b7022e3cf9a24392d28968f2d3e0ba28648426101771201b2d56617286d4037881bd0135d2d520984402218cc1946147c3ab244b38e4e87fee4a622d152d360f8916360ee0076e62c18edba5a3877283b722779f00c14b9094d0d16080288f6429723ff91ffe04110209021ec0910072e039d01d151d1e0e96074b92c9d0b524b29474d22d6c13b60b1a03a12397d2d9c043a025304b8d47ac39f90b623a6a0a5c8ffe44ed92c890b1328a296360740658e839f9163f28a21d34c2a595414b164f76216b072fc3b59163d2a8295fc4b135b25874e8324b2bfd96168caf03a401f610b62364b96054b095b258e5fa582a1fa40fac85b191914b0325774ad39b2592f3a56503bbc0ef3228a6c961dea0a5c8536029c12bd41dae0e9a2571216a48b241dea11eccaed448783b381d7685b12562221795f6d2ba41cfc4ae256a692f3847b216c495c4848903a403a5c915f2b1295944acc8a51052e47ff83b186c98853816a6a24592650a87a14fcac487db21fca2cbc19d00fe4401e81f614ba9190cac40fb50fff07eb83f680fcc4aa71f5d0fcf03f4c8c887ff83de91efe0f8693d30f3744efb75a829723ff91ffe4aa7431601d281d2e076803b503c780f8207d003f703f6913b6052e43f9219d00a281805439121c910ef286d1036b012980da00705226fadab87ff926dc953e8515039d01d6095261ef20a2920ce1ffe4a99474b01da40f844a930fd90fff2548a3a3c0ecc0f7e07eb28910672b27aa0a5c8fff2518a33780a640a67029b029bc0a7012e3569601b210d948d97433b019e40cf80cfe0687819e01a344a77439c839d80eb249e91ef54a3e65299299494e4ca6b0f234a682536929b11f4c85149489087b93c14a6a428a4436874d03b5a364c29fc90660e9a90110401447b222d8117c0460072d81d401d6e0ed76501229fc446e874e436a047b41c9c4a081fd4076082a0829f894884a4d43a8110d83c8d2919116c0e5b03a723b5d892cc9c7446f4436074d4a42875b910d87d3510d85224074c076b450b87ff81d100e8a0ec6076381e281f2e0fdb646923ff91ffe077642c64496a4ef046b0080288f647ff928950820048803a2b28990a283a6a90663a6a0a5c8ffe47ff9279894140ec6076381e281ef40f970265127a90da80e4e0513092f1442248d2460786b440eec858c0253125501ffc858c1ff54963a4f722899b74d23410abc1b454f2fa1c651b4c1c420a2805d2511ba593c0da80e2e07270447d173e8c0f0968a2b9915ce9606039122699134e86d102fe017b91e5d27a490282d3842a0456986d3c9cb875783bfc0f6b23221ffe0e5b039c81d1190282244206ba14503a64275c0a820542053f03ffc099409df073392745116c072e0757915a476343ffc9392873203a803bfc8ad21e2a0e08071a91790796075349c6836a35d8a4dfb27086c80c9b890cb0fff073b122ac7bd43ffc0e9c49ba473b122a87bd4891590c4c4361d350fff02c4926cd163c3b1e0a5c8ffe64c98276c1ffe49a7458f07bc82e92269d35dc4b320dcab5cd0dcd0fff24d222c783f643ffc93428b1e0f15499403a603ffc93388b1e1f2f0fff24cca2c787eb43ffc932c8b1e1d8d0fff24640fdb87ffc99187ff92641163c1d160a5c8ffe47ff926110a2a0739075783bfc0f6a0f7a43e10276e455c2c780a5c8ffe47ff83f580fd80744076301e280f780f97028a0276c926084a20543029dc0a8249706473877687ff925b581b3235e1ffe0c0f0d6886abd0da8077646f70393892a8494791af0fff03d2aa7f4191e8c8e4324afbc918dc0718432d21b4418f60dda04d3ab4cc4d3414b91ffe050e1ff603d790f4a89871c13120c5191e8c8e436881c60d9dc10051ffe3fea03d2aa7f4191e8c8e649c810517de484b61efd0718846d02d5a32b4174908a404c404d3213a91bb4862002fd01b46072c14b9448a84a61b201239c91d28aee206c8d92d17f640ed248da88450e4a8e4e4727a1b440da806d606ed01c68f374100511ec85d24324a3ffc35581ad10d57a1b500de206f406f70383c0e1807140727015d891da3fea126501e95150ea9fd02960295c0a520c8f464721969122c863603cd2fecd0da206d8037081c6081ca9cae05fb82fd8352c84720d5c06a2c7c4610521ffe3fec03d2b23a207bc3ffe46bd2358324c14b90a640a67029b04b8d5a5806c843652365d0cec0679033e033f81a1e0678068d4496858d8fba9bfc8323d191c8c6e35df0fff1b1f0fba82af02b991c0e8705436881b580e300724396548b143eb322d8163c46f9438aa38b90da206d4036801c600e082506229522b9d14fc27a442aa9bb5a40da2c7c0fb8c0d924320775a451322ac7b7c289e14fc1c480e2a05be0ba104ca02973228d0a6a48a5426e48a4a3e58770a40d0770a44f0770a2941219d0b120b1e913b48638eed4868243e1223090d24893428a1019528788ee6641b2a2c8773322350a2207ac5a2222fee367450ee06bc1288150c0a7f02a0841d51dcc86e55a2221b5017f646c9606d06abd0faa885e20982a2c8297214300a6a486b453b8150420ea8ee64372ad1110a1c06d405fd91b257ef007ac5cde07a2a4348af5e06bc19d2364d036551651b250a2920d2099447cb426e483287732289890152042080285d247ff815200a92054a03db03e580f98881a03e321dc98f9684dc242583e3d163e0fa7433a0ce4d15a42bb81ffcc6c9433a014500b180f2e44ef8259c147c405061502253c1b8e86e6436881b580db80de603790112888043ff90b18ffaa8b048674886d47d7905505d246ed01c8809a48c8f51e822f6d459c14b91ffc84a6240d23f38903c858c16a68ffa90fd4850c23f9879983ee22c7c6c5ab5e68df347e523fe9201990260fbb458fb5e5853fc80887ff216308e6851ae4df486d410eb81c100e34214c8ac9100760c1224382a08a5f637ad1b250ce8051421c321624163e2dc45ff52af5dff643df80f88851407ff21f110ce847f242c60ffa90f2a89df7fd9052e5b5d21ee510ee043c10a630a7d163e06d0428701b440f548e0770fb052e47ff233780a6c47da47bf01f110a28429f1b5d216316a6d14a11fbe8514893b07c203f402898526847cf083a9035d0ce81fc60dca86d406d381c6a2bac14b98eec850c029a014388f1c47bd43e101fa01e9e87f144ef019d08f25035e0c92c7b5432c91c140fd487ae433a0dda915f51eb91efc07a647efa27780ce847927feb08f64324b1e510a300519028d028d8120c0485079fa1f110f54b60804ef019d0457c8987036a037b8139ec798443bc6e4898c230fc0da224d6620546c9433a449d82a0841d50dcaa1cd389b040143db03e580fa2081f12bb81e851eae8fa742948261c0ce80c0f21503018588ec8dc74372a25380da206d40988a1c8809f2323e0802852e42e923ff98ebe854802a481ed81f2c07d112bb8276c8eca4767428a0fa787d3a19d2030c41d51b8e86d1070383e9d163c8ad28e9087c203f403d3d13bc475150a62369d0da806e50727041d4200e0b1e43af052e47ff31cb459628bfb04ed8289881ae9e7d4993052e42e8a19211ffcc6f4238211c890c140c1607e701e9913bc09db025311c988e5a2afb07dda16300c5486c14362219d80cf80675068b034396a0c29fc20ea86e5436a0369c0e34250649910cde07efa1450389b0a8211ec86496389a16c816cc07a4638291c500fd486740607814500b9c912349930b1e466f470b4543029fc0a8210754372a1b50355f160a8e122ca98d9306748ae523b64463947684ef07a684ef07a490a621b411b4e86d1036a01c541c9c0b1e237a91be4200e9bea11ec864942d902d99af442a191b6c23d90a5c864947ff212280a300a36048303cfd13bc46e4442f0276c0f88851420c507c4a37081ee5163f1b3e15dc07c45b04019d00a281ad10d57aa7f40da80c8f46dd81bd01c7c43fa03caa26d909b284b40895362d0f7346c642d4c6c982002235c08d4afba0fe40fa703f84582a351a29fc0a8210754372a1b990da806d606d381c680fe40fa703f803ed94298174856d88f3b86b7a1ae10d728d76433b033bc0cf2067c06838343c0d04068c067b86cc523da08d7023509da53a5d18b00a5cc5db446d012980a5cc656233f8ffc06d560539634aa1a81670a1a868b5c4689023c223b9086811ed442f819e92b1a0cf60c9e21a78e38410011a1e86760693035bc298494790260a1008108e57a20a5c85260292919dd1a1e8676035001b22339c100108f088ee441736a282e8a3ffc1a1e86884344a19d819de0679033a834580d380d66035b035bc1b3406850278051e423da2c0e617502e188cb085f11a9d22f18178e986e0800a5ad33f70400423d214b90c90846604772343d0d108689433b033bc0cf20d16068f034980d400d6f036401a381a7e0d4e0359036680d4a14791582918bd14bc05260292916bc0ca28480528e82db818ce2b47459b210642a9411e90a5cc5ab0c91052e4292116c08c24c5db446d011986d1288ee428e028e81a1e86884344a19d819de0679068b01a800d9017da469f81a948b5c2b0504bf9ac9a2ea814b90ba2c5db459d823688b7cc5e80a3c8daac23da8434029ca19d519dc867606778343c1a8c06b10350823b98b5c08c71a9d21790178e36a0442f833b90cf490c64677833d80a3c889b068f81a7824e8893a427802cf887a435bd0d7086ba46bb219d819de0cf6033e0343c0d42069e067b813c22e141fc81f4e07f007db21f9516b515ca0d9086c94365219d819de0679068781a840cf00d3b027801fc81f4e07f007db315c916b445c2446d07e58200223b9327884652979052e4a58811e11a1e86884344a19d819de0679034e01a800d6406a522d205398253052e82332d3282e8a17c818ee14120a7290130bf1a14700ca2b2e415a2848082e8a1921298484f00b0ba17c821e8846502ee271400aa20bc711d186518297214300a1c0f665aeab9a38971afbbd0d948679033c11eda2c40fb688ff047e40a5c850e7c230ffe458d04ea00f508f3b42773e26829723ff98ae48541083aa1b9513b606d406d381c688aea0fb6458d39a990a609418163d14aa0a5c8ffe62a1a276c8aa4850c22b182c78448621d7137d21b500e08071a1283254d8297285310ef486d046d3a14380da206d407b3237981bfc06e50378839381e76900704efb99aa2a3a85311b5c8daf071b094188a9207e0458fa1f587ff2163229d4abec59629b0c05fdc53a87db314ed0a5c8ffe44eb813b013b43e020f511b7a735b4530442f02c780a5ca20350a6287d40ef487e042533fa98ec60ad8c163c26fa436a0369c0802c50e0ba5052e466f014c814ce0536029c04b8d5a5806c843652365d0cec0679033e033f81a1e06940354819e00d720d1a227d01fc00fe40fa72285450b837701c100e349462892c1dea1ffc85892280a150446da86d4058d016301b4eac0a1ffc9b0c537d22c68489a06d411828fb682e9313b10bbd13da2cc6b1da89e844961ddf0ffe42c482c680b1807d843ef2b825439ad7ea0ba4c4d845df81de50a28244c439121c910da206d6036801c14892c8ffe458d016300fb48fbf460788531694d12808966c4b52263913244df486d40382010050ba485142044aad0a1a7423dc0918f7d60b120b1e6889040142e9229fc0a82107546e3a1b441c0e44b842a4015240f8ca2b448f681625614510d90b124497688911f902d62391a252a2b18895a17fe2044a5a292bb43ff914fe054103b902c682d14444c1f00876e828a112850a82448d20eb448a81130ffe462784e4624e42c7a21b414508914408961503125a246d0a7ce26c100108f4ad4d08f68116908b2b18a42460415d0fbc3b990ee4410f389b09df15eb83cba21b410050ba48fff0256025681ccc075103c081e241e2c8f1b03c81118d88dc0792428a111d2232413415ecb0a820b5205b105ad81e111db4c2a11e1f052e4286014d40f24c46442d881e111db4c34542c4c003a002c449a22f01e490ce805142002c447829723ff90b52445303c9216c40f088eda4253010e81634f64a0a5c8535029b01e490b6207845b2b8eda8b368265d4a32fa66888e86740f250792429723ff913b6443e03c22303c4a3e2f7880c30ffe458d04ea01df489de2030a1288868a3b6a080288f64324b0e1910f6087f0220011040884072e039901ce81cf40e8f040b0206c0904048421da229dc14f60541072fb0fbc0fecc406073f30c9527503e05039b21d01881e087a0d57a1b500e14070c072744078324a1b650db486d106d3038580e4a07090bef43de856310b79858a2237436a01bd00e14070c071f0393887e842df42e9219251ffc8622033002f5830b4192587ba424d11e83088c32d419251ffc8b1a02c6039f90e808c0f21eb088dd0da8070a03860393887ba23d04647b088c849a196a0e448724436881b580e300dde0382b646829721749853e850e0737a8af90da80dee038501c301c9c0e56128f0d76c6bb2388421dba1c891c8c86d106d301b840df8071806df8d8bc5d2008cf050ba4c281334c97247a08c8f611c9b3ba1d2039f92c9e052e617ca397d8750c29f4287039bd18dc2111457d06494db221b50533c447e0ba48ffe456302c6827503e0503fb21cd90e80c33144ef08b384618c1f04bef01b500e4c871a03908391c1b4c1050037b01bf8191c9cba128f0321983a885fa35b9434d2044b0e083db90dd20800847a44078102010fc074612a50397986f033860e7d0ffe458d0d3556986b3ae869e4368074d90db853223b9a29c2447e1ffc8b1a077701dc4275009de0edd0400423d214b91ffc84a621a722b181634043a21ada1024116e045c85512b64020021745868a854502a302a38151e040602ea82ebc436e873a5322f85a532250ee20eaa36d46e721b501b5e071a072381ca21a043ff9158c0b1a1f02810e9cd250ccc8394fac03b7411e90a5cbfed61770975d65c817e3452f024d85a642c0a57ad10501f790c8ea19285ff81ddc0e9b1f0284ea020e426f7436a0397c5bca2b488541052e421d012980a28430a42a090c3086388e8f86170401447b219257c0a13a81948211080e808736537ba1b500e14070c072705f78848a196a0e5c107285410400423d30c01116e045c039701d9079f0a6f75e6e3e92a17ea3a3c56c8fbb67c0a329043a028c3537bc100511ecc2e8445f83aed0a280c0f0647a39191b4c0df685d30400423d24168089889be83a011e234d23a9a85ca872e215a8eba8200a23d985728441074790b7873f426d839a41450181e29df4647a1b500e448724437a038f80da206d6038c037780e0a0e5f42e930b090a8242c50573a2b99134c89a742fe017b82f0c14b9853e850e706d111f615f88c303a04192515dc2067433201cd113be6a4a856a05140839050ee15050ac914fe29e046db2ca9428a410c84ef0277da5b4100108f488b6045b811700e5c07646b530e9b077733ec87478f8140b1c1d025269035e79e44e4620eb022610bc0401447b23ffc8314887f022001104088404880399039e80e8a88160242019d0163c0e5f460781925839a41e66137b09d90e30871a436881b500e040e07038401c540e440e4e0647218f80cb48661031a909347ff4d7a26bb2855e05c38385d825c8da603931cae829721d09094c413003a03098d0a8209de116708c3184724244441d05d24324b087909b84239212510910347e86d40385039381cb4230c453b909340cb485c608f9016150bc28ad705eb057e8324a19840cc02bfa1c2e870c46d301b500e4d037e48a61cd20ba4864961109088c0bc28635055382f580cb4857e5aee07258324a3ff90c440718438ca1c690da20da6036a01c200e440e17071f83938191cc2212111818840cb48586433082b5c57dc192519af06f60ba48abe02fd0586839b308390e308719438d21b441b4c06d4039101bd81c2e072011862323949440a7783a941fc4392a1c991c9c86d106d301b500e4406f6037f0385c0e401a3f525105f7883a88c86461f9adc82e92192583e08a771f79068fd0da80dee0386027392fbc04c5366f0649516705ce92fbc0716432d236980cc2066003848afe94efa323d0da80722437a01c280e180e4e036881c606bb207424297212988260074051862150522e417492fbc09ce45fb8c8687ff22c587e3303720c92c1bc438c21c650e3486d106d301b500e440e17072703239191ea227031b0196919ac2c3a831e35db03a0217490c928ffe606c816307fd4073644ef01cd1834686360637906600bc29a3f426281b501bdc0e4e02742273919b4196a53be8c8f436a01c891c8c8dee03688369849440def06fb230982e9272a918de072642f0a3698098a05fa037b04e8838421c290da206d40392c1298324a3ffc830286740673019c41ef4065a50e68e4e847b219258216c1116093104410a300519028d028d80f6a0485032a02c780a5c85d25b040853108780877036821b491b5c9a47425301b441b4c0daf031d037981c0e0715039101b880dec0dfa0390038d8191ec155463f8178517b4055e45690f76423882d58473036a04687a19d80d3806a006a7835681acc41301682904f90a8209de04cd82e7d1e7e850805bf0492db1041749827690cf6c1905d242f0a279870fa05fa05fb813c00f5489cf046d043d079fc3ff90b18fea6191c87224368838681c3e4c56347e9caa53bf33908219040042972174509540957077f81298181e214c59c001b411b4e8dae478721b440da80daf05ab01c881c9c0e36739307702086a41d5439a1b96163c14f042990fff07bd0303c429886d046d3a36b9348e86d1036a036bc0e440e4e071b3ef386d3a4bf6064411a8d71410051076041e13ef08f64324a2a1d147e0a3e02900245909ac065a445317f186e7271351b5e072844230fff1b2b0fae836a03939108c17490c9287180392a217914188a01fd3c289c53bebef2347f0d0f433b3f03853fb3819ffd8ffe833b069c82e8a19217c70c08945db02edc18b40c5b031703178193c07490767817508176f8960ba486494368236b9348e86d106d78190018fc0722071b017853530196a1ffc8ac6058d01de10a5c84a6021d102350a5c84ca1f58016b01e9eac745f8fa2fec1a0e86844342a19d819de0679033a834580d400d66034901a241aac3b9e204b83f1d7d9a07b14287093a087a41001811e8ac7055b810290962044402329aec82003022c5a3c3ef90b1ce69208d812e4159f04004297217451ffcc0692032a15100a8a0546054702a3c1cee075a078303d9c1f34040602ea82ebc13b6406d5f12014b90f8a9c7203b8a1298087486ea0a5c8ffe47c7216310b5412a41dfc078210a9be16829723ff913b701861e34fa62080285d247ff2fa20801c854802a4815280e780eb603e7101410b12297b436a01c101634ad0280922c7443b9216b00f8c8b1e115b297b85fd9004452f686d403820391c15be0c8e4647a1f190c64139146b7a1ae51aec8676033c819f01a0e0d0f035481ac40d180cf7201203e3d11ec90c3095f0116508b4889611bb88b38110c0585489a907d82a61006c0f92864107aba1dc90b5811f908ff3cdf8200216a80ee491f90567a2adc0814846509a4216d859b416381f1ebe052647040142e92ffd50958095a039883a7c1e34400242c48a8757c0a4c4a1db4bffc03c22948d17f605ac58e90c0f4a47058c7c4305a605578adf852b981382910185426ccfbb47fdc858907ff2163131fcd7b0a3cc45f823c4854dfc3445e163bc14b90a1cfde20a5c85d1432423ff9094c2d4d16b08d92d7f983f1f48f6a19d519dc8678433b033bc0cf206a4035701b040d980d37034601a641ab606ca1f9681350215e3f2e6a7505d147ff2341d0d0886864687219d819de0cf6033e034580d300d5a0364035781b3406a60362013507e5a10af1a9d218a90be406112ef5040146ed01c081c0e09a744d3212d0096a04144557a23c85ab3ef885ab338f823d2f88408722283022d21165451e12e31fc9a51e51ade86b9433b019e419fc0d0f03460c62920ae048c44030400423d28c8059942c76434a21a551a5c86760677833d819fe068a6cd9052e439f03ae81f5e0ee64253013280a5cbf75429b014380f58bf781d0887a2826e0e07910bce4ba7e401aaf4e2686ab00da80e2e07270a5ed7de0344443eaaa8b15ac22d4d16e7218e80b003f4703d12fd6c7eb88676033a834584bbafbd2440c97a60a5c91ed421a0217c0cea8cee433c258800cec0cef033c8341c0d0406a103460b4e91e5e97e603d621494bf1c17450c908ffe5f938fc7d23da86754677219e10cec0cef033c81a900d5c06c10366034dc0d18069906ad81b2809a83f2d02ee242bc0be4fa6a0a5c85d145e302f1c2bf82c850a730d074342a19d80cf20675034488819b5042179f82c116908b2905a0222011140898431a0ba28ffe52d2230e8113c04594683a34390cec067c034c034d80d9006c4026a0af5125c605f2031522f19a9d4fbf115dcfbf60d128679034281165089c089a581d2a2c4c7f07d45f7b01f55440c239812eeb6a09ada8d6951c9488191b94323d0ba4a5ba0c9335b54707052e429b23918200211e91ffc8ac60dbd0fabc7db8887e1675a18042722beb006b7a1cd50cec0d071a6a96888200211e979f83eca5f6a0b1d167f884dc7c4d0ffe430084e451aec867c067b847e5f4b4d6d40c82220752f704ca1f580fb1867ecb1d2272286b946bb219e40cf8068c0365033dc25c63e9648ff0fad57c0a13a816860b4555b7ac346355e86d414bdaf8142750b6f609b8f7d20e8c07641f4d83bb9690a3e9842972cd247ade146b5ea8214d84730338f52f4a1a250cec0679068b01a14855c10e877745c4ce4fcfa242664f8983d348e011db43bb81d3613a71e6d876e829722d5c1f8c0ebf02530f8141f6e858e19b587f6965fb464823d21921145c0a2f039c03ab80f0007b407bd811f00c983e5107b723ff91634348a0200214b91ffc8edf4253016b058e8be5a45ff84e450a1c0a1f06b7a35d90f528676033e0341c0d6206b40362833dc69aa845a431a050540814844c1d088f3e9ada87ba963a24e451ade8d76433b019f01a0e0d0f067ba9ee9654a21787c9a33800f75052e50a6293d8348e8edf43d4a18e8094c08da028702d592734174939648c7f0392a17850da20bda038a82b7d0b4c2e7e0f240f87029723ff91f4c079103a603b581f4e0fdf03f88276c1ffca15307db22c68275007a842653e0290a987d9858fa97e825a02239224cd93528f28d6f435ca35d90cec0679033e0341c0d180cf758f13b991e0f063e0f24a3239381a387e0800847a59eba11e108d408d73c89052e47ff2276c59dc93915a598d76829723ff913b6b3f6144c0fff1efa03b580e9807f107ef8f7e47edc4b7c4d3c14b91ffc89db058d39ad9cd90450829723ff91ffe3d8d425102a1814ee0a7b1ee783f580fd8074407630276c16342cfd07dd21dd9087405ac07ff8ee89774c0bfb09c8a3d7977668d6f44c381b500cec06f406f7039381a0e079a44b3b174883aa253c25040dc74372a37393e3006d1036a036bc1b7c0722037c01c685a4a87280828021785f8639bc02790f6d1edc42d6d9bf414b91ffc89db058d3dae8200211e9116e045c03b203b3de7d4f6510b520b5b02e601fd97b4e1a5f1db7052e5ec78cdad7b382cfd47afa3f1911b4050e023c253212eec14b90ba28648462d0316c0c5c07b1428724e488392b4bc6474a9304bd2941b51eb07490d7294018200211e91ffcbbe2433a0f60910fc074603a482c6869b4b3ae0a5c85d1432423ff97a9a85d9060b0305c0ec80ba702eb0325c193609db058d0d21456c48bfb1eb58eee8297214e0257c932228d7052e421d012987abe25e9433b019d47ac28b5b1eac0fc69ea822cedeadc14b90a1c0f5f50348f3692f4a19d80cea3d5519c7a977599cc27f811b41b3152ee8d3e07ddc3f196b4a359e4725052e42e8a19211ffcbcff462d0316c0c5c0c5e076782eb813b60b1a19e5814b90ef0843a02530f44c49c825e9563a219d817f60d16069301a801acc3d2103d8acaa10a4a105c448b8f4941f8eb5a519bf0d67867888e0e11b40b474cfda2adc260c261c0a523b675e8e21905271432390e448724436881b580df80dde1203a27bc268414b90a1c3a110f633b675cde228fc0a4006d4037281bc41bdc0e4e048b213580cb4a4a244e7a31f808a2093f64ad0400423d2f3d5116e045c1e7b03a6d327e941c736305ac1d37052e47ff2276de6dccf5d118e72565a4a9dc8036a01ba81bdc0700072d05e410c40f27a11dc85394e3801921140c9bee463b0d728328c14b90a1c39ba476d06d459cf0ffe458d0b3f478143cd142d483b9d67d823ad5ad2accb847b217450c928ffe47ff8f26910bc10c35692a19d50cf08cf7436a019d80cf2067c037281ba00dd40dee0380039381cac0e5a035881ad01af406c10365035d825c61391163a2315d18ac8c1e030c03b9d1db6bc9e42960295c0cb48916465b05f71122e2b3f4309216e00c64d9c2150eb6834bc821910b90414b979228538095f21a310cf20678035c84e45b36c3b9d78dc2c7445fd84e451ade867606838116508b4889604430783c1db6a4fc14bda6d88475aa296036a01c591c5e8e060723836981b5e33bd46472323d1bce0701029082a1d25aa84e652b90ffe45ad81dd1785e8bfb05ff84e451ade86b8435ca19d819de0679067f0341c1a7c06a4035881ad01af406c5069381a840d1806ca022ca116925c632e4044303b6d78768a47029d014a41dbcbc4304b38c0750da20dda06f30601c268414b914341013029caac140c24226d427a05029e1c8c78876f427f8147c0a8746ff21b440de00def038c01c9409e4c0361ffcabca0f0ca75682d8e0c57444b011691db68c1e04430f058784286d4784107002e210da71692a28f8150e8dfe46ffa1b441b4c06f506f3b6688324a14e80a52052c04b3826dd1bcc86f4436881b500e4a1af838c9052e421d012980b583c0415e528f5829722fec27228d6f46bb219d80cf80d0712f4a33dc69aa853602870b430112c2feb5df9081a47ad416385e90b17b0fed0d6f435ca35d90cec0679033e033f81a0e0d0f0346033dc69aabbbb08b5052e47ff23ffc1fac07ec03a203b1813b60b1a168f0eee919bc053c1108ad9591c9c8bfb09c8a1b501ade86b946bb2b4950cec0679033e0217819fc0d07068781a3019ee07765a6aa4af808b4b9bc07af214382c3ac62a1ffe3baf436a01c6820a0077642d603ffc774c0f5e4294b9bc8380093281ffe0a87429483d796ca40fff03bb214b9087404a602873ba195e536569526097a52836d95a0a5c8a1f3caf05d1479b01e702ee410010ba28fff0254812a812ac0957039801cc81d3c0750077f81e080f10078a478b81e300f1c0f1e0403010140bb00791433a0e96517f6051408d605161dbd431b80c7419160a5c8ffe458d0edd5094c1db27606077c5d8a0edc07490edaa0a5c96e703b6214381df6852976cf3b64429485b9c150e8700436a39bc877da1db11decbb2d051f023d90c92bb45436a01b940dd00700072702a1d0a580a57032d27199122c8b7a048b85e510cec0d07068781169110c0496423082e1c440811e608f488f6438d0391c191c863a02d60e7250e4a87284368836bc1bfc0dce0543a291c14ae24e642812245908d406a1448b833bcf01416a416be0b5b07872236808f08d0f433b01a802f288501448b8291c304a8a3e0543a4a081bfc8dff4368836981bde0dbf02790bf0cd2fc29dc14f6107544a784a081b8e86e54f8c01b440da80dbe037c0b4955f8639bc02790697c77b414b909b83acf451b8299814bc3af4483aae9200ed886e55d6f81b501df6b0b91ded3a4803b62eb7c1df68ef64324a259c6172bab2436a029580de206f40727026b809b0865a4443032d808b493212ef5047a4324259150cec0d07022d24168091c0480468ba5c6d19de064a03508363c29d214061decba480200aea1475728a7b083aa253c1b8e86e5437321b440da806d606f301bc8135c0967185c85de509b0883a38df052e5d4e01db175608a47029203bed147c113c6173047a56960116508b4905a044f01201091805ac023ca343d0d128676033c81a041a6c06c803528138525c686fe0a5c8ffe468b25c6d0cec0670068381a900d820539422ca1169148e052404df822181df6862a430881e150b1c0a3e17500a879d3c0e9c51a2c8676068381169110c076c4297214381df68a3e04b3a07c8297241d50ed886e5428701b5061723bee0c92ba604329032d82ef48676068387f600f0a861503b6214b90a1c0efb585ca31b80da8d6fa0a5c864943b6214381df68a3e0d3230b98297246b0747e85320533814d80a7012e3569601b211b2e8676033e0343c1a341b7a1d23a10e83b6411650ed8847a42d6011e108f28499234105ac475f39f3028a06de8741485a905ad81db11e1c94580297210e8094c05801d1281df1745c850e745b3a29077da3bd9147c09673ed9052e4292059150cece7f209b83a141d0883bed11b404784687a1a250cec0679034081a800d0a163c0228045990348e8358f1414b90a1c0efb58f12261c0a522069082824c658ecc143877dc1db10a5c84a6021d016b0475e39ff43c2a14381df6858e51c523af03c2a1639cfcc3ff90d82182018af2de54db101b5020a00e47123b39c987ff2128814ee0a7b053f8150420ea894f094101db11b8e86e54373237391634043a036881b500dac0daf06df037681bcc072206d381be00e3406f20394016b00a5c85d24ef0841407396850e077dab1f563b6afc364bd1e6e57e1b9c386472323d3b52063a0d9d87c747874e6f40ef889ae0f93230782e703bda5f8e3bda130ec76e08f28478423294d6832421929ae54b3f40b1c3efe59fab6fe59fa4cba084811d60800847a445b811714c84b3f40ef4852e425339a682510b3f80ef4843a15e58ca403fb4d7110da806e5037881bd00e00107503c88e619cc4423d90c928a3e04b382a1d6ba485290295026b8122c84d9426c2249872928660027f2941933ce1bea0fe20fdf72cf052e432423ff919be067002990299c0a6c0538076b03e980e9807f107ef8b4b00ca286ca433c819e072da07a8429482a1d147c04d672d704dc04d701de923da0f3b5903845a9384823d9150eb5d24294814a8135c0916448b81ea1080085d15ca522fec59d639534255025581d3c08062e69047a43bd23b581f4c10d708c904370090091ed20b50f3b447b2192512ce04d8426ca24980cc004fe437d237d90da20da603680376c42985f1a12ce044809b111ed421a0217c0cea90c6433b0226c19fc0d0702231d8d8324a3ffc724286740673019c41d8e0f1607bd01f981ebc8fae5aea065a87ff8e3b01d8e0f1607bd01f981ebc8fae5ae228531181e043c036a01b411b5c8dbb037281bc40de807000368836bc135c0dda037d038d834ca0fff1c7a2e3e43cd417490c92b5d2432d229dc6c5e0c7e0322a285d0c708ff20ba48967026ca185047f8134211ec8fff03cd2259c09b0b7d74249044a927b214c8324ae3300efc075603d701ea80f5885b110a62303c10ee06d043692369d1b5c9a474368836980da80daf06ed037f80e4406ec0372839381c6c0c8f483a8931818dc1aef150f08f64324ae2a80fac0ebb03c203dbc1e5e8a3e185ca259c0da806e5037881bd00e000e4e083a826b809b08a874443014a814ac045a448b219691a0e8917065b019d81a2c069810441b358200a17490c9285b11c4c212b012b4078103c48303c09a08dda46ef21b440dac072503920d8dc64748af90da80dbb037881bd01c5c0c0f021e021ddc354e210492809f744fd28fec13340c6e028424c800df89c0d47a106fa46fb21b441b4c071807230ba406474100511ec85d24324a14600a34075903dca10516bc28dae4d23a1b441b5e0640037d038d849ac149809f90401447b217490c92b856428c028d80eb2090603caa105112ce0dae4d23a136509b08daf0320011291c6c5fd211ec864944d70e1290b640b66048381e6517348a3e04b382c7d61b4100511eca4f6020a21178117e04810753228f812ce1a5f426ca13611bec844a46d3018540c280e4609900c8e8200a23d91ffe0411043f811040e8a8e7e474d239bd0ce805b1115f21b500de832060e6905d2439121c910da206d6038c037786734269e1ffe37d207eb83b1c1e2c0f7a03e601f981fb68f5e47d72929d181e06d406dd81b941bac06f1037a01c001c9c0e5a04d7088446fe61e6a134c92df485d05d244d3a37691bb686d106d301c600e3805e145538bde839121c910da206d6038c03778f37423d90ba48649451f0259c09b084d944d3a37691bb68dde4368836980dac071806fb01c906fae8a770249012a1127c37da032d231f9257c10050c2a1806485508f65ae922a1d4854852a59b908f64324adeb40fac07d8075d81e100f8c0f6f07db21eb1494e8674036a01b940de206f403800393820ea09ae0797a28f812ce04d84543a14a814ac0916432d21120124c07d452152d92d1bec8bfb2d133769433aa19e121b88676033c82fec0d8206ca1b748dd686ee8377e03f501e480f880f6659ba21b500dca06f1037a0393820ea09ae08038de1c79dc11e911ec86484543ad7490a540cb6048b21945122e1c380901064847ff228f812ce04d95ae923078196c11f60c55067402d88ddd50f021333437721b501c5c2a1d5bd737076e51040142e9215200a9207b607d3a19d00b620572438221b51b92410050ba491ed1b748dd686e9e854802a483e9d1e5c85b106078259c134ea37d0ae505d24324a30680c1c07f0479ba303c12ce0a3e04d3a5a1826cc100511ec85d25b9a212b012b60781020601e491dee9333433a016c4147c0ddb4377236980da80dba06f3837d81c5c2deb426c24ba5163e0926089506495b838dca90ce80672067381fa80f880f665b59865a9b91216c4355e9aac036a079701c5c0b1e5bd708f64324a1fa80f880f66479dacdd1147c09670bbc81b506ba486f1037a01c00135c0a8759cf213650a5406150330024594e72892605fd8928427f42a1814f6094f04a70dbfc0fd407c41b758f3b847b219250b6236f0457706abd0da806f4071f0dbc50a340a360653879b43cac2c791b6cdae86dd48b1f16dc21f702ef241d6181edb82080288f6422f022fc1dae8ea646078259c4942697e0ba4b6dc42ef02ef9b5ec10056d7436d41b66a1e240818081e0b1c07928200a17490a90054907cb015c529b041d66d8e107543f521f710b622cdb6c2f0dc74372a1b440da80e07039101c686d7c35c41ecd05b1369d07de5afd216c43f841d640f0207b603dca1f11163e05b16c5b33751c9d08f659d42261c127e09a6450ba4ae86ed41a910d4a8676033c819d40d12da824730b698421a0217c118e431a23dace3e11ec864944c38cea14a5608a60bed865a8324219d50cf0a398433b019e40868085f022b0346c0d9410c655a38651835228d09268c14b911b4052408fa88ee87ff81e6911ec85210bc82d944122c862002e4822980cdc8c7e0274a13a9094289af02620269d11cc8dda436886e185e72431830921798a0acae78f0ccc62911ee048c18c5ac0e87ff231590c3004015b30a13a9111e798e08028ffe462ba3159183c061804dba13a9083ccf3a6ca614ba0874a3d60a5c8fff03bb21299b27c3ffdb284d938bc8416b03bb410e96fc418f9b1fcd91c7ff489150a5c8ffe42c6012996b1c1631654417494a0c0ae7457322699154e941e1ffeb4aa0b90ba866c6c2211028a0b36c1ffe0c0f169536178a4b0c8f8392a39390da206d407038369c0e348ef211ec893b08e308f64324ad8290a3005191b13219d03e241f11181e0514166d8d85d0a82d8360a5c87aa46432149011b4050445ef8169112fe2aea6c068e074382a1c190da206d606d781c600e480ddf353d228147770bdb026c87959b03a15051a04303c3e24d81445d28cc60a848d024326323a0802b5e14573a2b990da2055406ed0105110b6269a0c928fff0657819601faeb5f04543029fc0a82235746db35ed03f82303daf5c19d03f842d58da0c91345a52ae1f0e090b9b45430b9a9af1871599c90d775198c1b440da085320da0071843c50ffe458b2c8982a0a3348368870882dc82a9857dc2e1d1df43ff90b12058c672d1007472721b51ae24192534c8d712200e8e4e4727a1b500dac071a6b8505d147ff22e98aa941130bebc11e911ee521a1b4e214c58f9174852831b29820025fcc2e8c23d90c9286e50727039580cb497dc0290069dc48b4100108f4b59e4204822d8116e045c023f03abc0ec80ecf075d23a6d0b582c744a0e193f838aa38b90da206d4038c01c941c8e76a60a5c8ffe59eb21b501b7606f1037a01c001c4c0e2e071f039381cb434574391239190e4886d106d301b580da00dd7070f81c600e380dde1a5822fec6adc8e5b03ac03adc0ecc0769075da4e451ade86b946bb219d80cf2067c068381a3019ee058e075f2276d6794d5ad0a2a0739695b354f439c03d9c1ef607c007b723b7d27228d6f46bb219d80cf80d070354833dc23f2052e47ff2276c094c045959e3810010f70950c42d601530084c2b3e69a634e11a9b019256a76348305c3817396a7c09ae0797ad5000b7c9b0606631b058b9386a20543c19255992acc2257f0aee545905d142ee2180941fa35be0a5c85d1432423ff917fe05fe1a8ba2ed818b4062e03bc2276c0b1c348307df22e1c0a9805ac02e7216d0165c86b1435921e710cec0cef0f27819d41a2c068408558f4f8297217450c908ffe44ed8d3dd0bb4060a060b0305c0c180eee421d012980b1c348307ddad214170e054c02e7216d01e6c9ca34981a793c0d5c844503d3219d82762711e690acc1a69ea077167d90400429721745087404a61a74a15140a8c0a8e054781018436286ca272293a816b08b6f50b1c07985a4182e1cf27c100108f48408043f01d180e92073e472f24e451ade86760683814b9683a3ffa0800847a47ff2275c13bc09df0a1da2ffc0bfc34c14204021f80e8c0749072f245f52722918b1a0f079c0200214b90ba2b4b642a281518151c0a8f07cd010199e4c3cd859fa13a75b7b067c067b8430d6864b3ac6954851503da81f0867d63dbe0a5c8ffe59f10276c0ba2b4a345db33cd8200214b90ba2b49042a281518151c0a8f07b383e68080c05d505d781f1520a00771421d012984362873a58e8b48855710d228680234441dcd0f6e421d0edf9a428d21120f83dba67943ebe6802b3a6080285d24324a3ff90c441c1945c38cdb40ca4063e02e72b40516ec0a5a033722c1c160c061e096522d3d0bc288df046f01670166e04144264825bc09a08bde44ef8c2f836421b250d9486760677819e40d280d27035c81331132e948419b989868324acf8c687c0f6f039f01f140fb20faf07b703b996886065a4297219251ffc89db1a2222fec67b0323e55aacf160c7c0c8e45fd8a8b12358b23e080085d15a15a15140a8c0a8e0547839dc1ece07b507cd03e7c080c05d505d781dc50a5c8ffe44edb3c88200211e90a5c8ffe5a0e221f80e8c07491675a4e451cbc8d6f433b0341c13b645f60a5cb406428a83dec0f800edf42d60b1d117f613914647235bd1aec8641033b019f00f528d070687833dc0a1c11f9671533f345fd8cfd067d62c74429723ff9679409db02d633ec82e8a1921235833f6430503058d78416b0232a1dba0f84cf320c928c8e4647a18f867da87c235f133eb67c92cfd3c1f052e47ff23df83cb889db04ef04ea079fccf64324c396c0eb00eb703b301da41d76852e47ff2276c59fa786a0cb48661262933d01aed071a07238174920a00c8e50c88c8f833e072491db4215820a41f6558e885ac0ef105ac1ddd077142532d2485772bcc82c707b9875d2ce9847b21c950e5086d106d781c541b9c4a6e11eca3ad51bb88b380e2a87164717a24590da20da606d782e3814ae06e9037801c941cae0709039501c0423ac128613bc0987125121bd50dec86d106d3037680e322506134d09df04b3828f846fe5d2212dc23fc134d0da606fb245d91860ebe836a08db537d44b516f2c87d9150c21cd46db040042972129836629ca408f3052e47ff2276c094ca7ba4298b2a60cec0cef0687833b8d98ccdf883ac303c543285321b8e86e546e721b440da80daf039101c680e5072ca0da80da758f9040042e8a10a012fc056842f405dc872d0b3090b3c17450c90b29042ec818201e340f7e03e703f38174e05d6064d83eed09940fdf4297219d00a2805ac15b122fec668407a659a4851ad0a64053612f4a19d80cea0d160a5c242ad08ca46060d8286c4433b019f00cea0d16068710ab826e02778660c852904c38c76d1e6c86d4093320698200214b94bd2aafd11e208e600cec146b468b01a701abe06b006b301ad81b1c06c8053385fc12f840c7a034421a2519de0679067f81a481a7e06b2035a81b180d0a0459422d2cc2d661a330f0c5822c98246a0ac70205268c8c33418d10b2c13d608008418096524274a11218d1118e105721bf052e47afa14384bd28676033a834581a4c069c035003638540a146b42990299c656684f042330795d230a86884344a1a29112c0cef033c833d80d0a0d57079b2cb8865c8050442352cc0820021094af8c18f1167632db459f82b3d0b28123557ad08f64324aca956522872247232391d0e4886320368836980da806d6036801b841b8e06e9037a81c600e4a072a0380037785b7c9075195e2295c0a580916432d21854bee4100511ec8a874290892ac122c84d045c702159201c10016550863c51b8223680d12993c4e00a19e4084a068522fb24e642812235caf8c100108cc1e5748c2a1a210d128cef033c81a14652286320647a191516b6063a07e3250892fc690570212958d920f2bd682e8a192163548c5a062d818b818bc0f1f03e101f440fd00fde02ea02eb8192c0c9a07df21fc50ce8052e45130c8fc0b58327503d8ac9c10a82c96a0a5c850e1274093990a64c8e60ba4b25b453b829ec129e107549410371d0dca86d1036a036f81b4e071a1253abf0c20a031d24d9702638293013fa0a5cb25207e3a909d0a6cc8e6187c0a17526b0c40c37e42d6c447686410db101b5020a0b3060a5c8a1f0233097a5483c047948c2a19d80d10965f4677814701a7e13da16be1f1816f2a41d40da81b624761052e58e3a16a416b624e447e3a297c0a1c07b1549a0c8b517f6acee0ba4b1e2190da29dc14f6107546e3a1b951b9c86d1036a036bc0e44071a18eda1ca048de098e29333211436a0c2e43ce417490c92853a0290052918edc17850c70a6820dca06f1037a01c001c5c0e4e04d70c81408b4879c4443028f896ac11e911ec86494683a1a110cec0cef068b034780d6431ee0543a29580a54065a448b22ddc122e0b9e42402508816fc08d6127508f64324a1480147e065a448b21718125c0b9e482e216d0118e16620a52098718eda1b500dca10751034b1d9838d0c749253c19250de20dee03800393809ac2cc3150f040142e9236d80ddc0dfb02682107812dc087a42f0a1901233c14b95bca86d4038d0391c20a005ac0647a32396366107511d6a73000e2a8fc743688909d0e4a050e0d9d87b18297237391b5e07280e5706cec1f8e87b1428724278200211e90a5c93a818c4214c814ce05360971a78395a5806c84364a1b291b2e845a433b033bc0cf2067c067f0343c0d0406b9068d04e4459d8318a447b8123008a0842458ef0400571a847a96de0bd9162f68542053f0c60513bc3d3a13bc07a1077d03d190f50b0b75bc92f9158aa81ea10fd407c403f8016b18b64192508b2845a444b0221809d489b74310174782972a3d517f6139146b7a19d84bd2850c028703d991e7689870294828f812ce04d046ed21bb90da206d406e381c940e0049ee0802852e433a0c4c10f6c0f9607cf02068103e07a1443d21b650db48db64368836980da80dc703928373c0e54070007170b82520ea239202d481f2551ea93915200235bd0d72850c0287019d80cf2bba20a5c85d24324ac485183605ac147aa4e451ade86760683897a508b4850e04431116847b2192561a28519028d028d81e7e852e426501450620285a905ad8a3d51eec8bfb09c8a90011ade850e033b01ea91a0e0987022ca2258139c8795437aa259c0da20dda09a105ac03caa14b91ffca8f547f724e4517fe05fe03ff035bd0d7086b9435d235d91ff606760677819e419ec067c07fd0343c0d2225e9469381a640d3c0cf703fe0a9b80a1c04c0026a85f081fee04b103d521fd10fea8ff604b383f99130e07fa07f7a3f9d0ff21fe20a5cb0a5184501e90616e2de5436a014500b5828f549c8a35bd0d728d76433b019e40cf80d0712f4a1a3019ee050e168121e79147c09673ec5047a47ff216a416b628f547a3a4e4517fe05fe06b7a4e150cec08f704638341c1a1e2277423604768200a17490958095a03c481030103c087a436ca36d91b6e86d1036a036bc1b8e0e2e1704a377c20ea239202d483c3d51ea8bfb09c8a90010a18134211ec852e4324ac1210b640b6605b38145060b685a905ad8a3d50fc28bfb09c8a90011ade86b94287019d80cf207ae46838343c0d52068c04c38116508b48896044301e6512ce04d046ed2376d0ddc86d106d301b501b8e0e1603928373c0e12072a0380302b82e922e690e2a8716471721b441b4c06d4070b01c600e120e4708280323d191c917302f0a433c17b42bea0a5c8ffe57e1216a416be28f545fd84e4517fe0d6f46bb219d80cf80cfe06838343c0d6206b4036081b144bd28cf7022ca116954dc050c028702258110cc0aa1c5cb9825fba2feb58028259c147c301d4368837681bcc0dfe02682136109c82a1e11ec864946e381bc01bde07180392813c8601a852c052b81969122c8cb6048b818d0c56c4a08150e9a6946ffa321c18dc0da606f397fd8324a3ff90a52098717fba1b440dea07250275218600c40062a432d232d910cc10050db20dda06ff01341150e841e025a814840a44087a499024758793a14a4130e24024368837681bfc0722026822a1d12dc0520027d04c80322c29dc14f6094f083aa4a081b8e86e44372a1b990da20da6036a01b581b7c0dda037b01be00de42fc317e38135849443c9e5f88898704b384d082791a5f90f704018200a14b95bca86d4037001be01bee071a0723841400a280c8f4647216b051ea939146b7a19d81a0e25e9422ca11690a1c089604430be6514f6094f083aa371d1b9c9f180368836bc0e10072903940ba4009e40f2750f71a5f8324a8a58475a8715436881c9418dc174352b9078607c781ee40fb807de07a321f810ce82f76028a016b051ea879845fd84e451ade86761109014b94bd2850e07ad2259c130e20694268243fd1b6c14b90b520b5b147aa3edd17f613915200214300a1c0f5a44c381e6112ce20694268241d52036376a5e90078607c781ee40fb807de07a3227780fc0852e433a0bd310b520b5b147aa3edd2722a4004286014385a4a86d40372841d4c18c1450355e9c4d036a2dc28200a17495e202ec34256025680f020789078d83be90f24867404ef0bcd45c1286d403770b7e117f613460a5c85a905ad8a3d51e1e8bfb09c8a90011ade86b94286014380cec067904d3a341c1a1e06a90346037691bb686ee422ca11690da20da6036a02258110c0dc7070b01c941b9e0709039501c001c5cb986080285d242a481528152c07b607cb03e78103e07a152bb83e9d0ce8052e5770a16a416b628f5576a21f2527228dda46eda1bb948008d6f435ca1b441b4c06d40286014380cec067906e381c941b9e072a0380038b81a0e0d0f03460116508b4889604432e569704a1b501b8c06ee03888bb5116ae07c952202797d5d9286410453047082972a3d517f6139146b7a19d80a2825e944d321438130e3d5e11eca4404f2fa8f350c82093b08e1052e42e9219251ffcae3642d48a3d517f6139145ff817f81ade86b946bb219d80cf2067c06838343c0d5225e94346033dc08b2845a428601438112c088617512306c1e9c89de222d2e3f5d1506200cdd0dfe46ffa1c010da20da6036a01bc00e30072506f381c240e540e4717480191518dc5ff60ba486494320031f80bc2ab3c0cb52e7203d20b4090f3c87a844ef8259c147c24a7433a02d6c134e9779036a04e151bb49075037401c001c5c0e4e048b81b442ed6b92613bc24c9436a01b940dd00700038501c301c5c0e4e072b0b9840fd40f66483a8401c0a52b9260ce808f64324ab9590b640b6605b38161515f68558054b8acf847b2192520ea2e49429d014b00a520a57032d23c9d122c8b7a06371170823d223d9150ea3e9048b24b29125c0468024021230c9fc23d90c928a36079fa1f110f5489de1692a934925142899718c1201088c84990417ac77970f01ea10f8807ea03f8027785c4a8a86118221b5049928bfb5bf12df845fd81ea10fd409de1264a1b51704c19d00a5c86495703a32bc0cb00f4e44ef0b8250da806ee02d60a3d517f6139144d3235bd130e067603d8214392f4c23d90dcab5aa11ec864956f206abd0da806f406f7038b85bceadeb428c01464146c2df709c8816b147ac3ff91ade8676068381b0408b2845a444b0221809d28795430c2079847b2192546da2dc352f70f3f03d208db5182414b90a8209de079f81e904608a3ad4db101b500e2a9050072381b4439800c8f464721c941e8e85ac0d9d8ac19296e1e7a59fa2d6345fd832390e448724436881b580e300dde5b6d2dbb1e8d05b20ba107b903ee041d502a416383ef441414fec16387a34b4f9644c4ea151641f61163e1f7a0f308b1f1e5f2bd704d3ab6b05b620b1e1e5f2c5f0ba5045a422ca111408888b02163c1f620ba48649462f818c00c62065606570b5005b423cea5ae83efe0a5cad6807dfab6490a6c12e343f921b210d948676033c819e023da25e942d4ad7496b9a16a40fe4867402d882d6c0fb487e4421d0a3d50a5c8bfb09c8a19151ade8d764a58a1c891c8c8676033e014380da20da60687833dc0f6486d0037e037d92424b5c447b423d90fe48674032321c891c8e86d1036a0371c1c5c236d20f32cfd03ed21fc90b6209df5ab11dee08f6aa2b86b7a1ae51aec8676033c819f01a0e068c067bad418200a19d00c8c8c0f039121c910da206d60368037780e0ab38a0a5c85320533814d825c6ad2c03652365d0cf2067c033c0346823da7f7a0b1c2d3b1f7f139146bb2405d6864b3f569bc11e95a5612024486a5fa163c1f6a134c89a74d770131126b417450bca0bc713dd05d24324a8fed2dcc57bc29741114e154277c3cd42c6d1b3414b9569eaa4257a509de4745058e439d0fff07eb01fb01d8c13a80f4b0fff07eb01fb167ec3ffc0fd810dc0f4b0fce03f404e9c3d243d191f7c139146b7a1ae50cec0679068381a30855c35bd0d728676033c8341c0d1812be59e305d143242305c2ba442ac793423d90dca0e2e59d10ed6166724e451ade86b946bb219d80cf2067c068381a3019ee10c34f8304594d7e0226913bcb0ac21862c271ffd074603a49dbd87b72c28895285ce8372838b81c9c8e0e0da206d033ab0ae7457322699134e885b021084148493091682e921b411b5c9a474368836bc1c0e0e360da282b9d15cc8aa705fb05e195f6a77b8861c19d8b0bc16a83ba4b2d82e8c23d90dca07000713038b83614245a4a565c860c4076a21c8e323a11aeb03a080085d142fa02fb812fc18890c1d015a1106e102a0cea98894a8e219d80be852f6158c2cae565507f196562b2a87efcb2851f0e8674058f2ca68ef70598d5f6c9be943ae06d4038201c692824763055f62c8e429723ff913b6058c0ef70b24842a689df03a90afb523da2bd7530105140bff23b596434ab555f6c1f810a28237842a7051402888f6695e10b0ac23dab09223daafb608f4852e432422978149c0a4f024028514328c72584d3c1bb80e34174852831c968b31a7c18e0e852e8d1e2ac5c26643ff9560c8cde02a001508200e867403390339c0e4c8e4e46d301b501c2e0da71630a16241634058c560507f1076b2c5d825a012d4d9343f7c0a5c8ffe44ed83e1c587a2bed1627a3e9c0ef4852e425301e484298b102080285d25622a15200a92054a07c7ab0a40f8c858e586b077a42972129845da2c3f147a8fb685630b0a1121c21781f4e077a48f6a10e855aa22ed4f51044a09b12bca0ead078655484089615cf01619257c06180c1d2b8882e8aa8707ff42c7d17ccafb55164b00857842a170200217451ffca5a4022ca2268089c22771607219d80d820c564c08218680d928d9742ee233bc0cf81e010341034695f7410010cea0681068b2bee8200211e908b49057020c0120113dc971c1a2d0400429723ff90ce005380971a6a984b4806c84364a365d0cec0cef033e0341c0d040d1a022ca2268089c27690815052e4ef70af890a7012e343642365d0cec067c068383468fef419211ffcaa2b495f234591a349c59033b019f00d820d9730010b1e28770692069f96c187ff230e8271414d41436aeee0a5c8536029c0ae195e5416383dc416383f0414b90a7012e3436421b290cec0679033c2bbd8683a34390cec067c036229ff868381aa55c4410010ba28ffe5164078653ab42b884354a1aa91aac86ac4c1d219d819de0679033e034981ade069206c3034bc18aeaba045d302f3c132c8425130d05d14b291a5c8200217451ffc8d16468ba1a311a3486760677819e40cf806a9036081aa00d720d9702b52ab3c28c60c5645f38109855dc2b59566415aa0800847a423e0a7b11edc8aee15b9a19d80cea2b1e55b6a1a591a5e8679033e01a140d58045a420c8ad6867f0341c0d2806a9022d2694c22341001563c840a434b234bd0cf2067c034281ab0b59c277c79b4277c79dc17450c908ffe4305030580ec806294360a36190d8896d9433b019e40cf80436068b035581a1c18e515ad1195043b08c80257c1def514188a3c971c27787a3414b91476468a0a5c852802e0093a82a40152445681f1a089005bc0290849685bba3f7959aa19d80cea2b2f5589a19e4b6dc3ff91af406c156290400422d2a04022cc10011ffc8d06034281a300d7c06c006c30116521561fde0309018a534620c3b420526bf13b4c100109988997558ba1a150cf20d5639850400422d28c8822cc184862bc10011ffc840a4b6c8315918ae861246bd235ed0cec0cef06bf01a10d894289957d4192134760c760ca31b0c47d381e481f6ca14c468106a451a129f7858fa3318200211e953c4858915692217855d288b7022e022e8117608fe074f83ad80ec80ecf02021c0c95710ab951dbe843a254d2ad943bc210e8d69c14b90ba2864847ff21828182c0eee44ed890ac8f6c14b91ffc89db1506a47b508741dee5459052e47ff2276d5674912c2e8c100108f4aac5445b8117011fc0764076786e7cd69414b90ba2864855350a929193e0f1f03e882eb81934077842530aabd0a6c25e9433b019d40b1c0b1e07df21f654bbaa9ee0a5c8ffe554a219d519dc8678433b033bc0cf20d070360897a51afe068c022ca31590a1c07f143d8aaa601876858e0fec0fbe844f03d3d13bc20690f391ad3429723ff90b1c0fbe52ee81e7113be2a7b428701fc50f62a06904b3828f83ec486d4037881bd0135c04d9460f0315d247e8a9b2db3040052f4a11e508f0867614e6a34580d0aa863033c810291aac084f0ad5052e450f8883442bc795e0a5c85d1432423ff90c140c160306019401e3407ce02eb03bb90c5284a60360a1b110cec067c033a834581a4c0d3606870a8153fbc0536028709370547098e5247f12e34905a5e982972a8610a6a05361506aa8e9163c058e53d90ffe433aa33dd0cec067c035481b041aec6a2651ea2a2b54592a31458f81f811eb49c4f07a3281a43cc41eb11f6c87a24797a50ed034c2c789cc419211ffc9dee150fa19d81a0e06c10fef2315d1a349c5903089206868b01b212f7c2c783c2433dd31129e01489f24fd348f2a0a541b12be468b21a311a348676033c819f00d8206b906cb98158f07a2c7848643b9a0a5c84a602c702c7853d8a7aa1b0c86c4433c819f00d120d0e53dd0ffe51920c56839121c910da206d6038c03779254c1a910d4a86a6433b019e419ec0675034481a1808f0a9cd08f30f6e4fe207b892f4a19d80cea0d16036404b8c4bde25fe0fa9254814eea99d836a01c681c8e6dba08f4852e432423ff9145c0a2f075701ed01ef607c0023e023ec1dbe89db02530a7247c3c100108b484594417928d87ff2a6441edc8b1a021d08ebc0f709b62118221b501c8e052e42e924140191e8c8e431d0a6d50a1c21930f5305d254d583cf913bc29a903d4a1900130e05e145eda52394d301ea549cc88da0e5d07ba82e9219040c80140242f0a1788f7d41005107692fa0cc2819e0800847a54c7222dc08b80eb603b203b3c1d368ed654c803ae929e0a3761ffc8b1a3ced052e47ff2a2990a680535029b0a54c0ef00eee03b90a5c853000ee6458d18f694bf2277c76dca5ed0da80da75089070007170447d173e88f64324a7f8522928cdb2e51281907ff23b99163424304b4406d88452c230443b721b501c8e27be48280277810bc0c8f46472780d34e28896030c017490c7005e145fb831ec09d492fc429d016f0bc2414b90ba2864842870a3705266862e03e881fc50f62a54a149a81f65528686d4038d29048372838b81c9c111f518202e7d470605b407df22df81f8ea4ea42a6048c120cc97ad13be1e72080285d25494a15200a9207ce07d3aa3d40f8ca56e456908f6548683f7c1ecca8f507db2a4650da80700088fa8c104e72257603d4245250a525ca21b4e0704038d0853043c4214e539ca576937d26c310da81b6210faa2d687ff2a42150860faf458d1ab2947a8952851fa29030f590e47516f290008280a37d47f41c690da8143b40a9214c12f5a88dd46620c0f04ef81b50507295da0800847a47ff22c683c32968a0ead06e5c27e2845a447b8415c091824480c9fa1090081484504d708cee8db108c1120a006d40723a8b690a628da842f011d1466488dd2c9e0c0f0573a2b990da80e2e07270447d173e92d1439121b440e30943e23da843a033aa33b90cec0cef03608359c255e28b2145f23e9d0f8ca56e4af927a8537d21b504f36071a072381eb120a00c8f4647218e018dc4c820ba28648462d818b80fa207f143eca303c2c9e2236057326c347e3c14b90ba2864847ff2a16918b40c5b031701f440ef089db02530a21910bc11ed421d033b90fb28cef06b381fc5446e8c0f0b27888d80da80ae647e3a38b80ab005a145bf0b9f87ff2a1f54df4858c058d01b501f7c87d946d3a30592f4a19d80cea0d1606b301fc54a94286903eca8530181e164f119882b99446c0fbe42ac03f1d4bba24e7168f28670f2f0fbe8db104140484e1cba1f8f047a491a8468523d48ad6424c8355909008679302d052e42e8a19211ffca82d4305030580f9c0eee44ed812985070284c14228faf87ff22c680c528d864b6ca19e4246a5b6a50863f7e4298853a4a9425eb46078593c429809df04ef08c0836c8a58e0f4d25754ad50ffe442f047b50874067547d7a19d8466206c107dda1630314c14b91ffca7b703b90276c501e85380971a1de90d9086ca433b019e41a0e06a9033c0a06d10bc9efa502e0ee64a78085313df410011ffc8b1a0f072116915ac856a420c9e3587ff29f000994077a53df2952842980ee6458d05a2848609e194ead01db936c4229611822225813bc1050036a058181c0c072107238323d191c863a0d38a18604f9a27e8433aa33dd319a8676033e01aa41aec60aa0800840142e921029082a0a9e020a22b5910ac06a94efd8948d09d4867605ed8291c0a520681068b034980d4005e1476f21141257c0bdf0e2a18148200a174908440414420f08b38397404d045fb8261c0ac423f9190d12be3fbd085e03bd29be90da822370d57a3b9913bc168a0edd052e47ff29e6510bc09db021d047b54f5aa57c53cd070493d429be90da822370a1d9aaf87db28cc40fc09b0c3bdd040146d381bb80e08071a0ec1010514a0c23ce09a52237436a26fa88d6010014dea275d4201014b9094c0fa713c324b8d0d908d97433b019f01a0e0d0f068d011e54ec411e24e7a07a849222343d0d128676033c819d40d020d16036401a144ed2892e13b7897f84bde0fb643f023ced43ea04ee10a6235e937d26c312cd206d40db101c11392411e91ffc848044438415d115c8b1608a10400423d220bc08c4127a115d0fa70297212984eb0273d4e6f04004971a8f980d9086ca43f2a19d80cf217970687819e04e10928d08f1040046b7a1ae51aeca3b6433b019e40cf80d07068781a3019ee04785390040a826e0478543ae22d90d860957c3f0410014e08040a538ea343d0cec07a8468b0277849f82054436a01c100e34272412ff03ced1f6ca14c2eff0ffe458d06c3143c43eda08f48469133904808200211e108d8042402348235c08f487a843f2a3d9913bc1797029489c210cec0d1602402245c2f160a87451f0f3b8683897a522fa26fb36190ffe433aa19d80f50a5e944ef02c683618a4fc11838fb6847b21b941c5c72fa0e340e4720d9052e425326589270892b04dcc236212f4a8c8039e022b3033b08a3c0cea25ef1336a6c8823d23ff9162c058c133689b21296a24bd423c29b48234ca43a033c8524c0d000685046381201088c0499115d0400423d21068105e046202662589c09008696424c928f8200211e90a5c85d1432423ff94d208d0f434421a250d1486760677819e419ec06750340834981ade0d7e067f81a481af606850352834b838c204cc44cba99e04d3c8402020c04aa8130c88ae42fa011410c50893603092197829cc10010ba2864847ff2102912cc897e021282f3c115c86284223230ed0cd2565e080085d1423ca11e14cfe86754677219d819de0691034a0349c09988997420d0213829ac90a608009fd4434b219e40d0a26720232a52c8200211e9109c040a420c07d284574100108f4848c023104a344574100108f4a264132f011e508f088c6023208ea8081490c6433aa1264093406762b2b0d0f4345219d819ec067506971af78200a17491ffca5ab131d215200a92264c458d01f19456892d440a925e9433b019d41a2c06c80971897bc1f1ea304436a01c10456825fe0f8d05d24324a95284bd626340fa905d24324a95284bd6260651bda6d884608a3ad482801b500e2a8e47036883239191e87254b750466130a010010ba2864847ff218a14c3610130282219450be804c1433425ad823d214b90c908a5e0292814984b5812020800852e42e8a19211ffc8c4712db229780a4c09ee4328a2f3c31ba8837096525e9433b019d41a2c06c80971897bc4bfa9b973ca105d243ea26d8846089050036a0391c191c8c8f431c0178517ee252344b38f2f832423ff93fbc9d5d2675214c0eb9214e8200211e91a0e0d0f022d2116508f284784246020bc08480499218d0d0f4344a19d80cf20d1603429fde823d214b90c908ffe4233011e51a1e86884344a19d819de067903408345819fe0d4e035901ad40d0a0d86022d2116518ae8c564c0808cad11ee093611b78446831c031b8e5341484114c245a08f4852e4324214e52026051c0328a12010b8072460850169234d419464b36a5764b450969913be3cba4b3ea1f54b410ffe458b0227823241166429850ee13be254a10a608ded2a943ff94aec968a12c60277c4aa4858c11bda3e3c29e0164f060786d914aea06d44ad505d24324a6d88460886d403820391c4af8105006472323d0c700c6e02f0a8eb518f64a76080285d242a4015240ae01f1a13bc1e8613bc952e0802a55251bda593c15ce8ae6421099d586078381d0e0896030e0b0e2e07270447d46080b9f44ef895744aa4a37b4607858182694435c23247f6213be254a026704b450e448724436881b580e30070512a70437021ae11920fef079891bda2b9d4a1e2b9a13be3c9a1b5c960f29c104014297217491ffc84ac04ad03a7c0f000f1a078f81030103c0eda44ed894a84a6887924b08a27782d143bea4a6425300f25043a0b0887928999a58450ddca311487923aa08150620139f085e1293a94883c941e1110f4a43c51888db68b0304d086078581809a089df1def09de4945052e47ff21844147469ae38be174615ce8ae65289a10840bdc87620802a50d0268a216c20a410054a0a174a0ba4a5060573a2b9909a2855502fe05e18d3c05d2855f1b538200a1749477a9b45055f02afc36da2b9e18fe888e1b4e86d40ff0a45250a585cbe135c13660da08da746d721b440da80daf0391039381c6c10500647a6cec64743ff9162e7812483c535a3c8e11e608f09f19140d0b5b03bc2909c7e3c1b051b0c8676033c819d51e4414b914be05100287013852572130a080285d244b7012d9181c1b506f741a910d4a8676033c819d41a2c06893caf0fff34cb0da7037701c69254c17490c928c8e4647a19883676065a525da146820f04fe91db23b887ff8fdb82e922ee817b604c909a105d24324a196914b68c6e05bd8191547ee51fa0cdc8645430f149891ec852e84cd026bc4e7426993ce0269e1b4e06ee038d06951365c5ffe0a524b723cfc269e0ba485e1438c21c650da20da6037d037e84928050a4543a1480990419250a740a56359705d246fb837ec0e3423fb47fd05d2518621b501bf6071a072386b6020a08ae208008401523d81051084404c602052285908ca72660800841512048102908d86e6a48e21c960802842a1233a733096541b440e2a8eb60ba486494643831f80c80121f432d230982f0c100508540856142f0a1642842321c0c88053a0268279f827e4697c75341cd10ba4864952298196948a205e142e30187858742ddc0c2a2bfa0c2804b509b5067c030d146f916a88f68c0287f282b5277ccee4c148426c410010ba28ffe42c5077ec47ea1e000ee5056a8200a17490a920a962627073111d787868200235bd1aec8676033e01a5019ee468e185c2bfe48143ffa08c22cda1ffca40a1dcf05d2438c038e91f6c7bec314c1480d6a42599174c261a0800a398120f0102908d80ab705a3a359947e4359e08ca0a9e02cca71d524701ac6080086a94355219d819de067503590102908ca0a9e165f052e432423ff90a728a3b24ed0b173dd90461025b09fb829485098e380539832d231b8322c2398250c1bc00dea8dfa0a5c94b2392b05e144c71c9784c705e184b7018e04fdc17180c402c3e23de0c2615ff0ffe42c5077ed1ce419d819de0d0f068ba370898c86e585fd05e18a6428e6029ac3d6e11ec85bc049392c48297214e025c686c843652365d0cec0679033e0343c0cf0118a468d2380829c04b8d0d9086ca433b019e41a1e0694033c1fd48607814506474216c57342e1c30108e4a0e301786170e055e0b510d16034481a5823fc7f520d828d86433b019e41a2c068946e1055e0b0b05b136a91b4543bd0514355b0da606fb09fa8a5a8524c91b435bd0d728676033c8343c0d1848da1c8e88521ffc8b173f8108f642e825d05167c100108f4884e02348265d0900932f0d290cbe166d0da7037701c682ffe90500f3809a687ff216280ab415aa292e196a0cea8678433b019e41a1e068c46e10b5b20f50400423d214b90a7012e3436421b291b2e8676033c819f01a1e0678068d1204847b2192516b65eae3c8e11e23cb0136209ac273a0e0c8daf1bbf0ffe458d016303ea4277c3cc437392e828daf03941007893c89c683eaa3b9923fc6d3e0a72865e282b08f64324a1b941c5c107542d902d985cd4100515ce8ae642aa19d588c90435c45e0227f2d81064951a0232bc46a88a7f083aa1b950da8234a460787f091a9214503f8423d90fe08674060788d290da806e5071710798200a369c0ddc070404d322b9915ce885b34f30676033a91ed847b21925466885b205b308cdc45d28b9b42a023088543029fc46102e6a46628a7f1179107582e928c11460486d4030203038952411e90ba284804e152221c31588bce0aa50d6f03641810820c01094205434590d188d1a433b019e40cf806940360819e00d720d9707ff24b8c18aca31018af06d4460905d14b13a594cd1e41b501c5c0e4e0803973a82791a6990a78e2e918221b500e088ade1c9c8bce38d01052445aa1f50803a1c951c9c86d1036a0381c0e34877a0ae08e07438221b440da807250803a19086e3a88fc372c598d19ee966021b9064943c081e240f20699e11ec864942d902d980f120fcf03f481f710b9c8b1f038aa38b90da206d4036801c6116b4864136c406d4038221e283682369d0da206d4038a81b9483cc41dc5cfc38591c2e86d106d301c540e4c5cea23240459423d24168089822770a3c8435d13cc11381134431a0ba4871a0723868fd368a06400a4c0c8f838d21e2836a01c10181e2b7e080085d147ff28a0c4500045a422ca8a3c089c089a113b851e4453c861a0c08217712a380d864205219e40d2c4aaa08008ffe462b262241b0c840a433c81060bd641bd50dec86d106d301c540dc8072639a106c84364a1b290cec0cef033c81a440d280d27033c01ae428f27f561a0e9cf239e109df0f2b0459423d24168089822770a3c8524c24d2905709010400423d21ae51aec8679033e01a3019ee0480482b840a82e8a3ff944b6a26402ee217c008cc062a48eb847986b7a1ae51aec8676033c819f01a1e068c067b9e578297219211ffc92f349c8a35bd0d728676033c833f81a0e06a4035881ad00d8206ca022d218a90ca28669029ca1470c56c3ffc3bb415000a8410074392a39390da206d40703a14d842d8572847b21b941c5c1b660ba1070436c908f64b2786d910da806e5071702e7d0b8805c539770b1f0db10864143ea06d4038221de8324a323d191c8636259b06d046d3a36b9349e86d1036a036bc0e440e4e071b1cb189c8a484c6b7c196944221a980bc305b90e4c1de182d607d48324a33980ce2196a0da868fe08008479423c279510848174a1a2d17f6191d05ac05ab07d585ab8f0e83f2a5e5d0a64100128f29cf006b7a35d908b28676033e0343c19ee128d08eb214c46d3a49950da806e5072706dc488fc87b42e9420ec467c1578170e0adf45a7a2a9ce2ec1005154c0adf42af02afc225a4a7a0ba4a14c0d3c21de863386518200a174915ce8ae645538155036de178611ec8da74932a1b50171c06e51033a698448b482290e5c85a07c741b501b4e85320a5c87714253086c915dc21ba458f86d88432086d40723886ec7d341141137609bf04df16ec8da2a19a83e2a3e990b1c1b62082821ae823d2247809182cbe42c83e3a0a5c84a602c706d88432086d4072383239191ea19702d6011e9159e8d5646aba19e419ec068503450116908f2848c10c914578d1fa323d4318852e42e9214381eac8640293105d2463f94988372838b81c9c1ccf223f1cc0102a21f210da80b560723868fd191e863a0319085e10cec0d6605a3a168511b40b7e07ab22e7d21c26cee1ffe0d07068781ac40d68045a423c22cb9315808da02dc23d59196c06382641216842530771904521648324a38b81c9c5b9a42a885a910af81f154288850e0b623e9a08f48d16468ba19d819de0d07068781a0808b29f4a08f1214b458f07f9442982054436a01c103b045d22424610060f8a84ca07d321e59428884ee18f6178616de32fe08741dc60f8a8acf46ab23e990cf20b5b03428600ca2bc1600425e92e343642365d0cec067c0354834684260208b0f8b0b1e40cd0401507781f15181e0b1e0a7001dc5424286660ff0a1b50355e8877021e0414823d283f008b2845a42228842042208676068b035980900a04c449b81264196c2052436a206787ff21a900d5c0d770360882e00c0417f54099052e428703d5912ce0a3e0fa981e813ed89fd84301234590cec35de0c908ffe4683a1a151a1c8676033c819f00d9006bc0362019450c045fd6158c2090023d214b90c908ffe5058083451a0e86844343234390cec0cef067b019f01a2c0d7e0364035780d4c06c40328a18440c548af642bca30ed088a0cbe24f1047a4297219211ffc8459422d21114414c8676068b035f80d901fd80240230ec0ca289360308818a90d848d874677833d81abc06a63fc10648468ba346919de067c06bf8365c3fe419460c90866603250823808b2845a422281e59414a86760354a08b823d234581a4c06a0100487094090084c1024c882450da8071a072384140191ca089031d0515d0a0806411ead20772f210fa65043a1a150cf20d5610448acf84ef879682d60771844d9e71829721169110c079644ef81dc50a1c0f5644b3828f83ea61f62436a01bc4880c26d9183c18aa08f48d1606b307f60090087a0424c824dc38cc852905c383d590f908c760b4b0967051f1f5389790649823d21b210d92867606778341c0d040d67022ca7f6008a08499049b81e590f4084ee102921b501c5c12993fc3071a0d1fa6d143974063a02d287c8823d214b90c90a00903d0280cc0ca286c84364a19d819de0d070687835180d480682022ca116908a08936024c811140a7284754233051e8333080b1368a871a43cb21b5009dc7f8608f488f6500c01201125c2024436a01b94e5dc1c68347e9cba031d01f2111ac05c002d2a35990cec0d0f0ff40478823d2111408b486844342a33bc0cf20d5e0344815e90b68091b088fa11e50da87fa208f4852e432427f611a0e86844343219d819de0cf6034c01b201abc06a60328a293c0a7284d40beba226c09008445048f857a8297219211ffc864a0308815e50c548cbe061da26fc29cc1c6839740b560f910da74932a1b500b8c1c7122930579465f05398200211e908b2845a422201114b2dc11e920b410e708b51fd109991b4404cba7f24266410010ba2845a4d8886bdc3878841805d309668200211e108f2884e020d040a87ff83bf81ece1eec0f7904004297217451ffc9f9742a281518151e075a07b3810180baa0ad64354a1aa91aac86760677819e41a2c06c8035901b180d0a0d8609718276c0c908ffe4951a18440ca29025095f011690af01f98429721dc5143e7bb63e1e1dc6080085d147ff87bfd09520732074f01d401dfc0eff03c101e200f14878c078f010140bb01458029723ff913b61f0003c8a19d03e921f2f429a83bd90ed8850e077da259c147c1f6c44c387d4d20ea8dc74372a1b440da80dda038d107b8fb121b500de206f404d70136109b28886060f04ce822d410050ba48da7037701c682ffe9050026821318131c041442f0a20e810760638220f0987029482a1d1bfc8700436881b500e3006ee20f7049908a1047a429723ff919be05380971a1b210d928d97433b033bc0cf80d07035481b041afe0d1a022d2116515ac84450577812010c52844e082d0c3b83b6214b91ffc84a60f8f81df13e4c86110f399c36823d23ff918ae933a0360a49c820b4539a09b8054c3e1f0efb446d011e133f691741a1f0dc74372a37390da206d406d781c880e3407283bc3047a432423ff915ac91a1491fa47a90d52983a4308812640cec0681036406bb4228414503c8c3ffc3dd80ec603de1e41890886c18354a1aa91aac86760677819e40cea0d1606b7835ec0d0a0d860835904d831a0b2e823d214b90c908ffe4f3e21458145c0eae03c001ed00f7c07c1047d8193813b61edb44ef87948f62a2a681dbe84004297210e8094c1e7f456b214d80d528d5646aba608c0cec0679067b019d40d0a068a02052539c22d414b91dbe843a025307af90a1805363d5f04004f0221aa51aac8d57433b019e419ec0675034281a2822fa845a423c21110946c14b9372e07944f43a14381f0e87a9433a028f812ce1e044200217451ffc86a946ab219d80cf2067506b301ad81ade0d8e0342836180bb8917d422d2315d17be0886022203078081489b74a0781bd10f7486d405ad9c268297214e50d4886a5433b019e40cea0d563ba30a9a248516851bed12fd200f0400423d27905116e045c074da14b91ffc89db379d067603549e04826a17d78200a71dc2e946ca4bffc17491ffc862204b3813650c2c9e6245eb0376d217c69a6098810521ffc86220d7f861685c385a882a60789856b423d90c928518028c8a87836a06f4823c2795023cc261ce0d4100108f488c60232120d8f2184788324a71990b9c86520296072802df418f80b882d3e0800847a423612098903840a82002787023d410010a5c8ffe44ed877b821861e340eef8786515ac856a454d81098205414b90a7012e343642365d0cec067c068381aa41a34045a42b521114088843fa0800847a4354a355d0cec0cf6033a834580d140478423ca51949074163875f43ff93c0692be468b21a310cec0679035481b040d726a260b1c3b9e0a5c85380971a1b210d948676033c8341c0cf010c308b3054c15ad1d5a08b30d1709011dfe1ffd0ffe4efe26a99183e633623f277ce0d528d564c1d219d80cf20d6f036403618c084100115ac856a454f92d78e739deb87ff263350c2277a20ba29cdc0e6585dc832423ff90cf09ae44c44a19e40c3263de16be1050396105d1432423ff90d528d564c1d219d80cf20d6f03640361818ae8610030898278200247e415ac856a454d02a6c2454102a0ab2406a0ab217720ba48dc74372a1b440da80dda038d041402ffe89a6425a96b78200211e90a5c8ffe47ff8203c0810087b021f021f811fe0e5b039881ce40e780e8603a223a380e9409db3b4b1050396505c40296018f8337414b93a8c1d6f0ece214e025c686c8433b0341c22c476613b2e073e42d8874c8ec9a397922fa843a02d61d5a839f21d310ce805140ebf03979332214ba0a8005420803a1c951c9c86d1036a0381c2e908b1e02e926ed5181c05ee15cf0d074687219d80cf80d6f036401b102196073544ef06abd163c06d408a4a7288e38c100510bc1d4b0ea78757c0e7c8877021e010511b4e86d407270401c163c074c428a14f08eada16b072f418443884194621e28ffe4683a1a151a1c933a433b019e40cf80d6f06ab01b10c6944b8d0d908676068390f182d481d310b620b5b0a00873e87ff21288150c0a77053f8150420ea8e5e46e3a1b910dca8dce422c21b441b4c06d406d78341d0d0a8d0e499d237680e44072c038d01ca00cec0679033e035bc0d90068906ab01b1025c610cb062b21cd50c30074c48280743510bc1d1742d4816c430541cfa0a5c90724647272b836760741473722d580a1c08da08f11aaf42e8a17490b520b960e80817710bc40bce02f0a468435dc1cfa0ba486484324a3ff917be061902f0a1945196c065a4733a19b9096a074c432209a7833b01b20971c341d0d0a8d0e433b019e40cf80d6f034b01b10b2d417451ffc9ce0062ba48fd1b0c85e8255305d145e702f3c2d202b5a0ba29cd845f3817d089d417451ffc8c564c1d036190ad4867905f7116f82e826dc45cfc1c89257414220da837ee08008d6f46bb219d80cf806940354833dc132e856a4d2994a682c706d88e5d42e7d0b8c0b8e0e38891685c382e7d0e2a8e2e436881b500e4a0e470647272b8647c32393954323e0ba48649431f031fcd9bc17490c928c6f031b0178518f6196a08d847fe0a9815e62c9e130b36c90521150f18f80c55047a468b034780900846a12750468373510e10ba10640142d1b2e134d0d764a3b219f019ee47e60cd49c8e49118d9b8200211e90cd486ce46cf2367d19de0679033e033b81a2e0d3a035101a400900846a049d2141108ea9c1c4212813c108c8102a098804c536550599423ca5cec359458e47ff45cd8324c279c27841b800df00df70e32213c80c7208cf13ef0dae496585e18e0a2295cbc841be01bee04f209f905d14da20265d38b8602618fe17860800899749551b5187ff2345938648676030817378200211e911b6049936030c760fcb079842770f4686e3a1b950da206d406ed01c88e21c19d41a2c10c3095f1afb838d1a9e87ff2343929f2867c030c81b1062b41001347896630b64098682e00226c49d410010ba284aa04ab177a82e8a3ff91a2c868c433b019e40d8206b930250400422d21161108c11420c8267b60800847a4297214c40a500480421f021f822c4129823ac14b90a4c281a0a5214220c928e2e0727019690b744c5211ec86494372838b81c9c0916495f85ce83688722829723ff937c889d702760276814dc0530029a03a9d37fc1d4a1a4c06a002608501874da5f891a1e8676069301a8037d809670df701d550a5209870c12a267d200e92901bb50a064bd4193c82e8a2e980982050103aaa14a41dac8674304b05d24de686f510a8410074d17a1c951c9c85e2036881b501bb4071a02f0a46a512ce1d4a37a41bc5345f1b8d0de626b491d36843a373f1b9b0a5d1ba70de1a1b500ddc071a072386f1113be1d4a353c3b5a1ffc86e5071703938223e8b9f42da06dc40ebc861002a802cbd0d6293020d65040142e92369c0ddc0704038d017852d1e86040573215800bf80414421084d28200a2178373e0eba421e021dc082894f01dad052e474da6e69372e853636d7052e423b214d4477c3ff91a1e86894345219d80cf20cf606b7836181aae6a261ffc85890dc026e2016343aea08028ffe421e021dc0828858c0b34a45b03af46de81d749b79436a01c1036c83b5a16343ffa1ffc86e5071703938223e8b9f4db8816303af423d936ae19260ac01052368a323e0bc285550829052e429c04b8d0d9092232fc50b9f42de129a838d0391cda7423d90c928718438d21b440da80715037283938223e8b9f42de02ddc2240245a368a2b9a0bc2855533ab097b08150c770bb911fa28f905d24da2868fd191e8ae64573a2fd817b4178609e067ee2936174a080084320437040a8200235d92962867c0219021b8a5d417490c928640063f017850c6a196a08f48f6e075d01cf8240414b9094c11ed08f1040142e922638098c1a5d0bc305d2425b025b8356e17860a5c9b224288077a8297217451ffc8bfe030001de91dac0f8707ef81e440e9807e54253010e40bb88b5629631a3108b304004d1e2598c12f653ce0ab02d1e1ffc858c0fc10a5705c702a1d0b9c9a480c9304014d4921365107e112a08b2983208b105d242f4817b04d3c430c996c116908b284442cbf0c6e0cb505d14d70268f12cc6097e02662257c2ee44ebc3d3419b032d4131480ac30dc328c107119f48cfb433b033bc1a2c0684357305aa0e8305d14a818ffe82928a068677868282002598c0814895e099905d2452da13a117ee43060ba486400647217e450b431b827f42c783ecc2c7875d41b411b5c86d106d7837680e446a9e0cb48c6e13f5047a4297219211ffc8d1606a7835980d900d9b0240219450a4a05c0033521691186e2aea257c116a0ac25c8a080286d506ef01051131e269a0ba285da0b720faf837701c68d51c2a1d1bfc8700436881b500e306a921c6c6a7a0c909aa21ffd06ee07239a9e833c262250cf20c3731ef05d248280650c191c89a645fb85e1831a81814647c174918fe05fa02e5058882e9219251ffc862204db21361198c5a2e09ca26ba0b1c3efa31a4315e11ec85d247ff2188816f404940d4025a2c26c423d90c928b7a024a01969136c852c135d055408290c0e25390700072b02a1d0cca852a05bb8f5a87ff23159307418890b6ca430ca334319cbec42db865fc259c147c13f20cb497e00e4b0a3e0f3506d403800393896342de8163c447e147c096713ef096f082904004297268f12cc60a1e022d226590830259a20a0269a08008438056b220dc266417490da08dae4368836bc0e440e3633d506640b7d05d24368236b90da20daf0391038d82936323a1c8e19ed46030c8e8b318997823d214b9147410134633827fc0a4a04f644670480844d0581844d0113061dc100108f48fff045b81170117408bb023f03a7c0ec20ec643b281da0080808fa0cb083ae934380a26343705b11dad1a19433a0ed68297217451ffc99e6062b21b051b0c8676033c835981ade068902ee22f7c33f40e9b4d0203afd168c8b7e058f19a8829726804094c5f8a0a5c85d2428703b590eaa864133ef19460a5d063a02e923b59181e0c8e439121c910da206d6038c037780bc2896e2fff05d2438d0391c0bc28c8e42f506468368871882e8a19211ffc8618074da675117cc0cce02ee235bd0d728676033c81ac40d8206ca0c7f8c57855f841487ff2661018ae99a2058f017450c908ffe4cdc0177117be061905f3819450d928cef06b382d1c1d7e8b8702af06640173e87154368838381c2c05760b09052e4324235bd0d7086b9433b033bc0cf20d0f06b381b280ca2866805a303afd170e0b9f4717212980da817e24cac0ed682e8a3ff90c22075e458f866680bb899931adf05d145ef82f9c33200ebf45a3a35990cec06b132b304a608b105d245c381578173e8715471721b440da80718038201785154e15c20ba286484324a3ff90d828d86433b019e40d400d6606b781b200d1205dc48578648c0c320be702fa03a9d0a0a065145a381d55163c0cb6075fa14a4170e0b9f438aa1b440e4a179a4321065a82e8a3b590ce8194d02ee235bd0cec0d0f328918fe0c91052e428701d550ba486ee038d0391c3286105002f0a1900647414501ffc993a062ba36190cf2068932890505452f8a078c9f8e9b82e925ffd20a00bdb191f052e421d0129823b414b90a1c14060ba2864847ff264683240183a062b21b051b0c8676033c81ad80d900d9b0344819451d3699230c93217d4c92419a931f8043a0ad5052e452f814c4bf1419211ffc86190328a636908743a6e0a5c864847ff232ec196e07524c8626435186c0ea7474da143830561d5632143ffa1ffc9908062b263e836143ff90c340c36074da16610d6286760340811408c2c194519760cb70b310fff055b179b867781ac82cc41844328c1b28328c17450c908ffe4c68a1828182c06294360a36190d888676033c819f00cea0d1606ab03438c72463842004100131bc0ad6495f05b650832116a23f23bba0c908cb7065d8b3687ff21b210d948676033c81aa40d8206b90c150c568c54a1538318c185d15ad0ffe433aa19e10cec067903608584862bc17451ffc86a94355235590cec0cef033c819d41a2c06c8067f81ac80d6a068506c304b8c18ae9029030801798218612be022d262b0282a111a08f4891e02460b3682e8a6171312605dc46b7a1ae51aec8676033c819f01a0e06a90346033dc313218430ad50400486182b59153c040a421316c0820021745310c8be702ae060e83112040a454f0610c56b43ff90cea983e0cf1040042e8a19211ffc985d02b521aa50d548d564c1d219d819de0679030c82f980c340675068b01ac01acc06b6036401ac80d0a0651465b832ec257c0459422d26199153c5ec60800847a47ff8597d081488f7024601090170c5eda08741dea0ba28ffe4c2624b8d0d9086ca433b019e40d5206c1033c01ae40c5285dc45f38430c2b5417451ffc8c574360a19d80cea0d6f02ee2610923f21dea080092a3491fa1570915c19d80cf206c10365183387ff21aa51aac8676033c81b201b0c12e318ad041608150fbf03c301f780f308f4647ad214a4c12c174515ac93be0ad505dc430c8651851f0259cbadc10012342842423d5047a467f0341c1a1e06a9022d211e515ac848c05778446834290578c080c5682608504845309ce82ee2186462b417450c908ffe461b818680ca290290bb904be0bb912de0e2b04e409b1083e089505d24c0106498222845a862f818c032345fd4328c41404d3c14503bd417490c92865a42e305e690c3c062021cd06d41c8f061118af06140bc3054502a30ace831004e9823d247f808f2847844638120111ac17b947e383f18971c19250a520c7e2f1b08da0a0917b01d3708d62f1906d106ed133382e30188058742918bcac291848b41a6009a85dea0b6a32fe0a5c864847ff234d80d900651430e0293c4e3411e90a5c91fe029ca1490149c04f102402231827b41005134e89a6441f9009823d21921145e13c608f4852e47ff82e190930049c0a73047a4297224bc907c16900b2016621ffe093a45a385c184178b368200211e9116e045c11dd069609990b9f42e821714a5fc10010ba285f60280017711ade86b8433b033bc1a1e0d270260a211c23c415642e1419250e4a0e572e85167742e2926585bd0665823d234580d40163c090106494380039382e722a1e0a38120211ec8dfe4380a1b441b5e0dc70717929b847b24590122c8a5708ac16b18200a17492e909695025a925f8bb7064886e3a1b950dcc86d1036a01b581bb40de6038d01bc8135c5db21a6c06c82e2917440ba508f642e92371c1bde0718048b214a82d5484f2036a01bb81bee11a904d3a13f10bd417860ba48a874941037f90e0086d1036a037bc0e3006ee04cfa46a4134e898702f0a13c80bd413f20cec0d0708b317460ba506150cb506ee038d12a184b396ad8310065a8337065a86e3a37390da20daf038a81ca0b9d433bc34444b48324c148832d4259c26cc1b0462bc3938257e447e08f48a47029d05c3c2df8120211ec86d046d3a1b440da80dfe088fa1254543c23d90c928495052304b4c2e7411482174148032d41718337410050858085709d506761a7d0648468ba346919de067c069b8365c0ca2852e47ff21870866428f8543c14b90c908ffe444d8251c09c08d36469ba19d819de0cfe068381b040d920458462ba40940ca28611088d064847ff234591a348676033e01b041b2e0c574812830780ca28611077b21e15089026da0a5c864847ff214e52cd61386147c3bda0cb485ba0b9d0648432801d180ec812af46c325b650cf20436054f0355856b410010d828d864362219d80cf2067c033a834581aac0d0e2d6d06c84365219d80cf206a9033c16b8821284598360a36190cec0679033a83558b5c412c84f744af822cc108820a435bd1aec8676033e01aa419ee10c327ef04c50bc3040a486184af80ad4842608b30b9f4543a38bd1b5e1c06235209a74b4b04d9847b219250de206f40380038b81c9c09ae026ca2a1d09400a5a05cf2331832d41aa51aac8676033c81b201b0c43b60bd21786080285d2425c810842d1e1786227013320ba4857042fc0ae7844d848082f6061688cd0ffe8b4289a787ff22c689d54379d1b4c376e11ec84b404cfa37691bb686d106d30371c0de00de7048b226b8111c136211ec864946d3a49950da805c4037283938223e92bf122d0400421c14e8830e028ec328c23d91b4e86d403728393829c8245a08008430021a840a8a3614798200211e90cea0d1609b7840a82e8a3ff928f204cc499d23159132e8bcf02fa05dc829ca1498328c381d0e088705436881b500dac07180392838b80e4852821ffc8d3603500363809c285024280a187011b418f20a5c846a02928501858d07c58200a23d90ba4891646e3a1b950da206d406df01be81b4e04144256012b825d284fc431c88cf868b21a310cec0679034a01ae428f213320ba2958d42f9152c8200211e920ae048c02052235c23ac10010cea040a44bf8235ca6141b28971c1e11181e58361b5e0e3620a1040142e9212b012b407844269216c41bb486ee46ef21b440da806d60392838b8223e872429c305d1432423ff9178c05e40315218701874065142ba832f880fc17450be413061a0e8686433b033d80d9006a6097185398200211e90a5c85d14324256210be4158d446b810942b8e04594683a1a110d0a8686433b033bc0cf20cf6034e01a801b1c06c806a381a240d4c04f00971811e108ea85394ad40a06823d214b90c908ffe42c602c58189e1595433b034581a3c069c035001ad81b1c04f0050325690115c86844342a1a1919de0679067b0351c0d1206a6023c211d50a72891a028f2192816ac18f208f4864847ff8565c088c8480467fa24e919de0ccf02e0a1a200b3c11e208f495560a5d047a4297233f81a0e06a40457214e5091c111a0800840a4260a33b919de349e08008ffe4aa821630162c0c4f0abe010290cea8676068381a90ab6c11e90a5c88d70a61219d819fc0d07068781a9008ea8539448d01118115c88972a890400423d214b908148cee433c219e919de0679067b01a080d42068c036501a7825c604f0029ca140508d40450024021238457412380918053948fa0475861d8307c314411e92a8688d70a61219d81a0e0d0f022d2116508ea88970246053382404100108f4852e4205219d519dc8678433d219d819de0679067b0341c0d4806a1036501a7808b492e30278014e50a02848e2977040042e8a3ff9081486754677219e10cec0cef033c81b041a4e06ca0260a4b8c0be8315a0ba28ffe433aa19e119ee8676033c819f00d2806c10365035d8099892e302ee22f3c62bc10011ade8d76433b019f01a0e0cf7022d21110205419d50cf08cf7433b019e40cf806c10365035d825c645320ba28ffe4683a4ce90cec0610232d040a42662106022d417491b5c94e046d781814180c0e360bc308da297308670815082f08f30676068b04808324a499525ca447e25a22e7e0da08da74932a1b440da80722072704b4488fc371d0da2381e0800852e446b811a8081490c6433aa1290a57c345d0d188cef033c81a841a7653020cea8678433b019e41a1e068c2421069c0350013c0280c24590b884afe0d28265e12fe102a08d4431a19ee102a0c78140a292a10020a1c14b327230d0f48c5948d8a3b212901ade9476433b12738200a17490c80064402f0a12e809fc842017bd0428081506402337065a44c7031f8a4cc18e0322c17490b6205d045cfa4b45180c06050bc30645431c05e1830f05e1863712ee833a84ae0205434590d188676033c81a500cf0521e1a1e868a433b033d80cea0d2e0a420997844b81118457410010ba2897a0860017712554102a0c80178621c42e7a08f08479446b12d982e8a3ff917fc4c3208f48d6f435ca19d80cf20d0f0346145b86bb05dc88fca40609c8c19f06bb417450c908ffe43050305831542a7856b41194153c4b6e0ba28ffe49c884b8c15ac856a462ba2f389c94120123fc08d608f109df1ded0400423d214b90ba2854502a302a3c1cee075a07b381dc50f8a87c84253010e8159e86a946ab219d80cf20d1606b301a1409008459446b024dc2d1427783d14277c797c100108f4917d422d250890cec06b1035a050542852040a4863233b90932093706778359c5a3411b0156e089705a3a41711ace8cef1a2f047a468b0359809008499049b8b468687a462c9c8c50540814846c055b82268953c10011ffe0444020c820bc0b702cda0a5c85d147ff23ffc08d80ab7044d011e1170c053602d22315917cc31ea27ee1eea0e8c07414878a341d0d0a8676033c835bc1aac1391272d0400456b215a9272c8a9e055b90198200211e90a5c85d147ff2129827a4867606838343c0d5206c108bea116915ac856a421301064081490c6467ba1264089c067c023c235d80a6c139602a70315917ce432a08f485d147ff219d41a2c0d6f03640120125c613bc4342a343926748679033e035580d880ad642b523159179c0be70bb90400423d245f508b48897024c810290832082f056b2478c23b414b927483ffa1ffc90d7086e018a5248642ae1cbc0e9b08caa4cb09c8c1e701e6c4e661a0e86854687219d80cf2067c094601a240d880478429b062a89cb8f2f82c707d483ca138d82e8a2b590ad4854e055b05dc82e8a3ff917fe05fe0bb90ffe49a6a2ffc0bfc052e4253010e81dec0400423d2174526dc07a007a3a1cd41d4e05dc46b7a1ae51aec9348433b019e40cf80465068381a3019ee040a422ca225c2404100108f485d149afa15140a8c0e7703ad02b3d0d528d56433b019e41a2c068521230400423d217450bb88d6f435ca35d90cec0679033e0341c1a1e068c067b843c4215688b7022e0476877b0399c0ea4079608ca8f26823d235bd0d728d76433b019e40cf80d0f0346033dc090091fe08fc8235823b43ff91a0e8d0e433b019f00d9006c425fd040142e9212b012b4267e0cec345a0b1c3e3e089c11661ade86b946bb219d80cf2067c068381a3019ee42ae163c1f1a2472345a0cec341e0ba48649463f019000cb485e1472721b5038d41bf025d886410a130591169f0b870b9d0b87169f058e0f0d0dc606fd814210a12864108e306000bb906d425e10c0704c7032390e4486d1037081bf0977c496c57bc19d819de06c8036104b8c62bc1b5072741925223e85d0436a01c55223886d1063701c9432d416c4773439380cb48e2e25330471142f0c7e0cb50e4e0cb506e1037e011c4284410050ba484ac025709f785bd114a854d840a8297219211ffc8cdf216106d11bb506d1070b058584c389ce856b2478c23cc11b008ca431a0ab4102a118e124212ce13620da81c120b88196a22dc2e7e0c928c8f46472198419ae196a12dc17861b5e38da11ec86e503750453448b42a1d14ac196a0c92849645cf229188a54187832d42de832d411e90a5c84a504a38480836886fc895804008200217450c908d3606b781771215e060c091109c682e8a19211ffc860a060b0628825804cc8266219e434b42e182d242c787b742dd848b41c682f0c3ff922a0315e134e91a9060705e182dc92848870865a830205e185cfa171448b417185cfc23d90c92852a052b024590cb48dce46d7872883688725833c81a1445741090205411e90a5c8d16069b035bc090090af0527120a85af02a9892c41be91bec86d106d30371c0e4a0dff083a9214824c84808527048082402293829cc19450c3844da242a19221a1e47ea08f48d864362219e40cf806890687011e50918116a080090dc081506d40372907583682369d0da206d4038a8393882a410510bc28abf03020ae6822d2357919de1a1224a41075088fa1b501c360e1e24990dc74372a1b440da8070e070d8164859d43ff91874089e058b011650b0490201a0f046508f311aa0d890ffe458b818401ffc8ad648a78c57869b035bc215e271a0cec1b060cec0d1623fd11fe08f30400441b0106408f2917708b50ab70236015a50b44901d0d530a9e0815040042e8a1570109e05dc423c235bd0cec343e084a13860cec069809a9064946e3a37390da20daf039481ca0200e065a45bb8665865f0b2e88038a87833b035e8309419d833ac47f823c4126829cc231c08148469090106760d910499138d040a446b01188240419450cf8365e08f0847944638120108d204650815047a429721290128c1202118e11e6080088660437840a830e0651829ca1a250cf21a960ba490de430f117f82e922f5c8e4c100110be04340815052e47ff212981634043a023c22b590d148cf61aaf0ffe47d301d300fe2079107c383f7c1dac0fb648cd07a888bf0d8682e92192523888a7a027701358239005e148d90196916ee0c26057fa2f68332c1749187e0b0f42fe09d682e922a1d237c8c3f0587a17f0275410050ba4864942f0a46c80cb4919942910155809ac0414421609ce8200a1880161e866e442d02d382b1414b913b63ffa0cf8343a0ba489a742fc899f8200219e00d2c10c008150b6e0921119f1ffd08c709010b1a021d045f522ec2b5a0990285e163446560c928b7706638aff86b785dc88480428421568d074687219d80cf80d6f036401b10865c19d86b7c10010cf006890205211b0477c14b9094c043a08bea45dc23cc27783d442fd8337419e4344c14b91ffc84a6021d02c6822cc116522ea1a261aac86790d0b06760d4105d245fb017e82c241854332c1a584cbc174116ee452a0c9286d046d3a1b440da8071507270448888fc19251b8e8dce4368836bc1bfc0715039402a1d0ba08b9f45bb912c847b2128022568a8745bb81c050ba08daf1c5f056a46c3219e46ab42e38250c17710c20315e0b8c196a11ec8649437281c001c5c0e4e088fa2459173e84a005c782a1d0cc8196a0da80700150f056a44cba1ab10cf834be09a8271a080285d242a4015281f1e85bc02e8243a057dc20ec20a4336c32d423d90c928b8f025001969150e872543688dfe836a0e2e85cfa2ddc171e196a1c5c0e4e080385d082e921c681c8e05e1432322fbc647c17490c928c1a030703cdd1e9c87b044c38259c147c052904dba273d1bcc86d10deb04fe437d237dd0da206d4037801bd0135c13620da81bba0800847a4297210290900842604a38459823d21238123c32fe0a5c852402870a068200211e9087c087e115f052e432423ff9204a10b018af10bf0e130445090105e144d7026d90bd81362217e373e0e4a86d10e2b04b209eb05c6030f0b0f82e8a19211ffc8675486910a182e8a19211ffc8d164848219d80c140c16202905d242f482f58647c293c270c409485ec17450bb88abb481086b882002401823d419e433c410010862407a20a0323a0978265e1b4c1c5a1b4c37da0ba28648485ba3058215e90290ca3052e42e8a19211ffc8629462b218280ce019460ba2864847ff2305883f4100108f4852e484a0102908980431022ca4168094a12020a5c85d1432423ff90cea8678467ba19d80cf2067c036081b281aec420e08f48436082b84168240414b90ba2864847ff234590d188d1a433b019e40cf806c1035c8365c204a06514338040a418ac8c360bb90b8e122d05ac1dbf105009a10b87173f0b9f42e822e380b78245a11ec894e04a7891686e3a1b950da206d4039101c6820a0323e08f484804297217450c908ffe47bd819300bb88c360314a31590a70045a42220612823d240e8324414b9128e089b08b3052e42528221c22d4401c5cfc14b908b28531202105d243030301c2f0c100108f4852e42e8a19211ffc90390205211300862045944a3812940a700c57462b21824186c05dc464f84808200211e90a5c85d147ff210f810fc074603a4811610bb88538061b0c56823d2192111fc19460a5c8ffe43380307c62bc14b91ffc8cdf030e0c56867786a8833b0d5f880b0ffe821b040a833b0d66826a04e183688dc782ee210291aec867c19ef06100af30604134d06c10c53052e451d0286829cc14b91ffc84ec09c1052e452783ff90c38271e098c105209a81382200a19262004102a0ce40ce70cb5047a433c219e40d181202

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20110 24205 == neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20110 24205 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.scStep1C 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 6 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩, ⟨(sz.scIncC 8 3 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩, ⟨(sz.scCapC 14 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b72 : f 72 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 85, 90, 120, 144, 152, 169, 181, 193, 207] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b42 b45 b60 b72 b76 b84 b90 b96 b103
