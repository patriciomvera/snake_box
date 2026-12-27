import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 100615985488007) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 48932092846103) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126943852662114104741478532)) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128105521160329))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661834773) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 64324987412517) (.fork (leaf 64325255864341) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 65424767508503)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 65424633258007) (.fork (leaf 34638307581975) (leaf 65425170161687))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681115943860034904130))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 1630279) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 119311039013063) (leaf 119310502125705))) (.fork (leaf 119311039013061) (.fork (leaf 119310502109321) (leaf 128106595131529))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107668971721) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))) (.fork (leaf 51132458688525) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 121509793849485)) (.fork (leaf 121510062301325) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 122609439695047) (.fork (leaf 113813078204559) (leaf 139639713815582235803861190))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192721))) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327403610181)))) (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237781)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1777753))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568856)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690018385) (.fork (leaf 53332555800657) (leaf 53332555800609)))))) (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 16309346531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489))) (.fork (leaf 62129856913457) (.fork (leaf 62129722695761) (leaf 62129454063665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 66528440279095) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 140204310323383) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 16980599003) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243663455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 141304358985975)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4260185))) (.fork (leaf 4276569) (.fork (leaf 4211039) (leaf 4260191)))))) (.fork (.fork (.fork (.fork (leaf 4292959) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4440523)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4440531))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489729) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979))))) (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))))) (.fork (.fork (.fork (leaf 1990691) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925307) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 13825171534))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142)))))) (.fork (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3e5c1e0e073c03ec03fbcc79c6443428718e6d1d740ff731c587e2b21da169016940b4b075b01fd81f9ee3991fb55dbb078301198c8588e7a075b83ae81f640ff703f1243051dbcdf5706b337614793c39dc09308c9a71f314ff1085c64197210229dc0a780f8716d70ed2af02a2dac9f8e8b6f043f01da88c671d220930893247f703eec1d8e077247e5a1f401ff60ec607ff97a8d93ea9de56fab810e016dc2b2d45ff860251b2c8d9b479729c0061860d6a435b2365c0d9c137c06690335c0e0406e20380019e819f60d370352034181a8c049e6f0e012b81fae84a6492e18e640b500adf02e35d81832018f4cc7c2875207c3e3d4b1eb23a780f9c0ed247c5b7d5c1e34b19a4533033481a6e6bce0eb45e990edd5e990ed508db072501d401d745e991d170401449938e8508e2047204a5839281d1e0750075d01d88c7360fee04bd18eb1168e0b4a075723aad087c53fc453b02dd809288dba46df236fd1b2e0d9f03688386c0e3c0dfb071dbb80aec018e901d8e8a7631d103aad16ec5f1ebf7f064029fe210f8755d8e7c66cb4ff20c800a7603fc01fdb1cd42acafcbd81983f0c2cb8169c0b1231ad22968c7148ff607fb98d7c1ff4e11c076f21f8914cc5f571e4f0f9607d7839dc1fde0f0631af98e0114cc0fee03fc5d83b1b138df0b8d2c991bea30fee0297014c00fc2e372077183b3dbea69de5522da9b982eb2326d12f4043e303322dd8189e0c52093f21f090914527068e722adc1b2e06f614af53fc43b9210f87e5c190014ce053429fe294bee34d846cc59e53fc421701f8510fc043e0ef2a10e01b2c86cc46cda365c1b3406ce06d70377c1bcc06e2037704c20c63a6320719f83b780e4c076ac6330b6f020023ebcc61a880e03a08100109308fee3186a1108110c088703953858c180e53b029ad0275d13ac898704d518ba01fdc09e6072bb64b41cb488c717383800450943fe81f760e87c6330ef3076921f4116df6d42c61a8b6b159518c3c98e607640745099990ee48c07bfa90ffe45b78ee2820022ead1934e2f745db0189018940ebf07ff23cad1dc48c8b4603836291b1c8d8f4669033680cdc0668068b01a014c643fb8c5b062d403b2099990ee48c0729d814d6813ae89d644c3826a8c5c88a26045509830c552854648190fee04f301d991316098a30f6049041d9c876842888231c0a9c284a08008408076334e2a3b1c3c991e0c62d046038ff2afd18ff28320185580fc28e773164a1fe30ae43fbc1f5e0f063150971a50ff00fee2fab98a890ac00a7221bd03c5dc558842e0ef2b8aa40da0878a436881c40211262af269f01e4916e5859216d60b6e30b2079287f716c8116d76ec61fdc08770ef2a10e01b2c8d9706d7438f8c8bdf5387f702728c4848ac702b0028980a220f9607f598a181d140ee303b323b39bea6842e0ef2a1b410da20710084498a2948b69a9e1fdc518503b42916edb34100109308fee3138211b811bc076003a523a5dbea69de563b1a1b4119f686d1066901c401ad41089094d8b9ecacf63acac4b88b6b05b91871ca6f28cd7068d0347c1a740d7e312f97d4d085c62601fa9b855c3d5587c079f43d191eb6df250fe9608e47f7010b83bca8d9643682365c0da20e36038818918c492624b14dc842245cf65b66c35705d655ff8c9b87f702ffc4f249a9e1fdc5fe543fc02ffd353d0de81fd6619f07cb01fe01fdc5f534217021dc3bca843806cb21b311b3686d046cb836680d9c06d106d70373c1bbe06f803888374c1bcc0e270723838fc0e20118908448b9ecc36a8b6b057d82bf8c3cce15f0200212611fdc09e603b73880d08dc08de246c21d291d648cfb467fa334819b40d6a068b04a6c13acd67b04d503a5d118e054e619961c729bca335c1a0c0d1a068f834e81acc0d7e079f2326d1fdc55cc0279158bcc3e00f6a43d525aa30f555cc87db609d76fd589d6826b026b8919415381594850a4547433587f71871413cc076e70e9a1d3991b0874a467da33fd19a40cda06b503458253609d744eb2262c09b15c0ec38e5379466b834e81e7c8f7e6ad318729b06ceff61fdc07aa4b5461b7894db5cc87f1c175919368fee04550b9e90a8c25e5130602b2946a885e444e301990198c2ffa5ce0e00183310fee14dc96d980eb42e7a159389a9cc3560768622f8ecfa9bca335c1a0c0d1a068f986897e3cbedb2fa70f6a87f703cc9897c1e6214e40a6e30c5a3a780f9c1af3476923dcd1ebedb50469ba34e916d60cd2066b97fa11ad4068a021704a6d587c1fe01fdc075a21d9a2ffc2536e17845b582dc8b76288770ef2a10e01b2c8d9706d70373c1bbe2e7ac2d90fee2ff4221dc3bca843806cb2365c1b5c0dcf06ef8b9e8c2c861676b9901da11d9edb2d0ecd07be43cf36cb47b543fb9f33c28980a220e576c968e5a8455083398b0551260ac204bc04bb17d4d10ef0ccebe9d7d321234097a053b03fbc1cee05d6464db84740fc2843e05bb18199189c0c4f03b001e200f9c07dc1d3417fdcc27c8bff0609184e83cb41005c0ec858442b89e7d87f7184ad1b5c86d846cb81b380dc006de038e0a5684ad0064a43e121ee1158f15eaa34857ca1dc383d190c948f5b471b238eda30a0d97036881f090dc00dbf52b50ff7303307e284b7025bc09700972055502ab81fd60f9605d5a3269c1b28b6b30812189018940741075f83b89216e868146690362819160ffe45bb07e4b046a1900c1fca4c80e6d245a024c376ed0ec80e8a03b503b8c093cdc69476ba91810d028d0670370334819ae0d12066b01ad8c1ca5f534539029b81d9ed5790ed10fee021707795087009d644eba365913545faf06cb83b392e2980621fde608d4320183400ec807263064171a5c0dd81ae14ec60ca3064181ad17fe60760fc3074230330736856b8100109308bab705a212f812fc074603c401d91093c8a760340b819819a40ce7068901a38c09aa61313a7049845d5a3fb8bb0085d002e881f8515be60902e34a3a280ed40ee3303703b6d1394049e6ff421a051a0c842e021c0334819ae4cec433d034481aae06b605f30275d176e85ea04c78263808f416c2087c0a7603fc5f53824c34ff1085c607d421f021ec0e6c0eaa024f21a0519a40d1217ca176010ba24d591f975dbb43b201c980ee48e8a03b501746897c175919368a76021f1819916148c4e0627dff7824c23a280ed4c66ec0ca87600745229d81d54843ebea70498424f21a050d048d064669019a819ae0d120347035ec0cec0691066b01ad81f5e60462f4f971a54a5e07e16fa9a1e59182494521fdc0788127303b994c2a07744513b63e820022ead13946040425f025f84e9d7601c02c175c076bb8090c0542e44086a236b90db08d97036701b800dbc256814ad024bd125c8f6643de36f48aaf21f8217568a26028881e710f50d7cfa7cd0fee0217021b84bcc89d644eba365913545faf06cb81ea12d080dae0288e00487f71800115e407f82ff4210b8087c1de544eb2275d1b2c89aa2fd78365c1d9c8dae02888231c4c1830cc573822a7c92e417591936dff246270313c1dc6843e053b016091bf6ccb046cf82b1c1c74192a1fdc5fe84ef2a36590da08d970368837dc0e2010890b030fee2d8da1582d9041fd80ff00ff26fef87794bf617c861fdc0d9b436821b380da206e2038804c20211243b30e43266782eb2326dbf7807d82fe123138189e0628065303f591dc687f442d4010f8a7f8bd595f3c816903f857f004c9f4ff20c817efa087d7ed24c9e07f6bf6707620745a10f8a7f886400200a10481d168a76be430fee03ec16c6d0ac30ece08008bab426b026ba9e2c2eadafe0098b2c1b02edd156685f604f50621820022dbca71453b029ad02499092489d644eba20cc084c53800815040142eb2143014340a1b028717ded12f604c10261026181ca60748077b01e181dce87764775321ac0fc2887e02772158414e65d892f0321690169526f61f2c0f0607d78100512648fee2fab210400882088a04458392c1d0c0e56472da1cb1beb207e163f9221f812f40e4e6faf0ada4b8188b47046b236b921b6629e1fdc06402f4ca3048168ebd760ac247f21cdd0feebbb35db329fe21902f09c3fb8aa216c8a0e7807f82f510f26af9b013cab17c1261a6f28cd706830347c1a740d7e06c982a28afd0854c024f22e280c20065a56f3b59619a508d6a44c5833480d8218c20a843ea469fb01840acb08d7b435f235f919a4066a066b819a01a2e0d27068f034b80d15544614cc57f045b715cc494dc3ad81fdc07f6b6450401449922728bd4888db0238823981294094b072503a3c0ea00eba02060206ca7f886402f8517a64144f7a760bac8fee05a38169016940758475723aadbc14a90a051382d58bd9e5ef046fba37ed0dfc8d9706cf81b441c36071e071d0376823122974534f05d6464da3fb80b08907102bc017911c36870e470f2365c1b3406ce06e781ba81c6c0dd306f301bb81c7e04f044f122798231204d443262325d18cc0caa4663031e80cc412cb09c905d6464da3fb81154512c1bbc97ad00b08907102bc05e300bc8d1a4470da38790ac80abe06cb81b381bbe0718071b01bb80c9889e70637a32dc4fdc17591fdc0df746fda1bf91b2e0d9f03688386c0e3c0e3a06ed0462409e0dc5f0c910c9787cbdea2ae065c4787f714ff10c8171aa0a740a761d97093247f70252cbb143a4e12345e1344e50143814cc0f97024c23ebcb3beb26858cd2e24125368b6b05b70335c19a40bff06b7a34181a740d4606a5835980cf40cfb1861819b8093c8cdb025704ecc08cc5e1c065583c1c12648c9b43ec17928bcaa5e6d42df039f989cc1f851fdc5e66561e21ce10b505e6063eb0fee2f2fab0e91d5c85a81930a1582b6ec3fb8bb0885600539029b865120fee2d5821ef964cc3daa0bac8c9b46270313c194c0e8607e52b0f91facb1c95f3d270a83fc03ad80fc28932464da18701fdc0438043b978b90b7c0b7e05bf839f80fe48fd24ef2a2b7c0b500d9646cb81c081c240e2e0593a2c9931ac08aa1855073c07f7176113bcaabf942b00158465048d9646cda49701b2e06ce06d7037dc0e04070015622667824c2f56c1566b18c05d3a12c0123e8a8725f4847c87cb83c991e0e14b303f0a3ad80e780fee03ec5c6084992252c1d56a90a6ef10f07073b81261bbd6850e03ec177c4b89c893a07452299891b08cfb467f2334819ae0d5e06b5035981afc129b7cd70fee073501d481d4e0fb303ee5bd087f71778915960e6a03a903a9c1f6607dc2dc8078e87f717759b81888db072583a980ec00e924755221f8a7f88640aa2107d82edea1cf00800849847f7176f9bb8688db0237023780eb8076007453323114b4053a29d2b4e28763571090fec0fee075b01fe2dc343a4adebc39b81d556fae12e40ab2039303b580ec80ed2076f03b2aec04b7681e4c840147f7021f8299c14a84437821d810f614b20c6d01cd80fc407c6073703f281f160fc6075501e711df6082746cb2366d1b2e06ce06d701b8826105d8f2df5a2dac16dc4fc7574d07e082d202d282d080fbf50670fbe99e4993a829d029cc1e268b6f1d950cd764d12671b64507e1669e0f2682c40b2784b7025bc0970097204b982ab80ab00faf04992326db9da89ca2ead974fd14fc0540074f84b250d028d066caf0334819ae079a46bd81ad8144c129b09f9917602cfcb3c707c923e3d185607a64463ad2784992326d0b7c0b7f03ae04b250d028d066caf0334819ae07a046bd81ad8144c129b09f991760188eb3c703f723f4918340f5745a7022a81654a1904c195d2c474301d800ec40ee34964a1a051a0c8cd2066b834481af606b6094d91760188eb2944217173ba9fe410051264875a0964a1a051a0cd95e06690335c1a240d7b035b04a6c27e645d80b3f2311d678e0c2b060d0ca51085c0fee2e82a22281116044607372396d1ce6872c450f848111b5c8daf46cb836680de406f0293f53fc43201263cb9dc0ed743b623b691d9c87666d8eb6c2911540a1f046382aec14e40a6e12302a96c13fc8ecf43b42261eabec916d9b25738911b60e4b074f81d700ebc0760074923a2914e64d3c0fc309324964a1a051a0c8cd2066b835ec0d6c5cb0473301d441f340f9f025083c6d1da68a730513821ecb98407d16897ac74421984f3805b583e49258c0f8f43e321e6921db46920c805cb745ff81f194a968b760589128b072068f9245ab5c48a2ec04fcc258c0f8f47c921e695bc34692b94a8e7e075d81fe80ff80edf43ca221eca7f886402a880fc6ae34a94bcb93253fc4743039b90e888e5648660289c678e12c68fe5040144992190014ec5c8a2e41a11c408e40ebe0749a3aad09288c12051382dd94c143a180f2c8fca460902dd84a28ca2c712d04014499371e11114088b03a00205c09400e6e472b22ddae2f571b5162445d8651602ffc0fc28b762e3723ca971223f7aa9af6c8a1fdc258319b2354403f0c39381d160ee303b803b2d1daea6662a66a14ea9fe41fe2a8841448ba452769144e097a05ab0234d67920dae46d7a1b61203a892f46cb836680d9c0db6038e2b4187f703ad80e7807d803fc01fdade842d3ea0543e5cb87cdc424737370dee15d4ff1b86e0eab07d35bdea31a01d101ffe0ec703ff03fec0fbd6f3a10fe5c2d2e1736e201ffe0ec703ff03fec0fbd6e421dad6f720e88db881c9d0401449934ff1103e088a044701d11b710463444e516e2517fe4ead086633a900e708d6a435b239d949140cd2066b82b7c0d620d0605d52c7500b800e73588e216998cbc10050bac850c050d0286c0a1c05562df9a130409840986072981d201dee078603bb23b9d1dd4c86b0c6d0277909dc8bff029d16da8789d6f9c0fb0073c07cb94ff10c805bd76df503aaedef41fe01d6c0feeaa215bd82df116f851cac887e1cdd14ce1e3d5bd74a59021f81f8e0fcab7a70ee3074581dc01dbf6e426cca3c6e0f2c0f2a074981e52de743f1ade8410053dda24cab7200faf1f35118d0b728dba72dd883c7db3be0ed7453b16edd17fe129b46b5233480d6206c8122d84b28b3760fbe43f0298099518cdca5416dbb4122dc767ad0e0dab927ae4eaab6448a5a02b0015840ac40ab6055d829c814ec0a6eb6bb042e07932b4dd2536d9df05ff835a90d6ca51e46690335c1a6e06b1068302ea948b607e15353a296988554fed1e5c8fcb421f53bc84e516e10b70c53fb47d796dbdb71052a248f93bde0a684a597121053a2a4b87e1828602868143605562db9a19000a7414b32a8801e710f50a92b18820b784934e5b6564e90932a9fda10b8b6d65b6e043f0fcbadb536da1123452a210fc1f4aa01a5132a267061e187814a88d6111b8830e02e6808d888d34bca0114816a498c99335076e424c23269b6a05b4942de02de81cf40eb707d903fd81e4e850eaa470730074f03e1c1f360f1a428716424d79c3fbc1cee3e6a2d9c22d2c1f5e0400424c2c455100c049a074932361b3ba5af1467db60b63b041d681e4c8faf2cefa2d1c0b480b4a2d9735cc425370e122d0b6c9e1ad486b646690335c0d1c0d1a8887438445ff8c9f8632cdb201f9d0feb2d8e8f26a6580b910524cac560a1c0fef2c9a967a81e0c5af444b903e58b6100e7707d796c390eb412c9594345d8ad852cd910e94b58d0ead076659f0076c85b582dd8498c4adc526401da84c2e876659f183419144c0cd7035b04a6c27e6170a076d21db10b4c37c1b1df5a0b07cb01d6ad7443a2910ce2673433f233f90cd40cd7033a019e1c18c39dc1f5e04986d5622468b3beb19a59342e24116dc0b6b06690335c17fe0601060304a6d19bc0ce7033d034dc1a7c06a40358834181a8c06a806bd0c30c1ad68d6f424f219a80cdc06a1066d96ab8b5768b120d670f56c161c318c060f92fa4ef8c1618b5628b93136425fd4166e85762d58329202fa8a012949c079e59f00fcead0d1687254cc24c9b430a45b2d0d168700edcd97f2d3ba2ffc18141089569c2386d1c3c871049d52365c0d9c06d103342336d0db40dba06e78377c0dc406d00669019b839280d7b06b78a568125e892e4623acf1c188cb39f060d030ac53220932479f23f3d1fb48f5659dc0287c13fc855a0547889bc253566ecb4982d3849d5219a119b68cd20337035ec1ade33c7079f23f3d1fb48f5642d3163c91bee86fc46fd237ed0dfc8d9706cd01b381b3e06d106cb01b801bb6071e06db037280dd006f00391037c81b7c1c9408c4824bd5ac833b8b205129b4bd5835a91ad68fcf4669019a819dc069802342223c1e7c8fda42d3163c91bee86fc46fd237ed0dfc8d9706cd01b381b3e06d106cb01b801bb6071e06e501ba00de0072206f9036f81c741c9408c4824b95ac80c97448503df9b204063807ab226ac0a94294aa79ad3d6253717e01c1ec5a483b722dd88ad6929b46b5233480d625a0f19b70fcf858906b381e7cac401fb50a660297014c0b28659512d01a3b49b3d63d7eb3ee8bff0844a386d1c3c871046cb81b380da20dba037101b42ca0567b008cc594903b32916c8e90929b45130ace41ad4957a0ed90b6b4b930b76b2ff0f062cae166f5123409722cef21cc01d3c0f870d79a4aa58cd4f9d5c4841d6acebc33ed19fc8cd2066b835a81afc4c861cee049847d784c9cb2bc599e18cd2c9a171208cd2066b82ffc25368ce7069b834681adeb0c303370127919b659a3054502acd7ab6054cafef0f9607d7d9b991e687250f74d6578b2c8599e2cd923a29498c597fb30759a8122d966b50e4cd97f0e5d12c92cd522ffd2f0c4f5cb3084f1e0a8404c42cd10916cb3381dba27544d1e0800849842210221c4f5c1a39b2c4347ab2ec598645ff84a6d1ad486b646b72334819ae0cda0347034681a56444305150f5853de484740629870e4125e85644b0513d7155324eaa5b0410010930846e046fc76b92e12a6e421128e1b470f2365c0d9c0dba037125cc82002126112dc0aae0964a11b811be3d61074d2965d53721089470da38791b2e06ce06dd01b8ac9c41a591a5c8cd20335035a80d7c4c861a0cb285258d05580533014b80a6059432ca396544b29a8f7347692d7147afc93200e4c8e5f54e2072e8233115ad17fe245b4bc30b7612e10f6b874523a690e9ca4c65389076a43d8ad7147bb41198261059302c9c115ad0ed487b145bb53b3874523a69498d4ece168e05a405a502d2c1cef64724990072669d9872eac94a35a919a4068e7abf129b2c91a2a980c2009ef488d565885d5b4d7c176ed3b5468f219a80d38eff609308c9a6b6d9640d14ee053c074f03bcc1f0e0f8e43e435b74aa400f934769225c814cc0b6e0559a34dd1a748cd2066b835a825374de6b0eb63ba143e58fe42ad10f899e34100512648c9b456522a3c0a9013e142532722419548816046543ed8585216110ae13402b1db6316b19363a60a22292626580231ec70c3f691f9ed8ca42888231c524c4cb0079f222a854b62e42046b30de8576a0dae46d7a36c91b2e0d9a06cf836dc0dcc0704070d01c781c8c06e8070301c881be61189b11958c51e5f09ff07ed23f3d1e7c8932464da2898115429261722132c05c1e437a086a2aed413ce0dae46d7a36c91b2e0d9a06cf836dc0dcc0def0382038680e3c0e46037401bc01c0c0df308c4962690ab40a8f02a401518094c8caa61eb22318172e04b6448b10fb10bcc100512648c9b45652cf198b0ec3a2449f11608099c05524413a199019954ee21936d88142ad015400a9c4587465530f59171c0c6606138cbb84992326d15948a8f02a401518094c8caa61eb22e5c186e0c7a199704f42bf91601cb0588a6603ad03c181f9ed6dd07ed23ebcb0c05862094d82a2815668d3a466b8999e9bcc35a919a5163e09308a9305531611d187c129b46b521ad91ade8cd2066b819b819ce0cfb03470346819b604f209d9813d913de898a02272253c4cce249ab06c07aa42888231c524c4cb02c140999c8ad0d379466b834681a3e0d7e027916058ac5e3daa16dc2e4129bca335c1a6c06b002e1158b9a8174fe622884a6eb032d7cb076d3605c7a9c175926108976037021b851b8c8d9706cd0367c1b5c0de606ef0235913cc43a724b9076c47a9214449bb41759770ed3cb46d7236bd18560c3606cb836680c4285e4481ea1c4818340570af9104b804b902ab8af8057ff477f21e01aa401d92259286814683a334819b40ce703470346c09e406101265a27bd1314113aadf057c6afdf0a667df757d044b9029981f5e57d82be9b5b747f1c2ead15669202469ba1a711a748d3b44d7033480cd40cd7066d035a81a3c068a06bfd3e68200212617df6846e046f567b83f323f3916e55082af983f3e185c09ae22fb050687ed354803b742b1c0ac843520c6804d00be50c3e061d81804180c57362bdea3abd0eacd5201d150bab6bd903e9c0ed88bb745bb097087cde0d6a47b3b5ce07e7410011756d6dd2bcf225b80ba005d10964a1a051a0c8cd2066b8355c0d6c129b42b3015a00ed487d645bb3d69abcdb5480af0c3b6e17568faa076d22edd16ec25c204bd035a91adcbb4503da2334819b4092f42980150809883e7c034b034ac08e85c261756d52003b502edd1ad48d6b435b235bd19a4066a066b819b80d08068e069b81b200d220d06066d95d80aec20cab0545017080cb48ab34629814b8139c04e603b4213e10a0cd73e0447822bc261011aa4b06ac7208008498464da2a980a94054c02e101da1093cd3c1065592a300cb4840a4767a314c084004d62b9f04c202620574446d721b611b2e06ce038f01c72b94411a9111e131b5ea6a261c08e95c9e193686e046e3a365c0da20e36ae530cd203644a8c848d025c814cc572cae5f0b6e06b7af9c667342ead1f4e0756ae3156dd2b8183ebeb8cc1c802313327a19369308125b31715158e055e06cb828fd0e3c0deb46552366818f40e3719270bab45dba35a90d6c8d6e46b7a334819ae0cda0337033ec0d2c0d37036081b201a0c0d2b066d82a281566854a02a65702a63424dc824c24ecc1454049e531c819693be809265eb082db831841001175684be04bf025fc10160efe43c035ac4aa40076445330a4715f288c3e061d95b8519a40ceb0348014111414854c11770ce70347013d90a88b99616e44a4826d9040045d5a2ffc181c1089470da1c391c3c8e1f43882365c1b3406ce06cf81b441b5c0dba03720373c1bd40df7071b0391c0dc40e3f037a01b40231256ae425f025f812fe13082a0d01dd1ad6209d3548e014b80ec8877845bb295a8689a19a81a3c932e09308c9a6ace83ebcad1e8a77029e029ec1d3c093707c721f211da4a9266a0d025c814cc05110799a6bcd24048f4b469ba34e9135c0cd2066b846650cd0068a04c519618200210050930d66d4237023781d5e87564b9703a29524cd41a1dc3825c814cc055e03a523a5dacf655cd1d650b6e29d2a33ed0cfc8cfe4669019a819ae0d6a06c9034e81afc3bfd455345a383b7225c814cc56286b29a2dac16dc13082b30b588cacbc55d3a8e713082a0d1588c79dc1508098853f61f523595c0c2045a20c430d7e5cc5a335c10cc7c2ea6f28cd70675034181a160d1a068f834e81afc56356b22215080988061026940621820021261150e0ab342a60127911d60b8a29e22255d19fe889e466d021980831081e09e4562f0984150681e5ebb871e7704c449970498464d21708174c866004b30a9b898415068ac328b6b07ed210051f9ebd6042af0999dac360adf1d621e7e822a14de1333d4de519ae0d060685834680d240d3a06b3035f8ac1207b443cc2ee1c0f48d5cc2ad30f5e864db57701e768f3a44f18ee1c524c8f2f455b957dd0a9455ef079921e797ea60cab06350490952fc12611566d5e507992f5f9151609ab0abc1008824c224c9154c05c202a601279129c04760253356884abc326919368ab34655832c87afc8caa4310a17222c4d5711ab9855b85eb03574d156e05c205d32172264ec10057ac0855e028883d4d0f548b72ab430a8a0559a2a4c0930854c024f22e28a503163a0a2c55ba07bd23ded7ac0bb8702af03d29ab4a3efb0f7d55a62adb01f99770e3d4a093089325eb0215780a220f536ad281ea915140ab3454b01279129c04761ea6b568825342a29ee554de14e9c88a6134d08c65cc50adf29bc21609114c79f612340b760e4a14ecc125c892f54ad0242808e820c02ab2a1d481f0e0faa43d8a3dd9a8343b87079b23d390a8404c402a5026ac13a68d1243452334819ae0681069d04b24559c19c01a24069629f42b0f855502ab80ba012c94340a1a091a0c8cd203350335c0ce00d12034b034f81aae0698035501ad8561ed3e4a7b90400424c350681f2c107842889555511be475f43a723a5d1d34854202a5026ac991af586aa9a0f3e6aa1215087d820ab347bf215287ab42aa82592d5400340b54951e748f5247bd23348098809ab89970f5e62cd07a4855501740259286814341234191a0e8cd203350335c19b40d12034701a581a7c0d57034c033581a5406aa068d95495aa220f325976a3cbd13574f721ebcbefc0f4953f945d324a5494dc100516ec097a29dfb4ef956383b4522f9a11501bee892e447d011a91b2e085338b705427d6109ca029d030480fec54d7458903faca9c80a2702d413480620c4ccc0278226a8a9f80f962a72a286814363cbe0800849844070203c110c0887022201d04a9ba8e57472d2286c0c300a0a434821a451a4c8cd20335019b81af60d6b06a9174687f7d4cf85a381690a9b054dd2a6e214301437334e9cba39ca1f2c4e5d03c003eaa69e539747efc289ca93a8b472a6503fbc1cee0feb07cb03ebc1e0d32320e4c0ede0769541e850d0286c143c0ab202aa02abc8f52130805a783fbc1fd60f96073b83c18a960258314c101db90802892e48cd013c1975808570797a1378a57c24681f9ed4a0079f35285a9521c461ead0c9b437521bb13152cc7246cb8367c0c792ff24ccf527a16d60b722a2f8fe387cb1512c1fd6545207f7951cea4b43ebe6464119826ec548e6a43b507d14340a1b23d4d46383931513114340a1b23d483b39a8aa1d9aa8e2541f450d0286c0aa80aaf23d484c20a8f8545845b754618200ab9ec94903e6905852161108d88ae6042b082782d202d283f342dac16e4541f450d0286c0aa80aaf23d484c20a8b0d4632a30a1690169534e21dd6d4550ee90e7707e7a72811acc8cd7067f123601f5e54191fb5079e43d52b786a2a492fc388c911ea835096e04b902ac8a856544c49bb0ee289bb541e859703faea24423195fcc3fbca86a8b6b2a0fa2868143647a909840c0641e9c0e5a077583d491d2e0f2f45a50b78408d884612e19541f450d0286c8f521308180c890181e5ed4296529c5c7926404dd039342868143647a909840c0641e5eade108ab8411aa0d529218f3439dea0e41da80ec934f21e0c0faf9a7913087a5b13c945b7090b80d6286b246b3233480cd40cd7034081a181aa606ac03395077854ba1a88200a1759213610b00413a36591b2e06ea06fb8eb1d20aa84f042c2217fa2d841fd8a26a0feba7cf097229bca4a345d3435a90d6c8d6e46b7a334819ae0cda0337034480d1c0696068d034ac19b6fac2a7c8274e1f2d4f968b522edea7743fca08008bab44e58211809b0043445dba20ae5144fb1913a69e68028c028bca7646e6a1ad486b646b7a334819ae066e06770341819b68faa5a6eb82e2755051104638f57186f40dae44f32d2993ab0bb782002255d8746249a11e408977a9b399e02c2241c668041dc97ceae0821fde0fafa76f046159190f06073bd3b184c5830784f7414e12b4532485d5c1d6a9d242ead1afc8cd7034501b1813ae89d64647219190bd40bee3e6b09720923515429b822dbc0a683e6a26ee137a49bf2538a231994e491e4cd379466b81ac01afc538269c013b3824c212791e4cd379466b835f8a70013b3807b0cfb467f21a0119a40cd70337035a81afd4dea093089334d050668466da33480cdc0d8a06b7cd3786c7cd37866b2daf8200a24c908d488c6023081299104e85c62e8551a329b5a2d28a264cead8f47535569b42299c7934f9a88c6885a4231a337709bd24df903b734d7169dc26b8185c12868b1f0c9a43274e8a86892345919a40cda06b54d44a9a4118d10a18050e02ab1175d1d2607906806925d50f248bff137f0f1f85a38169016960f2642870301c14ce4ddc26f4937e41fdc0eb6294401f601f9e85d6698822b1812f404bc04bb04c211dae8ee3076d2a1640dc086e154930b9101b2e0d9a0c02a36b80e040e0a298d08a110ae0057102f22afe517e4046102d0a164046b410050bac857805790476d104e925c02f604b85167c235a0fc2876e696501fc0a6148adfa4ff0401697c22058a4fe88ff2980b4bfc0b04d2897355328942b045e782eb22fcc23b685ee02f60ec410ac0e6cea4fea2a1079db4bc80b04d28927790401696da365c1b2c0e0e070d8209d0b54042c2970024a91b768dbe46cd0367c1c260dfb038b3b84823a012000f6884c402a152808200a17591b5c0dba06fb89c2917e63b1742b0014d808d8bcce07bda215857f2d18502310f538200a1261126485d6693fa2b7c4542528a02c1290810af00af2294e0209d1b2c8d9b46cf2b9111b2e06ce06cf815801b5c0dba070904f9d0dc407080497a2eec17b405aa023a0120008fc0b66425321700095c08c6024f211a9111e095742a202a183cc41759114c08ff29480476d0bdc39805d8821b490ac00d9a06d7902982eb21870177621414609ae610709d32c10ac12ac20d088d0a4669019a81ad406be06c5cd3782e40ba6862bc77d83fc03f3d0fb0076e47f1a3f69a4d40ab3693583df90a6c5270428883d5915353a2a3e8c88c6023084970674e7d56152f3a2a080285d642a0948b5102c05710453149490af0523b6922815800a7051c65493042891ed6883b047d017910a84240202f6027f879f4b3104508b9a7479f237dd1bf6856002a10365c1b3e0f6b46cb01b812d941759a476856004938a498205290a242f2236bd23b8e6020930d23107b5a1508150c0f3e424f22898486284ae674f1035447f0134023b717ce0802849868f23486915e4082746cb2b9111b2e05600513036e81e7c892f42a1015101ed6849e42571ede8200a1261a3ee52084288828981eac8f3e42a101510a30a0f6b424f23df9095c048a0413a7b7898ac10050bac8b9a1ecbab9102052882746d7211841224125546cb82fc80e080e1a02d12edbe745410050ac005380493932c05c88102947b5a1609104e8dae42a1024481b2e0f3e4382038689f988b1e8ba5040142eb34728104e8af20230947391b2e0da7070d9474d0ac03d976658135380b048bdb0bc9092e46df2367c1bf651ad0b090dae06dd040a50ac024ba1b2cae4446cb81580908c10050bac892a46dd236ed0dbc8dbe46cb836680d9c0d9f06cb0386c0da406d806fd840a5300a856028d6a15e015e405e44413a2299cc0410050bac858245ed815c40bc8882742fd0118492cc2899f7fc2dac0b6c0eb603ec1464d1694519b28cb0f1f82870301c5a70b82e09d5476982330f9a88c66f546a318850e22eba3c7d1d96879256910790a8aca2d1c0b480fee03f0a3f3da308acce7cf9166a15be515847ed210050bac8f2643b721fe014ce097a28b889ea999602e440814a16091b5e8bf3057933878200a17590abc0560028892ac05cc04d0147ab216091ed68bf305790f9f023b68f7e42f70ec40104e8d9646cb836e8125ec990125d46338e830fcf456f81db945423cfa12dc097202ac02ac82592d12f4340a341916d605b602e88334819ae31d106bd81ad830124f3809618cf1c2cfc8c2b24c3144ec66c81dba0ec40e934745a3acd1d5ca3481d2d09ca075b5128a4bac97d85a513ab492ea91f20ab00ab226fc92c982650151814769abd13c54fc442860286814360a1e055901558155e508345a38169016940c3f284d143f81e66079c47a3a395c0ee807a203d083d181e7e074a079b03ce91e76a91a268cabd8099604d2017a50b910300a8a7303cc22dac0eccd0b71747079e83f0b42f8a1de0f5b07a923d4da0f24d3862e1132c09a402f4a17220481914e7357aa1bc87f82833141e49a70c5c218ffa3f6924088dae436c2365c0d9c0e1b06eb838585d203f3e566607f82833141e49a70c5c21cd882ad814de0a6b286801fb11db4d0af1fc505d645cd0231c24088dae436c2365c0d9c0d96070d8375c1c2c50a145bb811482144858445739ecf82eb2326d0c140c16060b83f4d260e3f7a08f00c5a267a0481d191c849166752149268bc3f7c1ef687b4473903abc1fb60faa03e401e0099e80478268ba481d0a481246080285d64413ad6d513760c360e3189de8200a175919368ad202b503cdd1e9e8fab43ea23e99118e08aa26f3223591b5c8daf46cb836680dc00e060984016510cb926ca1fde07d803f0b41e198e60f56479f21db90ff00feea0cd05618f8350401fe5049842e08bcc516a627c8024f22e4c9ba4506c02d722b6a67d410010930842202108124512ce909214e6097a280fb1ea4a0b490d856d5216000e2089da036884076418c92fc388c86ea46eb2365c1b340d9606d381bc80da4384942bf02be8a0968996219304014413a26ec08c0085b48a62234d3134110f448901420c4c43ebca07087840860a1ac519a40d6a08664fc5873b81d68a016502c43c403b8da01a49755ace81fd117fe4eae63ff0f96281023c380ee0d00d24baa29cc1fcc8bff275702dcc95343f4e1e0d406e227810ed0e23243f8d425403492ea8bff2757043311ad486b646690335c0d620d0605d52c7509d193fee8f2c86008f19091a07cb13fe41e0c4fe724baa4331299a8bff275701ad919ae0d0618ea03fb80ff00fcf67e14ccd82b082aec14de0a6b27f421001175684be026003bb90ef0a7e927f5233480d2cb6ce0d020d2f3ba34fe563cb21708a66d25d50c04061e0866253359d5c30f046b521ad90b800cd2066b834380d2c0d060f3b83dad1f9e8f3e67e81228428e4126108e809521746824c91154120646d727ca86d7c3f2d16de3b5e8f4725d60fc28fef9f830b4f9a33040047f923fac9f364faa27d613ec9101e074227d422d1c0b480b4a073933a64737c10011f2c4f99440901d809f4734f21c9e07469f33073407534f99873b83e589f32876026462296814e60a6f074523a6912e40b6f267a48d8873f81d7808008bab47cb13cdd12dc096f025c025c812e60aaa0557015602592868143412341919a4066a066b8339c0cf4068e03520355c1af60676034881ad89eda8b4702d202d280ba205d027b7a15980ad00404275da2d6d0b5c8c5a08f50fee27af4df9a7ab13da11f5e0fee27af31d1a7b022b2c1f6c07dc07d521da91f4e8b4f9cbf0fee277ca1df00f100764527301dd11dfc8a730513c795820022ead16244f3927a093ce112fc097f03be03c380f10080b03b2293980f008774445d829cc144e0a0724180eeb820022ead0acc0acf020203ea960480b4f9d770c1f3cbf10cc2e154ea3278923c189e320faf279713af09d484eeb9def0b6b02db02dbc0fb04f2107f713c8c9a788a73076d216983b641fc10b4c3f5a16244ec045ff93c70169e3b6a14e60fee03fc4c5983ec03ebc9e1a8b6f278313afc0b501db29dfe8f0603ec13c201f5e31d1275e12d9963a814cb21990b6f2781876e858906b3936a2e16a14e60fee07d781fe264653a9c1e0c4ed007d793bac712007d8275f876e820022ead1934c97c5a339182127842468455382aac14be461f17550bff08663297c1ad486b646690335c1a6e06b1068313b58175485d45885229680fb04ebd4771a3f590fe0cd010fe90b6b03ec03fb8712c4a4b4539cc8c858913aac9d764ebc45b581f609d808bff276181dc01dc64c8c42b038a0853981fe01fdd319a9a851da614e607f807f74c8ca757247c856583ed80fb80faa43b521f5914e60b7325580c79952d8c9e904bbc5ae87d784331252a4b2a16de247c45c383ebca66c16d81f5e0f0622fbc79185a38169016940b4b2747a2b2c1f6c07dc07d3a3ea952340a2726580bd285c884d20268ca60150ac20a739c970fee272e13a2d14e61dba0fb1374e0b840c5605d3339f915160ab36740832399ab4362a187c10cc4f124c8f820021261093c89660559a2a1c9cd88cd2069f0355c1b140c8e4301043311adc8cda06ab02d4d223c10011aa60d6a05a984330191c8d8b4335033d80d580b5b45af2106823d4a46814e60a279a33091a05b7814d09c94877c03c403bf90f00a91a05139346599604d2017a50b9100ac2180566ae90d4824c232699a984ddc26ee937a49bf24dff4499865f89c2e8aa604b30257c0a980a9605d3232b80cb04cab466b833a81a3e0d7a06bf1389d1ad48d6b4669019a81b143d8346c38322d0c0031de175690cc269ba18851b16ce084619219a899e84cea447702eb81a1e0d2e024921139ec54126119348ab34659832bc150e0ba66655a12c019ae0d7e2704134dd1ad48cd27af7040046c5a363d0cd4066e067b01a000922ae4909250498464d212790c9c0b8a26f90ba68340a341919a40cd706bd836280d6d34de9bd61e7c06bd83628191c864666f54d348866279e86b5c34dd1a74cdd91a77040142eb22b480ad407d4479ba22a876f293a4164f4d9a9b9d06b146b32359d19a40cd7066d035a80d8c0d7f9a6f07f89a5d040044778246c72fe21aa1934864e02e10315899504cab466b834680d240d3a0358035981af40d7e04f182e999b6886000866235a91ad68cd20335036281b0e0c77624f0400424c22ead19348c8e666ea36291b168cd203350354c1a7e06ac05a982e5943500b5b425902acd105c0cb202b7221a90c428bae0423477e8200232699afa064e02e10315899568c8e666ea335c1b148d8b43580359819a4066a05d32354c0d580b5305cb286a016b68b5e4243020b808f03ec84423086a861f043311ad48d6b46b73339919a4066a066d033ec0d2c0d5706c501b200d300d2b06ab1358c0a2805c2062b1323d154c0b5324b2127a05af4316808f00c8b4248a1490d72c60150db086ce070b2e90a4df21a882ac04b250d028d0646690335c1af60d8a035b03bec0fa534de0bac85fa9a87067043392339919a40cd7066d035a81afc0d8e9a6f0bf310b733c01c1706a14987891f20c2005c299494c8c45a381690169534ba8b85334e5e3c90cc064722ead1934862a032b02edd17d618869a4890d856d6038790d9c06e29a4d0ab3428104f6851384c222e14289c10fc0fcf668c8fda83752375d1b2e06ce06cb01b800db12a220802ccc10bad0400424c2316899e80c8b6655a1245124c8d8a46c5a335c084404860669019a81a0c4cfa424f2349c1a5c041605434a8e85b9cab182eb215e015e405e4667604a1070dc1001081486684669019c019f677de19f686804669019b81ad40d8f08660315d6a04100599d0175a1b14a7461b17057102b8115386b521ad91ade8cd2066b819b819f60d06066da42696a0332ad1b148d8f466b833480cdc0d06033401a01213410050bac887e2666b325c99823cea99863cee49889308437021b891b2e06ce03750366c1c3c72ba2f4a17a02e4d2f4a17220a550997484f042b8815c08e7410050bacaf4a17220a55013c4ccb00583215e015e452de1bf4a8594367012f00db0f33a0d6c06c608662d40990b0c84d5a809b500d910a87023c014c418bc09266649865a89210c938387238791b3406ce0723838fe2c745e942f40165663e0cc918f308d9285eb056e846d22318b95c31580b84196a222c149a94184a4125ed22c4898208b6b2633131f90eb4266945b78e241618626711fe50c1f2634b31d15cf6075a03b72c30c144e28170ee78fda83b722dbc7f9417590dd486ec46cb8367c1c360e3a02f22319d4d3c999c3b743ac916dc3a2a1234087f262ca96c498bc86110e4c8289e62643cf90a2433c90497244f25d64acc89886cc4b060f9304521988d6a435b22e1c19a40cd703520351a31b4c7787ed41d68359c86b146b32334819ae0d6a035719359c170cf00350a47694df5930450eb40c1f0623a35ed0d7c8d7e4360233480cd40cd7033701a180d440d86069f835281b2406c6067982c388c6e0400424c22ead482a840a421102118084208ce444b012797ab6096745cd81728162e8ade45d7018a80cb48aab05438fb20ba3d2a587f54e07d0eb44bf805d5a2e1c183e170d05d529b2c393206b14359233480cd406a206b503528161c0bb745e70b17838f038e819548632534f12ca4358a1ac91aceb6d30669019a819b406a206b5019d01a940d9206bf92f95170e0c1f0d762c41c58742ead170e0c1f136582edd179c05e60b882163964260a8b1137075a25640e24096c88b2e1c1e92d9916d6266925ca0289c0edccba525e3a72514b622e8907a3b2bf43cf4accd1f9eae6119e4824b996980f3e65d621ba91bac86ec4c54a365c1b340d9f037d038c81c7429a765d811dbd0ae00cab18df040142eb210b017f42bde080289e2427822658132e08570c958827a55812de81e7ccb9f0583a2b7c7e7c175997308d9706dd01ba8762e85fe09e10d96070d8e0d920904e5208008498496312d812586a41f46bda1af90d808cd20335019b81a2e0d6a068f033cc96f88892020b02339116c045a02790937824f44f5528045dbe080285d64563072510dc086e143712b5b871628d9706cd01b380dd40dd306cd83878395c04f0442d017f8272525f563ac4b0e96b6cb44043f0c61c1264c7485dbd224f8129d1c1e92fa8b6b03b7221fc96980f3e47ed23f3d0a2405a60585216110ae005780579152286fba1bf91b2e06d106cb0386c1bb438391e7d241f5c1084b1827ae042e257e32bf49676ad3b0edd076e658ea4b0d1af686be4360233480cd4066e06758347819e64b2a6595a14c896132a72954ef542953c8df746fda365c1b3e0d960370036f83928295a12b401ef97aba3daa96284a9e43d5237dd0dfc8d970368836581c372bca95389c94437021b891b2e06ce0375037dc1b360e1e0e574a4a85630725112ee06e043712365c0d9c06ea06fb8366c1c3c2e4668cd05b68f274af152c181db9258686be4335036481fe4a5b12546257c86ed1caea56e12b650930cab407e721fb11fd4ca9842d3097084b620542255e117cd0f7c84740e3c22a580a94049e656d4ac496a5a918169ed2b581db6877265244a55824c32ad0955c0fce43f623fa99530a5c212d88150895780ab343df22a589f4d2a2d1234087f254aca9b82250255d0d088d0a4669019a819d60cef683f34490f6e0a9ac125c9189024512aa9156f279e7aca0fd747f1290811beea2da67134a9843d52296c8f441efa5adc04f044dfada48200212611266054402250d07d156688ce4280c9f687e72c4703f64ce26526cb4ee507c25e9eb1c8f55c1843da94b843faa7aca3fca952490cc42db249992c18289c12f43d631f9f0a3759f7851c82e14a89a53032a1c3b743179909c4c21eb04918c16dc45f718618126110fc0a27253624e710d628cd2034081a881a9c0d6a024f2161817262529128c11ea426104a6e07eba93c43d743f3d620c3cfa273886b14359233480cd40d6a06c903f3d1fb485a8125c0928879f4645e52f42dbe52d5283d16d6076e544b214d0219886b6466b8341988dc1db148403b6a1bee86fe46cb81b441b2ce0e294900fcf52100fda98ff8edb87a9a90807a9437dd1bf68d9706cf81c781c7411897b43049844b7025bc0970097205570156010fc4a2743ad012791a0c8cd7035b043300edcca2b52c18289c63bc0fda460f9e1092c183f3d144ef58e18be14720eb40498424f317602cfc8681468324b1819a40cd70513835ec1b1406b60623a4fcc5a4a4a0e6509092d44a4e94928bea32e545b58f62c7f1c1db18f2a1d9a17fe0c12086c2b6b01c368e1e46cb81b381b7406e224f9127d593f68972074511760523a1db293ee8e8a429a02dbe3044e2403b751e6494c41dc91d8c097271211c9407f9327b516d647a35a77092f64f48accc8f463f8e08fca5b211de21aa0b4c49e042bc031ec137e058449419c9f8200a48dc5b4888274370215c4942439590e888e4e473b225e8144e087b1acc900da4e821189111c1005126484600231012999390899608b4c99a9ad80aa7d141e0a0e02772375d492486ce0333037c9111433486af410050bac84c10261026180f0c0eea477fa1dd90f0288c77d090c9b43ed03edc1f7407d447a7a3ead930cbd5c461b889dc6d74231c1264ade116f10234d094c8452054f926690dd4a49246cb830ddadac1005388c9c6246058303c0e20b1024368826ed2c0421ec793411f9db7425c825928e8b4683229d819ae06b6169284fcdad4c10050bac8ad302b501f511e6e8f4f47d5a287e3b74e2424bd4e2406eecddde6b883777476b03b281d16dd760a180a1a050d814381564055402ab02abc0fc28c9a64b0235a919a406b106c502ea9195c323a0800890e024922118293517f091408d8a46c5a1b191b1e8cd203350335c0cdc066803440349c1a5e0d770687834b81acc0d7e034002ea90ba885c002e4125181e0f24fe085c2668421f07d2c10fc0f1a03952f388793324041f2e0f9603ec03cf90ff0075a249011fc8170e49304725039ec1cff1e7a0bac8c9b4bd403ad892524921430533b684992326d16fe07f243f723f49169e0adf76f347951f9f055c055f025d80978491a248b0f568220839281cf60e7f8f8317a805c383ad80e780c9b6487a19523e0424c91936ae8923e0a5cb12e560b7f03f921fb90b500adf0593a231c4320235a0ac20562055b029cc14de0a6b246c03e5c91e0c8f543e712300799c2ead19348658031022fae475d234c1756c8a12472a2eb81cee17a8064d219380cb00c320c410bab45dbb23851cef237e1ebc8a2a5b69049845d5a326927d6865802580cc3c310410010930846e046f012447454100109308bab464d229e80e600e9e07afa3dcd1da48a4e4527a2438081489b7447702eb814669e77124d0c9a431c032f8193e0bab42eb2326919368cab05c3819600c408c2b05f5830c9914685a80455048191b5c8daf46cb836681c0c48a443050305c26541dc20fec8b761cde07562f510cae1935093245d5a326d0c8c8c8e431c0314c90f48a7e053f83bdc1f140f9a07cf83c6d0f4c879a443f1222514de0a6b03d82c75c3dd42ead90bc07b0431602edd18e407ba44dd029590dec8dee46cb836680dd4070e8f25040142eb3217d098204c204c30394c0e900786077523b9d0eec887e2432013b90dd48dd646cb836687da886f00547aa9f85d5a29bc14d60eef58eb8ef2875b48559305a13281bd48deb46cb836681c360dd6086c1287879321fd80bac8c9b641ba31480e840e8603b001f381e8c8f5b443f0315c0f708a6f0265015180a3c8dea46f5a365c1b3406e006d784c202408120603f831dec7eb41f608fb647f224029206810fd20aa0da0f4b62408a4bf480ea18200c0c09da23030f962410a395d8f2a0e6f431502ead176e8beb2d2f0bab640f018a85dbc2ead17d6169723cec7ad8200a17591936860a030601e851fcc87ac443f120190994054613e8813f11bbe86f046cb836681b2c0dd621bb0c571edd0a6f053591fd48ffa47fa45d5a3d7d63ae3dce1756872e58eb8e5fa3d6a2ead17d60bb743160f6b85d5a3a6963ae1d3a0802893244450222c088c074003962396d10fc08d346d7236bd1b2e0d9a03790386c0de010d80c53a2ad815760a12427609f78200a24c90ab80abe02b091f090882088b02230392c0e640740072da21f88f5a8bab461582fac0a148bb746f3218b01b3425bc438710d8a3e047af9744930882eb2326d182c060c03d0a1eb110fc1308437021b852f268d9706cd0377c1bcc101244ed0a13843f11ea498443269195c06560b728620837021b895d120d9703670ba00797c3fae3d0cd124d5e51e5915640e778f3747951cdf074a63ca875687cb01d6a3b941001082c082a13d70f968f29291d3019075a073bc791886c1abc862b01708677a8baa4557c77c85d5a1708175486b14359233480cd40d5306b501ab01b240b5305dba90f524c4281c61948cc0647485ec6b344b2963ac06b146b32334819ae0d6a03630c770b9dc25bc097005588beb0c12160f08c705a70f9c1f7fc3a690a84f5868eca891a8ea9093243ad474ca3a421d69c48410b810fc26731d251a8319fd08db074703a7c1d4c075c03af01d801d8c8eaa43a531530757d1d3d12648e4b02500e631dc7c1d681264b98c1dc7a24fc0fb00f078ae90ed7472703a281d160eca076b0e631eacc100109308f264533919948dba4726422081108110e0e4a039401cc40e680e7b039d21c991cde8736632a22b7c0d7ca2a10335119201cae8d1e7abd470649e10e084258c0ba74200212618c900a8a05c50311d15668d7e466b880050ce4042e238881279100c080a086904984499224e8095c46775dc7a24fc094004a10251025dde774126117568c9a63380e6308ceebb8f44a7119511af686be46bf235fd19a4066a066b833680c9c4648033401a041a4e0d86068781a280d8c0d3b06b381279174e8cae06598726115668a96051505d1d3dea0bae05f7079a0f32c126117568c9a45cd91ad4188e8c46465f91b080c2046701cc6119dd771e894e065901958183646504669034dc1b140ab346452259817d623a0093d0441072501ca00e620734073d81ce90e4c8e6f439b22b7c454206101caf0d7b435f235f91afe8cd203350335c19b406680693834bc1abc0d6a06c30343c0d700672034501b181a760e77024c22ead1934c684449d0172812cc2d374559ac9a4195e0cb20545014501914c68d0f32a2edd17dc79a208008bab45d705d1d7d8c89af04e5810d1105c2f5e0800b02845c9119ed100c080a2338210d015149d3638b4b98c04a70ee3c1dae8e4e074583b4c1dbe0eca076b45c9846d8392c1d1c0e9f075301d700eac8eb2475523a2954841d2a8cb0c655424c224ec8bf68cee4679a33480cdc0d5e06b501b0027eca46e8caac5fb49d6465483ad4653a3240c47969ba83784d824eaa17568d5e06b502edd27e60beb10d40861864542ead19348658032b0306c174e86b146b32359d19a40cd7066d035a80d8c0d7f05dba46e86454ba30e42c2c3835d853628c648c071e4d040045d5a32698bf84608455382aac0a680a5f0533814c80e540e920765b17186b8893c205d5291a119a40d17034803618258686be46bf219a819ae0d0f068f01b180c9c0cae032c091e80c8884f2063ba27bd22388bae020c0992864d318001754a183064d235a8195c12b5491106b146b3a334819b4cf2e193c326a08008498422102218467492648664f5384eb41261426e127a0802892f49e6a36e91b7c857106cb8367c1b2c0dfb0413a2bc82c242dcc6712092f49e6a16111b748d9706cb0386c080285d64573015c8104e8af30bc945d525930a1b0287078a8340a33481af6fbfa08028c9b45cd0209d74d88461057901681198e173265088b6b7aa305780b090b4a48f90dae06f509bb086a410051264a91a086c21f991c368e1e43882365c0d9c06d106d701b880da0046c446d21184118c467a0802916b0bad0b7319c4824bd63cc90db1b75098b060f0274d0c42850009ed13aa5a713ee017570bab4617028180a040bb744c5813d92420274e0a9409ab22c7a33481a4e0d2f028a0fb190d148cd7069d3bfd869bbbfd864da32ac0c200caa4310a31e81856332e126484a65f5aa2a7c184e7bda19368a8f056521538153c09e706552309c944414808ae28b4a1c480e6308ae63d590fc30b6b19e72460a2b501f858ada85a41fb538901cc60916dea8c2cb88a943f3e080285d64236236b90db08d970367037481bb606f2070d838cc0e3c0dfa038e027981424850a48448462483da84e2042d030dc0bc88c7f0583217c0649c10f816ecb1020bac8c9b45a71138d189c0c4f031402efc1f94c37a227c213d01154450f0771b111c66d48b761218a43517cf228e046d7a1b610fe88d9706cd01b380de406e8037801b780e38339f04972192915740abf04fba27f913ce8c1a0463914491856062146bda35fd19a40cda069d8c9a5154c0a9609f583178bfcc1005142c8857406904985c4830818864c84ae049982a58090c449e049924351576a0daf425323668151e06f0070990cd0553ec32944c382db9fd543d1913cc04c41f3e110611eb68a93046390e191b5c8d97037902849135409d346892344d19a4066a068b8347a221d117d7120c2062254113280f38c2a60262015087cf841214b4201ea1129c08eb21c330ad51b5c93b346cb819a1221e8cd204d5034484e9d12f821a8ab1c60caa4ecd0cd08cd646690335c0d1c0d1a22218f3e821707795561ec1950368234491a268d164368833480cd40cda0388019a01a2e0d1e067f8422488861c86219324e103cf4126109e808aa2193212b812660a96024311225892c842e0ef2aac3d817a8d9644578365c1b5c833a1264a926086a2e6c4576a108906d7a12991b340a8f037401bc086690e8a1264c477421704351576a0dae46d7a36c9094c8d9706cd0367c151e0ddb038f037280dd006f088c52b0f605ea1a29115e0cd710672a96c1a740dae46d7a36c915668d9706cd0367c0a8206e006ed81c781b9406e80391037cc23130faa887e842e1587a34491a268cd203350345c1a3c44432220b111c1daea5e64437010e81b2c8d9b46cb81b381b5c0dcf06ef81bb973d47795087c0d9648bf439d82620f9f1dc441d99087c1e72524c10d45722036b91b5e86d846d92365c1b3406ce06cf836dc0dc006e606e90376c0de40704070d01c781c8c0db606e501ba00de00e06039101b781bf40df308c490ff413cc4416056522a4c88300766571e879c82a10fb04e3c417590ab4440f48448ac557ac443ab0ecd0401464da3b5d0f38be7c03d425a1083da850a5375a2058186e08570655224b909288a9202dd048484992326d115443d6076bb0fa90ab405480547832a9094c88c605cb87bac87d82179461ba0348619818f1adec2b29678c8a9304c390f880f5089ab095e32698200a24c919368a9f02a80129919548b8e0613832ed12b6863166e90932464da2e68211233935eb110f14094c8a8f05652cf19874489f304f3a231c0a1005506b8705d6464da2318876c855a02a4032a9172e04b6448ba2bc8160c85a242b8030cc2f242b2987448a9f13cf056002b102ad815760a720537029d887081dba7cf80ece4b8a107b50a148af2061b07b40583420a844f410050bac89fb44fba3099fcfc3b5d0b50438d03b32481973188438043b877950b480d96476d2365c86f40dcf06efae7a82620f9f01d9cc386076d21690771c4b0e2052be8b5ce1389045a38169016940fee214da3f69861c8f7e61b98f6b86eda1bb91b2e06ce06d70366c3bca40a6840c435d04f32376d0ddc8d970367036b81b3643650ef2840a42408406b1e750f376058a13107cf841214902223ac085d0a060802849842eb213d0864c84ae049982a58090c43344569015a81f74081e02f001f5111544345046ba23695ce008af021710bb07a7c24c919368dae46d7a365c1b3406e006ed81c781c0c04a644f3a2c9d118e0b8e101a230dc65550cc87e7c10e15fcd0cb82052a60c16ae1de5a175a4ecd0cd08cd2069bb26a83fa2a36c16e4fa320930849e447582a18862a42b5426302638248209d646892344d19a4066a09f5819d01a14a9562766886603342334819ce0684044f42f7824c23f281f7c8f6643de23e98840c42a6427a022a885ec93b34433019a119a40ce70342034dc113c326a024f223ac150c0b8a12af04986168a2538093c8a96024310bac11ae88af0b42302f5f87c36b91b2e0ddb04f3a27fc85aa09d7468921a291a2cc0bd46690335c19b40ceb0697834e819fe045e4559a247d135e992a098c098e092082a1c90141261126485d6464dafbe085548dae46cb81b801bb60e1b038f0129913ce84ae024f223ac150c42b544c3827f9184c0c2702f2232a9186c0b97031e22dd84eba344d0d148d1643350335c19b40d2e069d033fc4db428ce126488d753060231888a427990f388ddb42620f9f082428d970475836b88502842e2053413e212f83f281f7c8fbf47b321ef11f4c427c03ce213107cf8412143d4223ac8502842e09d9a40a50cd08dae46690365c1a243ed444d5291c82002275d7d128d1260e98d168200a175911543efd5f7c027ed17be0c272136a20dc54a889a7423081ba15a42833a12648c9b4814aaed41b5c84a646cb823180de4071e2047832a90f508c370a1541e3427a03f690bacc256611981ee00f6442521ecf05d647bb81f081ef488aa1f7eafbe013f68c1a05ef9091d0870087720078f9f55fcc24c90baca85915da8a498564cbeff4253242240bc88b6b06d7223180af02de746cb82c1918560704058f85a18200a175983fc28592103108a515a40ad302c121920583412611264abb50253212b8118c408f024f211b111d60a8606d72365c1b2c0dd2070d905a116d6420d49d9a21980cd08cd2067381a10113c095745c3168587e7a24997dfa8cff44c3833681a2c275e0d028d0646690335c1a240cd60cb0a4ecd587410050870087720f60afe5104e88c606cb21b311b2e0d9a06d70374c1bcc20ce20f69023c7a95065d375c24c90bac85de03ea2fbf5134ec00f06e7afbd5067410018326842e021c021dc83988f3743d923ddd7e3cbe7c2090a34491a2cbe8944758334819b408970334033fc0814890e123f0401424c2afe5104e84ae06cb21b311b2e0d9a06d70374c1bcc419e5f8f234491a26868a468b233480cd40cd7066d01a041a140d2e069d033fc093ca63902a202acd834c07b447bda131011d60a334523091f84631066011ae888f04aba23ac1ebcbdca0f490f3243cc23ced118c419820478f2f986621429186c271e16d63f201e7d040142eb30549830e8ad2056983ead1e6e87b2542c8f9f082bc160a82fc418020b0b04841e748f4620988f3b85b58fcd479f43cf90a883dca20af105c00fcc87f007a9aac7011b4846c44530118808c0afe650b2416b46cb836b82052dcb61b2c0dd2070d81fe05802ab1502bc02bc81ea489c77de107b807b3b04c43da42dac7e4093b343342335919a40cd703470346809e406100e188f6b87bb81f081ebc8f7b47bd23cc950b2292617220131021122b1549b602dac0f7cbedb1f7d8a4711e9489aa7de10932449f025387f6a407a204bb02b881ee413007bb81f081ef68f7a558e1029a083023691b5c86d846cb81b381b2c0e1b06fd1048982420f37079d23d1958ac1eca084410010a8404c41f3e104487e3cbe8946892344d817a8cd20335033ac0ce8114708bd13b34433019a119ac8cd2066b8339c0d1c0d1a0227129c83dc0ac547b3c100508a8045107eb03ce91ece87e643ea0f9f01ea488c709022b0bd1b5c8af2278b042e021c103b9111e0454079d23de91ecebe7c7d1340e407d583ded1e769de55f8f23659817a8d970457ac30824c3033c1eee0f5e4799277950a843f1e46cb234490d148d9706690335c1b5c0681069d0b9c0093c8ab342a60f4a82eb303111b5c8d9706cb037480de41de542f0102c5138efa3611aeae700457902f47e3c09d644d58f2f824c234491a2c8cd2066d01a040d0c0cff024f30045090c05ce09250f3743d92f9f07a7c10050bac88a7154fafd051bbe8de342170365c0da20d9607038779515a4056a07d5a1f51164ebf0802e3027591f5ca6677db70fca07df23efd1ecc87bc47d301150811c8a877b9505d6464da1ea12d082e7046d7236bd1b2e0d9a03790386c0e3c07220285230d8186e05e44655218c4171ca7ae080289872025901d01f7cbf800f39406020350f33808d88f3a47bd23d9d0fcc88c71f3e0f5282eb236bd0db08d9a036701ba01bf404d2460702f8c585410050930842e041b8275d09a28d1243452373d19a40cd706cb81a041a740d96024f277951e6e87b247bba2a58e3c41261114e3ff36010900ed085c09d746892345919a40cda0340833fc093c849242583d968200a175911b48dae46d7a1b611b2e0d9a03670386c0dd006f00709837e825108bdf04d3a20681076083e0585242250f70a14103e12fea83fa41738800c8401424c210b8106e09d74689233480d020686024f3003c11ae88af07bf22a58090c259e0bac8dae46d7a365c1b340d960374077950bbc269e080285d6446d236b91b5e86d846cb836680d9c0e1b037401bc01bf4128845ef8269d1034083e1e920b0a82eb23f281f7c8fbf47b321ef11f4c3fd145b701f810b8c3fdd046d236bd1b340dca037401bc012b69288424082f7c4d3c10050bac8837152a21184419caa5b06d7a4a211b340bdf037409a78200210057f5407e042e30fef9085c083704ebaa9511a248d1642100334819b40668067f8102911dc249a11b48daf46cd037280dd03da044ada1720673ef95a16d606481fb62261c7f080f3e44538fe841ecc87bc56a0a12617db604780cb0ab8580cd0849e466901218afdc3f697f38b506134e85e4441f2df98200a17597db609d74217023691b5c8daf436c2365c1b3406ce070d81ba00de00dfa094422f7c134e881a041f02c190af007f80bc90401427a0fcd41f7c8fbf47b321ef108a83e7c03d425a105ce08dae46d7a365c1b340dd2037901ba07d1a850a4268a30d8102c271e09308fda5f9fa26a87eba3f5e5f9a83d990f7884c409602a471152c242b1a253f517ea7040144538aa7d22ca3f4146efab9c010a40d9706e909c683ce22dc83cf412617db609d6421704ecd0cd08cd646690335c19f60d06024f2fd041e64879842432e9184538459446d4fc6d7e6a0fbe47b321ef108a83e7c03d42fa355480b9c209308b721f9024ecd0cd08cd643362334819ae0cda067d81a581a6e0d060695812797e46bd6d1ed70f6a43df22a59f524fc797db6b50613ac89d742622aaa87e7a11505a82bedb1f8701e710f7889f748b28a96d11b4bef32d0909ab13ad3f0b046d2459479f410b813ac8f3e44fba45941bbeae7006cb836583bca8f4f44d58f7785a7120585a5170a9f7c3e8e84d5bed285b70b7bc7db6fbc612648ddf552da365c118c72861356042e13ad0a8a7ddb05111f6a245f8902410017dce13b30cb0a275913147a9617568668466da33480cdc06c806b7817080c200621432d230b8d8a434491a2c8cd2066d019a00d020cff5bd109324370118b8340a1a091a0c8cd203350335c1a240698069501451f634349c1a5eb9f2080089d64f34014990844e69a1a6e869c469d233480cd40cd703340345c1a4e0d1e069701a29f58424c9193686e0038f08cfc25341001098809d34f300275d0814882b04150f58513d68a2a44d584f2820023269098805420559a34dd0d388d3a4669019a819ae0668068f034b80d1409d74f30010291056082a028e2195827c422a84fbc231d375c17185b3410b8111e04c402a10275d1a2492a01a2709324455098311b5c916546cb824f8887c23190674152813564b02158ef5be12f40a76021f0e9a1d76c4a6d14cc2f4646b7a48e89d9cedd02d0c25e814ec235a4e4325e699e805d482870f2686d724539edecf6b510ee1de546cb236790da0ae7b46cb8367c0da20a72036d037dc1c2407080388016a9eda417597c2a856002b081588156c0abb05390a49821a88dae46d7a1b611b2e0d9a036701b800df40704070701c781b6c0e13039101c700b543e305f1c2f86017f4324a080285d642f222bd918ce05741ef0a2059302424c90bac8c9b5f118179118ce26d21ef0a3249195485c6033109e78253417591936be18064922fd80c780b3f46552a98917160b1f16cd0c9b43190323d894c175919369c861ee422b18158e0ab70288828980f50879c5eeaa38d91c6e871c46cb836680d9c06e00382038381c36071e07230384c0db005aa1ef00f7840bc8bdeb1ef882d990c640caa431e39798200a2ba8104e84610235216402d0410050bac8bfa02bd02fdc104ea2dd466582ba80c649b560ae8635a0802893242e301299118c046a5368a22980b220827421605a082eb2326d0c988c974635018c818ce0f6642a10f72848741ef21356054a240505d654930f6f42052a4b642b201b811b8e8d970368838d8f59417591b5c86d846d9a365c0d9c06d1038f01c70f59c175915be279c42bc0179118ce260431ad390446fba37ed1b2e0d9f037001c781c74130808c48e42d0ac03d6e0c99049844a7011500b8c3d8d44ada2a5808e82e16093d39aa76e704985ec6a257c093c8d06570b2335c12360cd6531f3d7256d93d7e98ff8f26866981a300d2813b30279028a813deb6d2193486b106c502e99195cb50219348d3a06b326208200219e819f60d370249212451566882b0543847c864d234dc0d6298822fc2324a0c64c7f208f005421eb0a4d94248c16b916b6847406299c3b82dd096c4f74c16a09ba44224c06c1310519ca430200c1840151427be0a9471e2169c480e09308966288f09325eaa0f54509443b861dbf093242508ee18769cf52c3b74126177fc127a625410020a880b8612af093244bd0ee15127c094e1e770f48c1fdc35c45e9d2158014e60a761e8d2f3d91e8cab481fad39cf1e960accd08fc092f46dd21b791b2e06ce06cb01b800db00f3e45133849879f22898114e1376446d236b91b2e0e1b03fc108985890f45916ac33ce47f70e72d566687f816200f3e82b0029cc14ec0fff79ed3cf91ce78e72d7a1a87a145130229c11b4a2d05a413d015e8122898114e2c40446d21fd10db0847e036701b78497c3d199cc4f3fd144c3cfa21023cf143fc03cf921da2bb5709305600539829d9e79cf3d0673a3f3e162439cb5ce7891f15666abe41e7d0498427a04dcc258c13d7024f2e0841e0e3bc61e59a2d58772c0fee03f0a10050bac861c1e66a2b480ad405de1cdf01f5178428454037e236681c0c0e2f02ca22c9d171c30aa08a85c861f9e845402d401fe0798c12c35599b3e38200aed145638092f4497211a911f408530413a36590da08d970368837dc0e20108902c2241c42f8aa3aa0fc2bc1145890e1680c22107346bda1af919a4066a035103528161c3c5947f1a11f8125e8dba46dda1b791b7c8dbf46cb836680d9c0d9f0368836581c1c0e1b036901ba01c2606d806fd81c581c763c211e368e5f1790a3c88086c3c7a849921759784e326e0bac8c9b430e02b1c144e3c7a46270313c17760bbf03250c13918383c9914ce3c7545a7a9028200210055a70ae8c0205216a808403a39104f05d6464da18700bc20c16060b82ee8177c0fde45a78e9b108a20ae6046d220fd16148a2709452304d0b5490260bac8c9b5e2021788182c0c1707ef23f99169e047e0497a36e91b7686de46cb836680d9c0d961d3621b480db004511e0d82369144e3caa126485d6464dae5f11fc6847e0497a36e91b7686de46df2365c1b3406ce06cf836581c3606d2070981b601bf63c211e0e2289c21b08c4e03140e7350b688b4f04ad08da8200a175915a40ad31cdf05828793210010802ad385746010297316842004c38209d08a2aaae1fdc3bfc07e7a11500b503be503fa03eb877fc07aa4288823693eaa9ec7158e0ce9d1fd484600fa339a382a602a28559cefa41f9c87d407eb011f85670092f47eba36e90a640a67052f8365c1ece879047bd2386c144e10d85d0b045402d40ef5477c0847e02e307d55125e855e2e7d07f407d703fa90a640a67052f83da90f2487be45138a475742cef280fe80fae158e0ed1411b4892f4513823ec0f2485301ed5047e02e305d050abc7d5614b40560055d829cc14ec0538029b0eeec0f788f6642a11c3a9dd9216a008a83b55446d2e68d1b5e847e02e324d29dd703de91eceb99f76ab385a0308841cd1af686be4669019a81a4e06a206a502c381e4c8400569c2ba300814b98b5cc182118131634fd47af21450152c457270b406110839a1704679c8d7b5cdd06be8783bb8686bda1af919a4066a068b8347809e4c40e0a2248120e780eb676f50adf138522da921b08c1a0baca99508c48161120e22341192f07f676e10a260903222a81b5e97ad164f117e0e090401520304f182c24edb03f0c19782e6412281226afe60fb00c9b44bd0e73c74e08b1207f70ed2114b40a73053b014e00a6c3b581ae22ed6556668ca715210f4687cbb39d9daaa3dad733e3dfa69fa8f2e47c321508098839154308026ac188e911c46bda13c919a4345e75dc07f807cbbb3e86dd236f91b2e0d9f06cb0386c1bf6ac560802893242eb2ec30761c8adf19c489c290b04a96c05f98ce7523b6937302f7017b076203b1746dd236ed0dbc8d9706cd01b381b2c06e00373037f81c0c06d80413a129921408588042b010b0156e0b264bb404b68200a24b92728842c036622bdd1b3437da114c08ff20672b331a478fda82002ac7075e23af7420a0229808d488da44578289c0a22339d49eb810291fb48f2647ab2b4e125868618042393e88200a24c927c23aca0413a43dd58acace14040b394474907f875c50401456f8ce240b048af209ca2209d1b7688ff06cd0384c5b543e5c0802ba7b19cea4b18756eab1c14d08eb1027c23aca0413a2bc80b08a9954844a386d1c3c8d97036701b681b7406e212b4048486cb2a6e41b2e06da06dd01210497c24c9114c0571023522318094c86e043712365c0d9c0df7070f042245854175966f08adf19c4890810b04857805790476d73e68bda056382adc0abc3aa744533a7a8200a126112648c9b4413aafe51b2c86cc46cda3679095c08c606cb836680d9c0d9f024f236b81b740e12039081c681c8e0e3f03840151008d4892e4497a9b480b54088f04b50244c08e80caa45b3231f80b800ccb44aba30ac1a149119188d291d712305d659c4823fc484085824497aa5b00af0103242f711db87e7ae16873968fee74d3040146cb01c10989c1fe1d32c365921028d9754e70f970200a24c9746c8a5a02b002ad814e60a76029c014d850b2247c5599a3c991ed68f7e569c2e5ec1e7cabe44463011b11b5c8daf436c2365c1b3406ce06cb0369c1bfc070407070386c1c260e2b0587816a87472226d4413a25a815e4e72611fe0ae611830b6a9d038e89852de8a270513014441fe48f26479f23d594b842d3847b5a14c0722a89ae723104015d0ca205815e4046107f92b1002112ac2e070da11a91b2e0daa115d0401449923fc9532a9089470da38790e208d97036701b441b5c06e2036801299104e88c6020e046a8499219007320247c5cc7aaccd52d8338907932b4e173c239f3451303cf9724484ae15fca129911fe13140dc1040142eb244ec21020827447f82b98125e858246dd236ed0af00d9706cd017911c1c0e1305ed20ec82002175908400af202308e6990b04882a0417015c872dc91db4308817e81e7c92594513024495d7c16a0169ee72e1facb85a0fe10fcf59e0280582002108008c213115cd32216d1856041604d5031192584274e0b500b4f03ea2e1687d5c33480cd406a206a50364815140b0e357f08a6147c88da86fba37e91b2e06ce06cb01b800db0e1260b50057104530cdec46d41001081491410869328442db01ef91ed486104679093246fba37e91bf693e146cb81b381b3e13d0037001b601b7c046a49b784a682db33ce85890cf0070b4e5da72f0cf7e08008d7b46bf2334819ae06680345240386cd0e2a820024f5c52dae45672fc175a0842259e0bdc0bdb107f39760fc33915426c391886198ccb82170b4e1297ce36872e4842e169c2668878381cf0720607f872d70c4751fd253e86bdc10011756b946076b03b2d7140ad384513014440ecc8ece49eb841cd0c22392242a6035ed0d7c8cd2033501a400d440d6a06a503648161c2e8c020521084108c050645c3830b8162e8a8a05dba2f4c32d41005126485d644bd03ad8724a8ad2056982b581f568fae4583a2d3c1bee86fc46fda365c1b340d9f03700384c1b7c392942b002898125e8f37423f06221c91424c92144a859425612919c8483f8d7216a016093092c60839a1844093c8d7b42e20226819a42a7747f72a76026207981c89ca9d80988274e080090734308813100a841232435f220a894841005169ec9ea0ac00eb607f1ace24500a8b4f63cd0401449921d441f140f9f02508251c1da68f9243e5225e8169e31e646fba1bf11bf48dfb46cb836680d9c0d9f06cb036dc1b5606d806df0e3850ac00a260497a23fc104e88ae0230846a8200a9018104e90a50858224a90a6c1232080294a81c64239980ea20ef707c503e7c1da68f9243e5229cc144e097a05a789018216013c663cd040142eb2e2c909820e5303a403b290f028a730513825e8169e128743752375d0dd88d9703670367c0dc006d806df107a839e38a1837021b892f400d9703670373c0dd40df706cd8387813c484f04583aa5c40ae40ae609a90a2771390401474583b6963d63b6e0fb0076e4539825e81d6c296f500b05d645e301d881dc687f04513b1de848d0e08116d60b6f05b70e0c9139407f804992326d70b2b85a07f70e10c70fa85be073f09b602966c4e60fc2b866473301d441f140f8f43e8a1f290a740c120513821f84e148df7437f2365c0da20d96070d83768706c1cae1c23079a9c2e8acb51d8e074403ef03f5d523a0a27043f31ec86090645c63fe999e1624711e0fec0fee078383fc90a74073c07cb8c3640fc287d80a5983ad84cce8fda4e430289d40bc24c911b4a8f52b6907a64961a72458aac1df91e2687824c6d03048144ec7ee0cd08cdb4669019b9a26c1449c1b4386c1bb4040142eb213c14f96278a705a3c9a08a011a219ce0cee68051a4e0cd1319a45330c9a162ec8cd2066b8336d0d620d7b068301ac00cdc9ada26e434ee703cb3c0259533cc1bdea4dcc258c0baa42ea217001fdc37c01be1227281d6c0a271c0429b6070123801460901f441e2607de6fc129081cdd073c03fb0e00510fc37ff477b83e29bf143e980efcdf8a080285d65bf80df8915a40ad303ea23ead169c0b0646fd2a1650d9c04bc022a11468200a1759098204c2077fa3c4d0f0289de45a7037690da206fe09cd817083c141fd81f2e37d207e5a3f281f7c8fbf429d0bd2838c414b317220a5504dee07bc452f21e8843f0df1c1ffe0fd747f12b9105e942954172403dc90a6287a2182407f802e1032ac5a82c7166e063c9a524c422609308b931b88049e87f70decc6f6a3703072b01e291d260ee76e6b09ca0513b7a88200a175915a40ad302b5039ac0ea80f8a03ed01f516ed23cde1e7c840142eb2de51098204c204c303bfd0efc8f134c6d0c5d40a7408aa04efa63411bae8abe036701b60903424c96eec894a04a581d881d5c8ec74a5903aad5214053a0455016a06ef0b3e31b960311d188c87585bbc81d31185c139c45d5a1ac519a40c1b241f18a74b7b35fe1d6735c40ecd040142eb2dd7515a40ad302b5039ac0ef80f8a03ed01f516ed235c41dad33cc03ef23e99144c08aa02d40dd79299c0c12058329be5ac54dc0c78f410051264b73544450222c111c0e5203a003a180e70b73659e601d11144c0e6e5ba60dc0c72b427280a7405d65484021f80b5008d646d721b612f188d97036701c101bae0dfa027824e6c0bf805fe073b216846e5839ce6b88393a144c35c707830dab1179436d159e609171b95c48107a94ce049ce4dad81fdc371847cf83e3d1f2487d143e321f290b4c0b7204550dc746e063c6e0a740c12043f05e94631c93c212648c9b5b7d0dc151394370c42df09b6189cc12611266094e1467b0c3913325b955a82310103fc0baf114b487a26e0607946dff319a466901ac463282eaa1e3e8f2e43c921e585bba1e42085c2d3816a683fb86db80f2e43c8a3c7d0f2c079043ca077950870087706cb2366d0da08d97036701b441b5c0dcf06ef81b880ddc071009840b9e921120a724b0f36da443f0fc6860d8311d1af6ae6f4669029680cd0d75a0d629e30624d0ed3076f83b8c0ee0076c5b5a227284ccc05d65b5d2ca1168ce348f052f829681d9e8eda43b4213285e94295402f2226fc27741dc90a742de11b5aac7591334d8f476d43b2d5416b373021701dc96d5a3b5e48b8d1a64b06ace6175685d65a478d9bc48d08cd20334035a8176e8be61b388c5dc1dbe0ee303b801db11db48ecb5505acdcc085c0772476baa498567285a604550179121122d4b42b80b90867c610d45ac52311d188c8dae436c2b49418560cab06cb81b381d9c971406e901bc80e3c2a6546fd046240aa00b06450b22bc80b3c09c7463d22dd8769ac5d878dc27286cc68f9a07cf83b4d679807d1429d0a4ac6cc8887e0f8d2de12e410bab5b1502ea90b8005c21ae48d8f0487c8d7b4669019a01a2e0d6a10f42278c176e8a5a055381fd86c98ad4d13332cf31aebcd80d67983467052f81db11db48ecf43b42a550099404ee44d5026e8220e3b3a5bc2310421a905d6464da1828182e065407e9a3f7911540b4e059521c091c0c8d9706cd036580dc00daf1306a46485d5a1ac51acc8d6759c08334819ae0cda033401a041aa60d6a067f035fc176e8c4746232922017cc0c2e060d03fb86c0e87fc07e923fed0fdc8f5753ec022a8169c08c707e3221f85bc2235a6ba2b5df1af60cf906beab5fd07e723ef918240b7263ff35f943fa23f291824bd4a5bc23104149584350b9343ffc1fae8fe247e5a22a85e940b4e1adf24361707c17591576053a07ff83f5d0f5c8fe244550231c5e942a5b02f22265c4ff410b85a9a35d7452d015840a7409db12132ec1922e021f84c1a8fca18c3099387e5c3b8c0ed88772476d214e862082f4a0e312501864d2c759067c24681e0cd71216eca7125a7ed66e195485cc05c7016890af8165a62ea603212648c9b42ad02a3c0a9004a6465522e5c665c10051b2c06f20413a26ec50b4377d0de08d9706cd0386c1bac1c6213c504014499211c408e40eae474b21d610e98897a0513098313ea212520fe88b731f950eb6039e358f86d721b611b668d97036701b441c36071e038e071891c543e5c0fecd62e12f40a265a4907d86b0308da46d7a36681c0c05944593a30680b8016e5188f0f07122e0d3ec66ca040142eb2d45514e60a271a8f8d5880f3c8f6a47f303f390994097a089e04a1d09dc85fa0e28840d41fd4b284452f8d23c0f7c87ec48260b910413c25e822783558079d21e610900092f5a4781b795be03cee0802b54007e983d9d693c048002a3013281fae892f42772ca1114be0dba46dda3de91b2e0d9a0826026e81b2c0ddb03780279c8ce422a86a66848007b70d2781ee4b284452f83d79691e07b445a70d3f968e410051264892f46dd236ed0dbc8d9706cd01b381b2c06e00369037280db02a010469a1299117e082744cb2ab082eb2326d189c0c5207a321fd10f70897a02400702d305cd4311fac8f4643fa21ee1144c05380240090c47e543c9966e634fd07f70d3956a0607e047e72cf807f54d3fc1fae8f6754d00fbe99ce87e184631f46853b014e07b94d19c691e33651a782296814ec346247f523d1d1fae8fff481534df44e5014c01fdc34e947e52cbcc7eb4d39569c607e059ce8fce83ce2ce7479d48d201fae87e650028fbe82eb2326d691c34c645138d2e10c140c1703d0a3f991fa68fde44bd022a8169c10d446d7a1b611b3406ce070301b780b288b2a42d9092f8200a24c90f14879043c921e45169c097a0513040a5576a108106d7ad28c36c4289c6960079e47e723fa90fd8897a16f090d48200a24c9693c0f4747eba3f8912f42e44086a22d381b5e86d855da836680d9c0dca036f0a8054af4100512649c7619e4825e846b49e940497224bd38c488ff070f2209d0d9c091238c93480193505d6464d2326d189c0c4f03cb23f591e8c8fff43fa2a690144e347e03f82ce0463ac8616126490d445a7036b91b5e86d855da8365c1b3406ce06e501b780e382a010497224bd0c9484a6447f82ae812d489b66884b44f68bd053265090f6a47b3a1ed152d8908214b40a7605398ca1079741261193486580623a1af91afe86c04ba2a19a819b4066e033a0359c19e6296e680504984499b44b86bd835bc9f9c4fad19a491a20dd486ec46cb8367c1b2c06e006df29ba85d525b940d6286b246b32359d0d68b3810623a311919a4066a066b833680cdc0668067581a041a4e0d2f0699835a81aee0674067b034281a1e0d2e0345034c819e4069e16928cfb84910d06e080088ce42342108445f4100109308bab464d21938183606560659030c90bec0beb124b8d004093cb402422c012c412bc040a4559acfcd14b60a2a051ba1059249ccf88200410010930893304aba1120081484c819f90cfd41566851c09f10a9b85538cfc00a286ca6080084224d69261c452d8a2a82002126167d0040a447b2253c9f2410010804082f19ee88ce85a9b3d882e116e584672b770467c289959cc10b85a70999a0800840a422f220ac105e11a20b840baa4b7281ac9188e866a069f81ab12264311927e69b0e0b8233c01755053465090d6a06bfa48886dd2b77d4c14ce64623c326d13ee89fe45652279d184e5e121ace8cda06bf970a85d525b940d628cd206b52488822b022ac242417591936860c07e9a3f790f5888aa086a2231c1b5caa5b06cb827ed0de4055a57fb040144992236921020dae4413a365c11f472860802b3750bad05a807f70ce4967263cfa5a4a311a0f3ca0d751ad2ace11224496a144cac9a66f2338d59c581e2954841e4a1fd4aa421e8f0a671973b37386fda4f299474366823b688274369017b8114c83e60d628d674669033681ad40d7f27e706d84845058285ab0accc1e4cb3731fe505ee041d89a78533b284860383fb866d407e142d403cf9144c2b261fe50fca47a323ffd0b500a26271b043e0fc3096e055502ab80ab012c94340a1a091a0c8cd203350335c1a24069606bd836280d900698066b01ad865ba8bff06232311d27e612c30615830685a4a333e42170ca500f20879143c523c59169c08aa17a8a5e687e7a1f850b500fee19722cbd12712330e199803ced1e8e8f2f4844a1445493422a8144c2b26090323f890f5c8dae436c2b910576a08c706cb81b3854b606f2036f0cc65156c0abb050b227f91354098713a70bab4fa3024b94ad00f86448503dc9657a0bb745f5817d8529410050bac8c9b46270313c177e07f047ada3d191ffe85110463829d821a8a8e04fa301b611b2e06ce037901b780e38092e432522ae844e083ce65e4aa440fe932e91976a8d20144c2b261fd50f3b47a3a1e7914eca6860c8032e5479f28d21599c4e1464d41e580f22878a562003cb927122d220f2532d149f9a606125361809478fa29d8651aa52f0c06a289849441e2a1e4c929b06232311d25862d25194a210b81fdc329a195f83f581f7c8fce479d21f99588013891faf32a449c4b2b6820022ead179e0bd20f300147111e6102a0fc285a81957a289865548fff453b180d8797a3ced1e8e8511053b296f8200a2898564c08aa07f12ca70851410050f5487e043f621e790a2205a811fb290185c884baa652e87e1456fb29187df23ce9144cca26175689d75130134b914f0ca250a223cbe49c224be27e6b1d1094d893b8765cc7d46392326163d90d065002129b96a1a87a0a65c29b814e40f7a59398f678200a2d1c0b48319658f3290181bee8dfa542ca365c0d9cbc8a63348cd2069b8c9a119ae0d0616f201261093c8a9605438ab3866b01ad98cc413100a840ab342a501840959c1005126485d6464da104811b6047102390239c1c940e8f075381d84103609460749a3ab90a1c05a8056f89c291bee86fc46fd237ed1b2e0d9a03670367c0dac0dd2070d838980e3c0e46070981b601b7c271045b52170017160c5306552c84914b4056102b102ad808d89206049503a591d168972190b0c8601d8e8c670647829b80bc8b21c03ac2232d0b48061a099385d9c665c48101866057804e30bfe860382dbc6474362d0cd40d92054524df8200264e912e40a6618fe03b1d180e0b6f0647236291b1c8d8f4669033680cdc0668068b01a002766a632144e31f518fdb1ed863397d38200a1759098204c2077fac63c4ef410051264888a044581ce10b50270a484588d6875b0c7287e7c2d3c63cc8df746fd2bc9942cc10050bac8b0a42c222b980ae40578057911538539825e94b7c2ead193486560315043b8310418b08ac435fd251c5d7a093090cc4c05251e8340a341919a40cd706bd81ad821984fce0fb09eaa0bac8bc603b109ea87eb43c990a740a2718dd01e081d660fae07e721fb15e9405a85bf131b418d623ab94e20a70a49d30e138200a1759098204c203c0a3bfd13bc9ba5484131aa03ea312d8200a17590c380adf02d409ea94e14a6fe02b5017780df88d9a0703038bc18542c9a27644a6e0cd00d6a094db17689d38b2783f629ea83f3429985e8ca1e849d9a48ec94dc6e953854235908c25ce214cc129b46b5233481a6e98de16d6b53662f08fcb47e303f1c1d560fa607e501df80f8c0e6e07dfa3ef9144e2f4a38c531761e3f0f2649d9ad3784992175913940a270609018200c0c26d814850a4201e8e8f1303e883ffc0ffc07de02f22a4745b580e1b470f21c41520c8d97036701b44169e0dae037101b40261028ff56c10ef707c501f451e3687c643e523e3d144e0b7202d402b7c16148df7437f29c201b2e06d103dd236581c360dda052f01528250e84f04559aa5c40a841ec212648c9b45bf02dfc1d7607fa0252019481f8c8ffb43f922dc939cc9ea85cf628170fcd042111770caa4619a2dd829a0c8b8358a35991ace8cd2066b833680cd00cfe067904e8983ec90807f1c533521988d6a528f233481a6ec42a5e4e93a243342335919a40cd7069b81ac41a0c0baa42ea2126119348b8a47650b123bfd087e0c062a4ac9844286d265c460427749b6061c485d646090302c181e0fc7075583e981f94077e03e3039b81f7e8fbe42f22289d7a54c1c514b40aaf0533014d00a620a5e186002ea961b0a6d805c383c9961b20fcb478981f441d8e074407ff81ff80fbc291d1faf0c120fc30fee079323c1c0e780f97051381f851d6c07d807f921fe00fecc31a0d988d9b46cd01b381bcc06ee5ab30f7e47b5ac3056abc12611266a6122792b506175686b146b32359d19a40cd7066d01a040d2006a206a7035a81aec0d7f06232188917fe0bcb185622ecc30242ead615285da0c09040145d5a1759176e85f405f50c1dc0fc28fee1845213041ca60748077b81e181dce98da03c0a4a1d144e0b4f03752375d1b2e06ce037001b6026101204023624c403bb41cf01d6c0f26451381fe01f2e07d803fb03df91ed68fda56ac052947e7c10010930a6301326a11a14c56127a0930b07345c98a61024f42cd92be2161a5cde2f3817c701f851e0e302745ff831190c40850c050d01438143c3059472903a3c0ef4077c078503c380f102f94548e8307c77f4c13060ac2fac5f0f0acb073503a9c0f880fb307db01f700f1ca91d09650fa7820022ead0d628d6646690335c19d606a206a7033f80924af97181822b2c159c0acf073503a9c0f880fb307db01f700f1c8f4e56d60167021b0af701f55040057c3a307c0b0c059c459d221381726bd7232fc2e5a08cc301547d7b02082e081631162e86111137301d17d603c197c3c1ac519a40d6a07833018925f920488660be1d5e6c18821f2e2fae4513821f81f5e0f0617c3abcc45f5886b146b32334819ae0ceb03500353819fc049256a08bf140fec07d817eb83b1c0e880fff03ff03fa91f0ca7aa053583f5d5adc27080a1a24c2014340a1b03d723d1d314e1abc44dd015380dd48dd646ebab7611b2e0d9a03670151809940d96037901bd81c3606f00389038bc1be42da2159505d6464da14e80ff02fc7460b018300e800ebe07f321f0128d227aa03d623f4d143450d20e780eb65f87048604872f5c87f1a9ea81f9e9434450d0286c5f2e0f56479f2307c388c8620437521bb15f388d9706cf824380e3c0e3a16c08f7e97ca0be5479342ea90ba88b9309f5a334819f60492569ca1a091a0eaeac0335033680cec0d4f06a3af1a824c22ead5eb884b009fe0b3b82002109174e43ebd7a341001175684be04bf03b990a1c274a1a24868a468b2334819ae0cda0340ae9997a30be0c1e0e0f975f052f5019352f8045138f2683ec01fd81d6c0f2657b4a2ffc52100c12062323ffc0ffc0fe2450d0b6b021b087ae470da38791b2e06ce06d701b882610481210fc07f8039e03fb81fe4853a07ed2a4c05e623f8e5c88295417a52e488c5388d68200212610d628d6646690335c0cd00681067f04c7420542dc93d5443397384bd110d628cd206b504330270a18820e20a926436881b41306cbc755e60947a175485d457880bcf85a72974319f70c9a468327b3919ae0cbe035b2f1e86c5278c174bc32691acc8cd7036301958b9dca4dc9e4c14385e3a937c06b521ad919a40cd7067d8341969cc28796edc12f01b2e06ce1203036580db00827422888da8866064684e5014382536b4de08008c9a4965016180cb0059c43112109014340a1e11750498449923269193684ae14970a61d09600b930669012491ad40cfe46558335c1a740d6605d524f240b800b87065981960156686204286028681436050e050f02ffc21980fee16a083ad85dc88b7e05bf839f80f2887f247e323fed10fc9ce60e7807f8176b23bdc1f140f1b43e8a1e690f4c8f9243e3221f80a7408c72f71040142eb2bb2c5d8a8ad2056983c79299c0fa643ea2a3a079bc3b9d31b40eea43c121df94dfc3bfe5d7885611760a14e879343cb91fae8fea47e5a21f93eb4645c5d6e0fd747f529ea87e5c3c995d620fbf47df21e71169c92e25d5ea9301fc707e643f62ac2c79dc100117568c9a4340a1a0919a4066a067d81ac40d42049245d52213815de85f4032c0620824c2257845d49875306c359819feb99a0d8c8d8f466b819b81acc06805ccd047809230b9a05bba2b7d71dc12b824f410011054082e163506e24bd021b381c3c436249a22d6256b701ba9219a95a20dd40d9b070f04360e574145029342dc8e43483391154260c04630279c57f2928845478aa7d184c269e0a22aa821af68d7e46bfa334819ae0cda0340833f81ace2d390ba909cf0433011384f74223c23542dd92cbc175915be0b73024008c74125e8dba46dda36f91b2e0d9a06cf836581c360deb06fd81c58300a8582518302fcc23b685ee147f082b08f9291d0537813c152e2278a1b2ca9241b3708aa5c1f06b1549ba33480cd04ece21120b765bf104014499217590ac20ab60535843511b5c8daf436c2365c1b3406ce06cb036dc0dc006e606e901b481c0c0dfa058322bc80af00827448b81791114c099b041fa27790b620481027222c9d094c88c74693068146832334819ae0cfb066b04ecc493410050bac9308425e01b810dc48dc6542c8365c0d9c0d9f06d70377c1b360dde046b211842d1a882744cf815c40bc88578160d2b1c086a24c21097806e2542c81b381b366016381243521af68d7e46690335c0cd00681067f04ecd213418851af6adb21afd04984499a9908463989a86d725e951b2e0e1b38c50b725617082a08a126af529d07e4443f0f2b8200a24c91936861c05cd05e945adc1abc498401ba91bac8dd746cb836680d9c0d9606f381bd8393e86f006f901c901456052a56c80234d10a604620413a1299132c0a8f04ff22b290cc20cb6199f1e7508010c570a350cd2066b819a02766a63e12e40b6f5b4710d848a89c9c8304043610c0c0e1b48c08365c86e448dd6b1cb5ed6bc417595b3285dc02b9018d8321005f24469a13e8509417591936861c02f22b6280a58ad9004ff232d830a410051264845204538209d122c129a0bac8c9b5538a2fe817ec0cb602c22285911a427fa23120b720923819313152863254e30534086624aa0d79c2ead0a681af348e4a34e91a768cd7066d01b181afe4462080285d6437021b891b2e06ce03750366c1c3c26f313c50b760f6e295a82eb2278909e0936a44cd026fc8a94279d1b3686ce0ddd09e61425087e52b329b90e4e04da94ddc06ea4c54a365c18f40c7b1542a9a7969f83fad6a5491803b9491705a82a4684669035a85a8685340edd248850f416e5944b07e1829a0c8e87f58917169dc3fa916e63f2e0fc28b731fc72608093109ca1505a2dac1f2c0f0607f58aa440fec0f071689a296814ce0a660298014b9543c365c0de4142a4c18aa400a1513b01757120642d42b1c856fa29e86cd0daf82eb2326d0c14060c25110b4e15da84351210206d84f6381b381ebc86de52b50400424c2326926f813c7155201279095c0f3e566f0b3a05984064e164682e9d12cc0b930f882335c19ac0cf7034501aa81ab406ae035b01b100d8c09d744eb27c99136409ae026c01029098c0f66476ba39b81d5607c603de214e1528c2c48359c1f0a42002899519a40668035102c38591ab2be080285d65643a2b4815a60e6b03aa03e28598e8b12120406b381f56aca5155e82898169e0ed647a7a25e8087c08c71202058283ea2b3081dac8a26021f28e882002126117568b6e164682e9d0960096611500aa9c3e2089d744eb2247d19ae0833066b033dc0d6c7f46174eaa0d460f8335c47f6868a04eba2759083009b208152c8d020021261174e84b004b307c29554e0c1f0f8828995123e8c47466b833480d7c868a0351019a813ae8b0e033a020cc11368fee5916326a15e4168a0cb00cb314c984638623c100512648c9b45130ad2916242c59453f015001ccc075107cd03e7c58b48b2e05a78aaf40f4c88c7163021bc91bcc8d9706cd036b81bee06cc03870779411ac846c4229025e8104e8ed3457902dbc0b0890890fa3050a5375a30ac13540c46496109d68e598f92961c0accd564e0fee1622a3a180ec407f455d82b0f916dc0b2e05a7825e814ec2abd07ada231c553a1f460f850eb6133381cf0500a876e44bd029d8f43c1fd116dc3b8e1cec8b6e1c9d0e8b45b70eb395fba1cf058688b4f500b280545970aaf4581cb0a21b5c235e08d88dae436c2365c0d9c0e1b06fd20dc87f703ad8583a8438043b8779557f28d9644538365c1b5caf961264abb502532229c11b48dae436c2365c0d9c0d96070d837e80ff01089140985848499212f00ff00eb6025321b890d9c0d9b070f077941fdc2c014844a813942c8a3642c243138189e192a0bac8c9b460b018309f641005204224ca56bc2805459702d3c557a073c04992af913bca8d9646cda365c0d9c0dae037101299261008a7152088d78200a1759575e8af202bc0af2509781308542c81b810dc48dc646cb81b381b3e0dae06ef8366c1bbc0827422902b9811ac8b0a49f3a2ee80bdc5a3608028932430e0ad9c576a04a64453823691b5c8daf46cb836681b2c06d20413a2b98090223f6441fa267c609c1b8156e48d970229036b846d472cc3f8410050bac861c15c9212f02610a859037021b850dc48dc642c1216111b2e0d9a03670367c0ae40ae6038a038281b3607010609a209d177c0bf2023082c3c2d0cad9c5716058246fd2a1650d9c08a7228d04014499217590c38057205730adc8094c88a7046d236b90db08d970367036581bfc070406fd0209d0b0884610609a2fc80b428bbe161f0401437021b891b2e06ce06d70366c08d88461104f074445b78e4e849921c511c568d97036701b800db004a6445388da8200a24c908e204720763a2dbc1d16897a021f024a90dbc86ce036c0ad2d165c0b4f155e811b1118e1d3239161d621d6c07f856870b6f02db03b8d0fe8a8db45430fee039e2b3f94d3a28e824243e5c5662891a021f0acd91f9e85a8564d093255579ee99599a2d5848143f3e1fc685b61fe52b12158a216a056502b2a076da2dbc7f5416d816dc1dca564ca6674c9f2b1c090324c210dc086e246cb81b381bee0d9b070f2b1586d721b611b2e06ce06cb0386c1bf41089300b0fce45b7076c95768ac0d56163f3e13ae89d644c701318920c22a84dfc85a8155b8422526100e1b48bf08da82eb2ab21115426fe456f8a3a117e611db42f70309855ea1206455f08b78984424c91b5c8daf46cb836680dc006f008a684a68499221dc3bca8d9646cda1b411b2e06ce0368836b80dc80dcf06ef837dc0e0406e2037701c000e201308025325cac151e2ac6156422b7c0b5005c60593a165912b685884613012084c1809a704f3a8ef87eba2dbc3b6442241f9e8adf02d401718164e88d742c0a2cf82c4415303e209f0a466b826b80d14275a0dc086e246cb81b381bee0e1e0844a70a8575083f8844aa6551c3c847e38cb0ae6107f0f5e44c582628920c8a7c67f4131054ec275e0d028cd206bd8a848623c231c46bc2898114e27de0930a25b42e10136044ca8ba744eb233480d148681066b8a83424f4126112662a3f452d0299c14cc0530029701fd81e0e0eb6153f8ff282eb2326d1c36071e02f2231ac65541f600edc87f807b5a3e5c0e780fee14e507e183510b0e83452335c1afc4b0e1c6c0ac70c9505d6464da386c0e3c05e4431f0caa871fa1c810d9c06d106cd8371d4dd4326d0e3c0cab19550c9b48c485da465541929192c9189521b108986efa1bc11b2e0d9a0370036bd3cfc22784abc1005104ea6cd08810fbe43ce23efd41b207a847d302d38118e097a106727d191b5c90cd4bcd0f46546da29e856fa2a184638f5688810dae89be0326954308cd7066b01a280d6c09d744eb2a89c188e8d7b435f235fd19a4066a066d01a041a660d0a069d82e280c9c0a8b444b040045d5a326917a40bb742fb026c8188c840a435f210601066066a06850196134e41ac01afc0c464623aa84919a4a83e1934a2650327223c86b504fcd362c126112cc7c4208008bab5502a12f812fc29c909d50c9a54fd8a800193ea7f608ac8cfa21828ffa4533937c94d42299c7f94a7d914b40a7614d6883054d443ad853d4a9ef14d68830453508a6648bb091a05bb01f881f2c91760c2432ee53d087da53c5040154f2a20994f141fe053bc8f8a03fb01fe01e0e0f9753bb07d814dbaa7490e7c0ff30860a4df10a60052e03db23dfd53881f8a1f2c29a84298014b80fc2873c07f703dad53883dfa1934868a466b835981afc86165372136112e1242251c368e1e46cb81b381b7406e20e4a295a8368271e92c3ca6b453548ed2453306bcd1a6e8d3a46690335c0cd0a63e1dbc90c14533137c83b72299826f898261c36071e0844919f82b2072512d00192a15be8c763920048012e1242251c368e1e46cb81b381b7406e20e4a092f8844a10f888542a98400290fa46808082129ca48208008cfe034502499092489d744eb220ccf314126119f606b126dd046604a728a886dd245380bac8dba46df236fd38728d9706cf81b440e3c06ec071d8462413c484f052118c978200a47402eb42d3c9ba412c82ea4211820541005126490d845b98386d1c3c871046cb81b380da20dba037101b40392804a64497224bd12244e423e7a10060baca92614aa04a1d484413c20dd48dd746cb81b380dc006d82e39049854a1012790d028d0646690335c19dc0cfb066b011a14ce099360930a93a02ea2800d1ace895e066d033c9326c1261096004b24cd906b146b32334819ae06680340833f921342dc838eca05e0930896604afa003837121b381b360e1e13069e78870da38791b2e06ce06d701b88b8e4a2a117fe0fef519f05a852350a6613a726c3188d04014513821f821b08e1b470f21c411b2e06ce0368836b80dc406d00984023692140a3721d268c121d8f074446090e569481230480f209c470f230fd747f124a513e4c11b151ea08c607a3a3f8926e69f261b5c92e946cb837f82c441005144c08da423621148117e209e13ee92ce42a0830684e90311e0bac8fee0bc905a802c1237dd1bf48d97036701b800db05c8a1b5c0e3609032159032542298413c1fd115be3f5a12649089470da38791b2e06ce06d701b883e9c88c6094d093243f0a3c1c1f2e0eb603fc01cf00fb00fee03fb03c184f740ff24609042251e4c8e1b470f21c4114cc26e809d984df027900d97036701b441e7c8dae037101b40144c1308025327794240c0fcf5402a2d3d1f5c2ead193487e147f783c1c1f2e0eb603fc01cf00fb00fee03fb03c18512a8b6b13dd03fc94e505a162d0a3fca1264a83844e5029984dd426e813ce84ecc1fc68ff249be0a191087008770ef2a36590d988d9b46cf272191b2e0d9a03670367c0ac20ab60539029b80db40e12036e037380dc4070807b5a241c1efc89170253216a8150c279b13aa83f691f9e88c6056f812d92ed02d9e0baca848459702d3c50b0285902c222c290af0281342b9115293d909328288828981eac8f3e42a204f2125368d6a46b5a33480cd40d3706af82acd15340b9627fb05d647ed29e6c50088f7e538529ea914dc0df746fda2b1c1b2e0d9f070d81c781c747b4e0bac8f264513821f850448a5a029a029780a620ff247bf23dad4b0e136a52e081ba931528d97063d8386c0e3c12820bc927c813dd03f8d1fe4853a0e3b09ea81f9ea81707ed2307ceff42d3c50262803538405848200a15e015e40827457302c291bee86fc46cb836680dc00e1309840429502946b387ed46b387e7c10050bac858446fba37e91bf686fe46cb81b381b3e06d10370037481c36071e036c038e81bb413080e570462408d884f0464ba10a817f6139208008bab425f01300100e080b0773229bc1ddc88eb0543028cd1a5c866a0338819f80d649c061ff6853a0f29270a456f816a0277888a621450ae604830133808a4083f48b389fe84cb826588e746b387ebc4d29278606b143592359919a4066a066b81a041aa606ac0339033f816a69c6616de26f84358a334827d6174506b505335244437dd1bf48d97036701b800db004a6498423eb9385216a01bee8dfa46cb81b380dc006d8098402369114c4ef22610833a118c168a16de9c320b4c9a0e4f30a79345891ace93af8311d188c8c2f030b223c8603278e82eb2326d189c0c4f192d0400424c24a6d0c020d6a46b5a1ad91adc8cd203350335c19b40ce7067d81a101a1c0d12034b034dc0d8206c8033b033e80d22069a03508353c1a340d460695816184d26091f4487010294ec6276844ab26988559a152830348b8a061d065a831822a2c098c264c1567040046bf2335c0d1409d64cb0a1360135e1f3544c7840a864d21710174ea74f4669019393a6c307d3a1431a828f435781ad40b96494d84fcd1afea001231b0cd203350349c1a5c9b1e1af606c80b880311d4d960622494da709c230a9b0e0c380fd242d409c2915be0df7437e2365c1b3406e007030384c1c5e0b274593263582e5630aa170c047609a52918c0d6286b24669019a81aa60d6a035602d4c4c5085ae45e9a6f0820022db8170c04761213278050b5c882e0211086a8200a24c908e208e748530c071374a60582d402b7c585437dd0dfc8d970368836581c360dda4def086a27df053405330f2e82d402b7c11540b0a485124e8c6fbc2dbd363410050bac8a270943a13c1137e09be296f065613658bb7871b2933c71d4157851fc14445094601c9a544ecd0cd08cd3466b2336d19a4066a066b819b80d620d7b06af834181ade129b4d6b091f45230ab387e323fed18241e5219368e36513c262783091769849921b800dcc04b6094d0d9646cb86d485d5a188917ce311e2f761002145428da17142eaa4d8613eb174f0c9a465f8b9683342334d19ac8cdb4669019a819ae066e06bd8357c1a0c0d6f113b0c478200211a14c9a84480212040a931b01261175493ef4255033f908d08cd70cf1129b46b521ad91ade8cd2066b819b819f60d06066d89a6d327c2a2c4abc29984cf69c863bcb0a8b032d22acd12aea6494c850400424c2326912a408eb0254023a83be80ba74559a10290cc01c5304e9219690c20264e15be160609308c9a449324fbd12a404a802d2261e9333824994ce8873a4ef2a11e04b0e1cba484c3f8e1d148a663e972665322f04004249224990848909e4c9a849249bc067892c2876e821f266685b70fe38a540ecb824c24a6d1ad486b646690335c1a6e0d06024f277951b3691b852c381b381c7e11890d61083001efc8a960559a2a1c7b5c10f83b7472183f042d2c467c2749275c28ce145c149a0800891f44aba109008149f50020c09d28200230e80c200c1f04f1822790b0c17600201181a824c22e789f6c987c64d41ac51ace8cd2066d019a019e404984467a11a1488884aa3c01095e022c0909c24842e18e53c38d91c6e8d9706cd038381c2605aa16cd0ba646598ab3930c8ba6829d1c76824c2253c12a628de15668660172d0ed2076f12c98773221ec3b2430180c0207e4039b03bec1d548e8e3bec1006118e833a0a8c04ca0a3d21e81755049249f7812c024f41439217c2da90b8c241e0bac8c9b52f121fd84be28bc605e383138189e0e8603b103b8d1f948fff464b24d85219a38da1fe48f6b439e03fb80fb00f0703b723e5c4b0e0eb609b087e18f030401831a02678184c17ca1e0e05d6464da972d178c0c4e062783298194e0e8603b103b8d0f708fff464b238d91c768d970368836580dc00dbf0e4a256883ec01cf00edca57f07f703fc91ed687f607cb896882eb410050bac8e3652a78e3a846388d68200a24c911140446072b239790e588512026501518c68436f92b4417590ac80ac60e4a21b810dc48d97036701ba81c6c0e1e04f1213c1192ea4230c99259742b2072510dc086e246e3a365c0d9c06d1071b038792a8495dc2312255712b6017591b740e3612b4219310dc48dc7431a031980d9c06d1070f1ea686cda48e52abc1f8510fe3c9a48b63fca0c989680392906d0104f093244a50252d28541fd81ed68f9712b7246250e3c8e3f43902365c0d9c06d106dd0366c1b8e95a24aae256246cb81b801c36252b0200a24c9125c892f447f023ec9d2c10051b7406ea071b024b9125e864c447f028e8104e885713bf05d646cb21b411b2e06d1071b01c40486619321b2e0d9f070d81bb1296c10050bac8e6603a883e281f340f9f07c7a1f190fa28f1b45bb0289c12f405a8084d842c0104e8d9643682365c0da206ea06fb81c4009e09071120585848a54010f878fc278923a013c21b7e86d1486b0618022e1746851387a00301a1f9a1e5c87fe07eba3f89144e10ed21a90d6a435b2334819ae06b10683170b82ea2359d19b40d7f4a1b0e8603b103f590f2c8fca47ffa289cc06c1ac90cd40d9249450ebe074da3b1d32748dba46dfa365c0da20e1b486b0772476503b8c0ee00ed6076f83b5d1d968e8b0769839380ed88ece443f014e8144e05a849890f9252100f8f878fa1e501e5c8f2a03cb03c78499423a40f25040045d5a12f812fe0807227f08ff023f13e18308065a82a2011284f5c100109308bab42040204808dc08de05dba12452bf835aa2e78256e1b748dbe46cb8367c1b2c06ec26d50610285b0ecb45bb0f2e839322dd8743c3a2916ec3b1a497e046c446d2118808c049721b5c86d846cb81b381b2c0e1b06eb9cae8bd005e94261040a649580ed3076f83b2d1db4876643b6252a02f4a435216ec043e079723f890f5c8f4747fd81f441fae98a721a924a00308062285d5a30e817ce0bb742f3017081514196a273c35aa18b6196a080093aa085ea13a9083011a2193686ea46eba365c0d9c071e06f904624f5fc393916e639da17568c9a4623a31190cb00c1b032b02ea9176e8d6645f58335d232c307c2e1a311e09308bab464d235f91afe96e54ba2a335c19b40cae03630359c0c8885d4463ba12c8185c0bee0a0d0c9a4358835ed0c2c1b1832244c2046d435fd19b40d6727931c8d076ba2dc876dc91390b8491660edc8b760fc30baa4b7281ac50d648c474669019a81aa60d3f035602d4d22641db90b743f8e08008c9a521e8307c0cac0b5b45af210682b7410010930844804a78102908481242419e326a175685e805e78b5b863d031ec195485e448b40e3f82eb270e518cc06343d4d08aa04bd1f5589be2416867f2335c1acc4f2619a40681093d0b67456f8eae8417840a824c24e109c6411d824f42f88c9142668137e179215be81f625868400424c235ed0d808cd20337019a00d024d22431a2eaa0800849846bda1b0119a4066e033401a0419e68fe213ce27de0bfc179213948f8e18d42daa41a4230f2e150af20230908d8845846c8f30040a84992377d0de08d9706cd01b801b5e8fb23890311e188e9b981635046851f288cf849922c2921448df746fd2229c1b2e06ce037001b60094c88c608d90400424c25eac386084684e428225894bc2c484308234845ff8301c180c060107f708f5d0efc8adf04bd23bd91ea225e91ddc8f0024c48f4442f48adf46b70a760e4308f3439288f120dc086e246e3a365c0d9c06d1071b038780e408e2a0802a3bd51ad22ba8f02c12c8116620d5174f23bb045523b38200a24c908220471023903b1d14ec1eaf125723af473f049e465982598559c2ead12de04b811d1a8e951dec0efa078582edd27624b2646b6a34246b50bab43e9042cd27622ede1264a36c11bba365c1b7406e406ef838d8467c04a64370a1b891b8e8d9a036701b440db80e1e039008e2046b685d6453b1eb38200a1759193684c104c301df9081c0f134967229d823120c27064ba32a918f4048c021f092e849921b801c1c04a642d5011f80b8c233e45b3a372d0d9c1c2a09308bab425708d751dec0efa078582edd1ad686b643350335c1a0c049e45c51c3391ac88d68454285ea14ec7ba64542040147e5a29d8390c781a19368d9646cda365c0d9c0ddf0377038fc13ce0caa461389fb82cf04b6910ea3fac0fc28adf106083ebd197c29d8e4842fe82f2411f88784154465542a3c08fc8cc6188e8d7b46bfa334819b40d3b05438315c156697f9454b13eb82e3095b88a1851c8200a17594620896e0964a1a0519a406b106bd8311d183422cf421708c60454284c104c302899169c80813dd28af20844a86e82c1410051264847102390239c45fe0a2604551f55875b22e786bda35f919a40cd7033401a2813ae9f8f13ad10893d5f05d6430e0160916148bf3084482f68609c17590ac00561055d829d80a70092a46dda36f91b340d9f03780384c1c640dfb05b3a2da917160c6e45ed02f88184c0b0a42c909fe9167233480d620d7b0623a3068459e842e116ca2a1907d09fe864da1c781c8c642621fe7252080285d6426082618144c097a04550481913f494a01b5f226544b7040142eb21a04454284c10261026181e1e049844992289812f408aa021f0481945068dae46d7a1b6122ca8d9706cd01b38095c0551037901bc00dbc049e4545827e913ee8c1a055d8311d125c8d7f4489812d019b40ef24509034ec0eec854a1567043e453d068a466b9f1082eb21870144c097a0455016a0240c8dae46d7a1b611b2e0d9a0367036580dc006f0036f037e81c56139a42c122c2915760a7605f98863c609c16982c14326d144c1206513ea36b9184e89de19368a260903286591b5c8b8b06cb9ae6864d24b2427e6064e032c08890f884215c50b42328122483960802893246cb01b800dcc08274f7584a6860d8c4785d5a34481af609d642fb0c4685d5a4b252cfc868142fb20be864d21938193e223c0623a35ed0d7c8d7e4669019a819ae0668034081a201a6606a206a70354c1ad40d86067b034280d58068a035701b18259209d744eb27c99154c7ebe17568c9a460d832c80cb00bb746b5235ad0d6c8d6f4669019a819ae066e0342034481a6e069a06830336c13ae89d6496487e60559c86a05d3c2a3c253424c908c40550025322a3c56543269193c0faf020022ead1934864e064f8869c43d00baa4b7281ac51acc86b449be2311d188c8cd2066b819b8085c0cb2032b0306c1856066806b501a280d8c069e05dba4fcc191c0ab345f3017d8185c0a930f3401029084021dd03bf03aac41b20fbf47e5a5a1012f40b4e053b07d190b4c12611934865806598311d1afe9745466d034ec1ace1eee1567040045d5a3269175496e50358a35990d68937c4623a311919a40cd70337010b819640656060d830ac0cd00d6a034501b180d3c0ab3464702edd152605f60617079a00814842007f9229d90dcc45386fbc1005126485d64513025e8115405a8090327d551b5c847106cb883e10de404c204c30284c3bb47cd824c4326912de12c94ba281a050d048d064623a33480cd40cd7032c01ac41abe06b602e924fcc5cb4289812f408aa02d4048190b2c97ad1b5f0c2602f709fe864d2860009308c9a45d52175142fc4fae25247c422788311e16e61f8619a40d7b06c513868669035ed067c2598195c1f1049490c8e86038fcb8200a17591b5c8daf46cb836681b2c0ddb070d81bc0104e89e702f2222ac133e0c26259d040150ae83d491f9ca054501a236681b2e06cc06dd0209d11fe850a0802a1570413a1b311b3420541ead05d650a381ea91fcc07f4102a236680de00dff070301c300e1c05e4509fa1621165c84c211fe0f56501a2365c1b74043a125f05d6507f8c9b84cf82e6811560c260575827f9165685482f1b068146832334819ae0d7b06c501ad89c4c3d5941fa212003cf214440802a054501a236681b2e06cc06dd0209d11fe092f49b0879c8200a287c40a8a03446cd0365c0d9806f0038601c381b740827504e81f85080285d6464da2e6826c2207b0497a1791083808ff047d020ec1f9c87ec461301698406289fe465d0b8f8627018a05b542b1839289c6640a9207c0dc108ff107f04014455010f83eaa9081272120e546cb837481bb606f204e3883ac7ab416a85b5417591936a034450ba287c0c18279a1b740ddf037c037dc0e040e17106da0d08358a82809be442242c243d59143e3cfa0f508a1f0f39079e43d0a020864d25fdd0c9c30ca19dc914426af20cc1ead0658188f0b4e045508d78200a81511b3406cc0370837fc0e1c0e3e0413a7250413a82f2193e326a0a60052e1ebd0cd2068909d6905c282e440f6827a16ac82c61e748f46079da1e71211205a609b092dc83fc01759173405e448c482b290a900a8f05c783f3d15d608ab061302cad0b2c858842d307e18669019a09d548219049410050bac8c9b4305018301fa687a14968822ac125e883713f505d642f2246241594879c47df2267c0a9005460547822ac184c81a6080293610497a23fc083c0fe607e721fb1211205a616150d971bbf07f047eb23d6d1f948f4643fa2287c0b4c0adf101a281511b2e0d9a06dd037dc0d9806e109b0939a8200a17594098079c47df21ea10fc08a1f101a2365c1c24205446cd01b301c1e070e0413a16a80bc888ff0575204d86e983799019417591c1e070e02d50179118ce2daa17342016101001ea91f9c87ec43cf2287c0b4c203446cb8377c0e040e17038c038d813fc8b8f055f880c50b2c8570057f831bc326437480de409c7142d0401501582859138e8dd250140dd38200a1bc91bcc8d9706cd036e80e0406cc0497a1659083c209e08029c900f74a42251c36871046cb81b441b7406d038950abe0563072510dc086e146e32365c1b340d9f06ef8374c1bcc0dde04ff0271c13cc0a121e5f097a3d0f0cd70d6d04924eff85d4820022ead1af686be46bf235fd19a4066a066b833680cd006810344034cc0d440d4e06b50361819ec0d0a067f01a280d5c06c606b38275d13ac90c1025f0261c32fc0e770fe707d2c3f308fef020021261175693eb45c50170812cc095f02ea27eb5123e8833023e21029131c4cae09308bab448d07e2d1fde1faf446d8392c1d1c0e9f075301d700ebc0760049d06b643e6a898b05e9017a80e9497f942e002e1c0b8407564759225e811540a260fb80eaa8fcc22e6c0800849845d5a326927d68cae05c3817080cb0054c054b012c40b0c1f9b45d701371109e0b373e750bab45dba2fb8f95c100109308ba744b30127938a6040a4419810604abc100108d088cf420c1ea4824c21751175489660d6c83fbc175693eb446d8392c1d1c0ea60f9aa262c131c05ea02e101d291d348c8e075923aa90a8c0538076322dcc12f479ca0bac861c02d402b7c087c0b73046d236b91b5e86d846cb836680d9c0d9603700386c1c0c06de06fd038ac0b2c939a4c02a1609184c0a7605f98c1382d4010f8125e88da4e0486de848fa2928244411b10b08926326110400424c211b811bc091f1d1504014840811b11b5c86d846cb81b380dc006de0497248580914209e2ff28a9b42e107c44f78425985cb4100117568d7b46bf2334819ae0d6a034502edd097c275e191416e21b2e0d9a03700372895ec100117568c9a45dba306c131e0bd604c7017a8188e840a46bfa26bc19b40d3b0559a32cc151616e5423d06e682e8e16e219348d3a06bf02acd1964311e0d14275e1756937c08608693c176e860e0623a35ed0d7c8d7e4669019a819ae06a206a501a28161c09d745c382f5858bc279c4fdc100119ec0d2e3d2f04c402a1051a824c27a8c12cc175211fe047e274b0912023204b68200a24c90bac9c860f57824bd125c88ff023f0209d12247af608029224126505d646dd236fd1b2e06d1070d81c781c761189064ba491c18f617920ae017920af017920d0286824669019a80d620d5f05cb05d48499236b90db08d97036701b800dbc1370094d0aca42a40caa825321b810dc48dc746cb81b380da20e36070f01c802312064c4633818c8f53417591b748dbf4e1ca365c0da20c6703190386c3912179209ac102a1094102a0d628d6646b3a334819ae0cda06bb81a281afe09d646232281861941469146c883311ed05d6423f024bd1b748dbf4e30a365c0da20c6703190386c0bc89c6239130a2605a784dd921128c0a089da118492ac2d3c18244dda0b048af2104f0cd206af0b9683350357c5cb47188bd041001082c13220a348a36441984c88240031a8147e8dea46f5a365c1b340d9606dd84d84497c100113ac841613a7040042052264cf3041098205419a833f44a302004781112de04b804b982ab81f2c040045d5a78ed102604be04bf8393c0e8c07840403817602592868146690339c0d1c0d3e035201ac41af606c8027b0188911360b87032d22c6d0b1c85980c1d05d28200278c51cce0752020201018200a8cd2035202e1cd7bc3fbcf17c3348340c3e583c448b9f07f587894188e86be43350352835c678463c2c78461ad48cd20d911e1a424c22ead193485bc05bd02dec3bb0174a3c229e150623a2e1c37002eae0d7c866a06a502e1cd71c1d680930849e4340a3419350a8cd2066b835ec0d9006b62a19043a043708278e4ca3fbc0eb477fa09228baa49468cfe824c27789126c0937024e017101e0c77ca10d4249a10ec086f104f04760475863087d79df0856f0b178d67277b517fe4a5217569ace4dbaa4a51179c05e6060302a2cdaec100510ee0438104f1d7007d78126117568c9a4ee9216f016f607840860a4a510d649b75433502f381a942c5e1e0c774214bc73f21f2c0400424c22ead3af21ace4358a1ac91acc9b75494a233480cd40cd705d702f28179c05e605ff81808180c0b87034081a180d100d270697835a81b0c067406a50364819fc1b5d4a52a1279162e858e42a082aac154c0a870545030ac0c30186c0a2302ccc111e089b44b3a20a8105e0486049322dac1fe49835451383df93b0a1d8f0ec803ad8ec646368dd1c17591936860c293b05d6464da52cc3b0c8c4f074318a383fb1d8387d325338dd7452cc1f2e073c07ab23cf91ed6992b09b525efd18f662a60800849842210111037d68bab4dbaa2eb8170e53e208008a5a0eb122038101e1d660395214e81d0e9c933a510b870d71a352935ae6d3e3a581d310e59233480d0206860344034bc1ad40d860ea90753d1de60f734e5a829ac78d41e101efe8a6e3a2f0498424f22e4c359c86b246b3a19a819b40d9206bf8311d0c448618061781858170e1d3b43bc229b814d6711236ea90cc094d85c410c740a870e99a14e8c90c602514de3dca1eec9ccb0965229b816de3eee39e41d2747dda732c16de4b2a39648cd2033401a040d0c06880693834bc1ad41cfc0e5b8745c3a2287d04d79a43308e641261193485bc07fd24305299a4a520930849e45c982a58090c0967422e022dc3a0c05d445b79c3f85d5a1ad136ea866e05d701a78136e0ab3429322a1c28a4100109308bab44bf013001de60784024f22a58090c149a08008498429d029c839c08813077981e101ddc9cb24d67233480d688681033702a1c093c869e38751cd60e592731d19a40bff0334035a8396e0f27078d1c47820023e1c080804060e6582e1c35ee8ba7435222e4c19a440160d64866a05c383528d7bc2ead39648cd20334035a8396e0f27078d03c5d359c9b75494a22e1c150e062e05e71b5d89d9872cd35e6929b2399137c395f0d37035886bcc21826b3a080285d642880278909e084de04dd94b785b7011d826948b5e4359219a835641b802534170498f4379c0dec0a2b14ad0401443d021cc413c2e1ce22c301c14ce0c47495a0c8a89cb09328dbaa180894a446306bfc4d850da09c7a390d0b7602dd07e0846d83a9cd674326d1c7607202f911c840bad089308d10d96436826b2d23708d970368819980c780e360388178f836881c40844c296c0a842ace0bac8d9646cda1b411b2e06ce0368838d81c7e071008c487188192e9acb4326218f0bc743668370c1b380dc4129a132e179220ca175a0bac8dba4e1ca365c181e0c0b29630d96104f049846bda35fd19a40cda03408359c953c26bc09ac2a6e080285d64837a2789102c0c0f089d85e48413a23fc497c6e6058dc4a50d674433ca71c3c18e2143c49180e3b9a368c8bff0dcc9c3c83e803a1c1d8c6b3a1fde70be387224be152c2ace1b748dbf46cb81b440e3c0e3b233f0d5b035912a58262192c89d508cf8e0821800180e06020e1086dd4175485b605d5a6d3c176e9ad446b526d48d764100117568566073381d481f0e0fb20d7ba1a911a948cd2033501ac80d7c0baa431121908c11c6fa421821c00460303ebce04424bd271437ae0d9c1b6225369b4f06b526b8c19a40d370d7981d68cb042ead37e41beb4d79a1a711a76866a066d035281afe06224d6021858179c646217568baf05d986bdd0c088d4a433506ba83ad039dcd6742ead0d6286b246b32359d0d688cd203350335c19b4066e033e01a040d0c06880693834bc1b0c067406a5036480ce40cf206bf81a7835c61af7031126bcc36ea8618061781858180c0bce058ba163916160b3302cc05c41154c0a8b054382a28376c0400444da61b1119e880a10d70400424c21008100c09b7024f214503738259e080285d6456902b4c1e3c8f4f47bba2c1d357886fe43688dda8200a1759098209860773a3ba92954634218e60a4e121f0b5316bf0aab372f12990d7d1b850dc4a19a81a940d6b06c906bdc1fde0bab4a8382ead176e9b750d6f8baa86ad81ac817548c870b710f9607d782ead36f487410d71a1a99369e8cda02f301b2832d43fbc36dc1b75086081d68d6742ead0d628d674669033681ad40d7f36910400424c22ead180c0bce02f306d7508dc047005afa1ab11ab4866a066b81ac80d7c0d4b35831b57058ba35290cd406b2086099498585865810d64866a06c9065a8669151d8358a451086642ead0d488d4a4669019a81ad406be05dba18583114311d1af686be46bf235fd19a4066a066b833680d020d6a0685035280d580d92035701b181a760d67086082e9d17548b930d7186bbc35ee1b09455583e58d944294c53546c940b708c860cb50bab4d8e816390ad805ac05dba255c1d7e42de0800849845d5a6c303626846e023803afc16be8c5b176f049845d5a32693574849e43120312cbeac2ead0ad80fef176f1af302002126117569afd47f786b39176e846e0238015b018b62d7e17568c9a42dc26b9d0c480c4a1915040045d5a1598159e2c5e09308c9a453b814f0559c2ead17640bb335d30400458ba20c858dc3269193e075a3575071e19550c5e05438a3682002126108840444163706160300018890b708d7e466b86ae826c026b854dc30180cd406be188f0bab48a2834f80d480d7b056f1ac0896526ae91e0c658219368d9646cda365c0d9c0e36071f832a92312633618f648de183e14770c45065a45ab8b178d5d8dd68288192d86cd0deb8d2786a14356c0f0635030400424c22ead15560f06090684988342c90ef4533814b814cc0d7b435f235f919a4066a066b835c81b0c0d0a069f835281b2406ae0d440307c170e0ba7432d22e4c18ec049e4cbf81029351e89b205dba316c2dc42ead0b708c5b05ab82edd28ee0aee0bf10b9205d3a17042dc46938340c44ec86c4335c1afc5c2a0800849845d5a483424c41a164877a35ed0d7c8d7e4669019a819ae068106850343c1a7e0d4a06c901a280d5c1a580d2c82edd2890049e42e20307c1516065a4cbf81029136409d644e9a4ecc0b709766462f022684c9c1838cb6416d834a2860e0d29217100c545daa2892126217569a4c176f0d6a46690307c8b741261175686160623235ed0d7c8d7e46bfa33480cd40cd7066d01a041a660d4e06b9034fc1a940d92034501b181a761a2708fb2136017dc09ae06452512509308c9a449981710174e8b92054d832bc559c10010930840204d902bb815bc05f844eb2190408420b3b460f82e1c1726058e432d2254c24f4100109308bab4cbf0307c170e0c4745d3a35ed0d7c8d7e46bfa2e4c19a4066a066b8336819be068103440345c0d200d270699835381ad40d7206c3034281a1e0d2e069f835280d840d920339033f81a6406ae069d812791516065a4cbf8102933648aa70ce722eb80c2c0aee0cef219040bf089b3026d0a9b8ce8a13680bf08a4b0ce9816e116ae1766458ba2258166466422792197d0c610c76054da26cc2fc4100109308bab45dba18b80c540c5b05e98145018e6058e4a3b82c5d1134094f05990278c336e05b8448fa2438084c0a0a153704004211021181414052815370bab4559a3218333c0bb7462d82f4c0b1c9477058ba2268165e0b3204f18282c0b70891e052f01238136c10a217568bae030b02bb83312058e458ba22581664198f02fc231d914bc0521021b0428826d0662d27920c5e14d50630429885b8820022d5c0c608a5b0519031d812ae85f84589821282ce41130bb34193864d4100109308b9305cd81279150e08eb0559a4b6c12ae844c02052132015dc04da0519a291c2fc4126117568b8705d3a2e4c093c8a8b032d2316c0bd405b849d989d782002126117fe1949494da1804180c0d6a4669034f80d4806c80c10a30e825948b8705d3a547428ee9446458da20c812a6528a17569912430b030e8326884004866235a919a406a405c3852112a3a1477441914d88200a24c908e20472024b0e8b886605b88c8c22f380bcc1823466901a90170e51de137413c20a8413da0bac8d964368246e11b2e06d1037501c4009e08bfb0bc90400452d029b80f188a9602430294912ce884a136f1916175714b31e4d0bb74302235a919a435ce170e0ba745c9862c4304210cc0c1ca289c31b83fca199632aa080285d642300118822ae18ed04ef2283831fa8ae602b911538c7ba365c1bbe0df704fba23485854100512648d9603700209d094c84520240827dd22ce20fe0802893242eb21ba91bac8d9706cd036580dc00e1b03690209d094c85e4422902b9c090220fe0a7414b331b3087e0efd0fee03fc01fd8c6ac319c5b343c1c1f2e0f3e43ec01cf0c674278926fc27de1d6c63320c6419322f4017a50c639887838321b386ebc22bc0930893245d5a307c0c448d7b466901a041a2e06900a32a127913c6095304a705ff4094c8bb745f50282808c43d5a093086110311235ed19a40681024f22268a32c1ba92ee61bb20db0978c4367013789bbc175919368c4e0a62a3d6d192c89bb071d2411c27844c20114e234e080289324453812990dc086e143712365c1b3406ce0375037981b36082744dd853904ef412b82534100109308bab4af8a2dac286a8cd2033401a04170e0ba745c985195093c888f04a9811302ffa040a45dba108017cc15224aa28234d1ff607d126110400424c22ead0c2c0c3a0c25a1ac50d648d674669019a819b40668034081a181ad40d4a06c9033c81afe0bb74a27a2e1c11261402044b05c41081488cf424f25118154c042212cf0bab4c2082edd179c05e60c11a33480d480d7b05c3978286b521ad919a40cd7068305f242ef6511e16ae2b7a30408616061d03f3d1756980b46b5233481a7c06a4035881b20170e0ba74a3ba2ea92a3a144645e702c6d1516044c2945147505c394848a1b0d6a8c05a35a919a40d7b03112307c7e7c22e815de1672155c12c94340a341919a40cd706bd81b200d6c129b0bc1879082d413768bd29206894d8f2685c993e9886604a6c79744f0c27664df2080285d6483882c290b0885e442b882bcc413c2ead179605e60311219692ef81afa19348d7b2f590400424c2326927fc059a024f2227c174e84b1045b8170819660ab3420522b6c0a6009ce0533013a011ee20da299237ee253697ab06b521ad91ade8cd2066b819b819dc0d06066d97a984a78b5f856f8b0782eb2326d1bee8dfb46cb8367c1c36071e071d05f202f245f0424c432a92312063c192f040142eb22bcc17f446e608b413fe093d05d642f2254892f22386e16748b3644258aef84992326d14fc0540078da1f452f4a167f44dd813c127f6284a1b34381a0cb0188a2536923b27551795119f05d445d522e4c9f5c1b612f1895504367013809bbc17590dc086e24b8da365c0d9c06ea070f0278909e0899721b3140208d108aa295706e04b8da365c1376447e0c988c670bc90a8f171f05d646d721b611b2e06ce070d8375c2e9017920aa032aa183e54321756951d031122c5d0c2c0bce176f066a1b250cee035201ac4119c88960a1da18581874511a1b2e0d9f038f038e88d9435ed1afe8cd2066d0359ca1342a2c32d42e2c65dc17000b902e9e08008bab44aba163916b40bd328a104004ba68bab82ea22e4cba2c2ead14b40a76029d029b814e40ed7478fa1ef11ecc93b304eb2275d09b0098e176f061805052167117de084f15df099713c50c7719151427188d0d7b4b72a33489f5c12044adc29d808fc092f44ada36ed1b34372a21980c8e455793f38200a37dd0df88d9706cd036581bb606f00413a2658b46c3a7c0eb84c222e5024ca126488aa045383f481f1e129a0fdc0f9203f323efd2610481a0b50236a1fb487f607cb83f3d26104352080286e043712365c0d9c06ea06cd94b88b4222dd81d9c88c71db50bab460d8541c623c2e1cb72c5c20b5d44b242ea4307c623c28a8519c100512648b870b7285b7917cc0c2e08ab85a1113c490460375237591bae882746cb836680d9c045203700376c0e3c06f006f905a340fdc0f9207a9a462426100462025322a3c15948a0f13ef0d7b46bfa334819b4068106b384b245d542ead2d968cd2034081a881ad412c9058702edd1754860e0359219a81a940b1745e7015b0188e8a1a2d510bab435201ac417548ab20964a34191a0e8cd7066d01ad81a8e0bb7458701838162e8bce188f16820b5204b29175686b1435925a3c19a4066a0b5421a881ad40d4a02e082c38176e860e02b60b178b4222dc80fd888c70f55040145f30455c13c49046037523759104e8d9706cd011481bb606f02d270b87060f82ea9251e1882170e0baa4b4785a38b4242868a52c3f6912648c9b446382d3c11b48abe04fba15004f3c2dc87f1c3efd118e1ea215641437259314b00dc107f82cf70ab20964a57e8623410050bac87f60a7785419104e8b6b06cb21b311b368d9706cd01b380dd40ddf037c0382c0e300e36070501b880e000e3f04f1213c129c6115742650265c135405fc04df82f9817f605fe078305941168e0b4a046b211b111540f8f261109324b1e859282c2e87c40b238faa849923e781fbe918909840234d115408a704fb02c3c094c8aca44b58b4685d5a32690c380b9a0597058750c480c4a0625818981f3c0f5a43e0a3dbd2610054a052d8234d08d88a4e445502d491a5e87ea45b902dd819a40fe747712355c0b82047816bd161743e204c2011a688aa065595e984992326d2bfe88aa046b2234d169c096e055f04c210a8007a643d821ee91f2489fb450d0296c0a940618060d018891afe8a87231b0b0f0ad5032acafcc334867dc33ec248c4838340c5785165c15e943d323e3d143406180af805294965418701734096e04b9011b11da68b7616a5061c05cd0462426100c934236231bd16e42d4a12648c9b4ade8576d0e6215b91ce50f960adf02ead2b6215c70ae502edd2b9c85a145a78306c0c448a1a0f510f5343f3228680c1c188a1ad48cd20358955985d5a2ac82592862246232341917960cd7035b0bb78ad9957784992326d1d3e0eaf465524c202a9288d345cb8229c253456c41836567e1af68d7f4669033680d020d6709649559824c232690b780b7a05bd81f300fd085d24984053e1111e234e2aee8f960acca3abd0b428b4f1d550bab4ac6225b8156412c94469a311d0d02888f05e7033482afa86a428950bab4aaca1ac50d648cd2033501a881aee0d4a05870555114340c4745e7050f00fcc8fbe45a785a1866901ac4965412c8503c2ead176e8d6a46b5a1ad919a4066a066b81ac40cec0691035e034181a340f9604f1855890c300e9707a924b24965410012aa88a1a0aaca25bc155412c94503a202845dc1751175485c805c3854cc3f34326d0f4c0c32432f0caa8200a36b90db08d970367036581bae52e20bac95270a99a17f0278410050bac85dc04cb8411813c4882746eba1bb12a32845203670367c17bc06d8071d0234d0ac81932080285d64a912549c13c484f044cb017f8104e8b46436623668705418701bac951946cd038bc30a4175922ae05e444f12447470dc1ac41af60ba742cc06228200a1ba91bac8dd746cb836680d9c0d96037801b60104e845204cb14b585d5a18890c2c0b8705dba179832d410050bac94ef0413a36591b2e06ea04f1213c122ae8bfb07cb91b885872334835142ead0d6286b24669019a81ad40d4a05dba183858dc24c91936845204cb027891bac94e046cd014f80a8006f013ef09f2142509e24278213788abc10050dd48dd746cb81b381b2c06e0036c14c88866218081ad48cd2069f01a900d620b1745d5216d856f421f87d34433116de0d6a48ea8baa86cf8e3a8413a4c2008a4234e080285d6464da3138189e0f46464b238d91c748d9706cf836580dd812cc104f082744cd85e484ff22af8469c21f83f0c21f8755c386c2f24365c71b41e800f34076647a314a6898408d3828801448797c21f810f63b5e12f446be1ace8cda06bf9434856f22d5c32d43668378427ed0ab4142a08008bab430c01858185e0c3a0a27a1eb1176e85e605c3819691f8e8aab055302a2c15140a87043f0226d0a281469020101f01136e45be174e8b9302cc02c6d0d488d4a4353233480cd40cda034081ae80d9450b2174e8598162f0498434082e1c174e8b9302cc01279162e895303532196919b41b2a1374054e027824fec509c100109308bab43408307c0c4486be4335034281a7e0d4a05c382e9d1754858e45c982f38093c8a8b04aba16b008342b7a17568616061d02edd179c0b870b1d049e45c982e1c5d3c126117568b9302cc012791a0c8cd7035b02edd179c0b87162f04984a19a2e4c093c86814669035ec183e188a174e8b1602c501889167493e31af70a8a09ed0498424f24fac15161407175513fa17570400424c22ead0cd006810351035382744040a42c304fcd108e0b37435f235f90b388b9303350335c0c2c13eb024f236480d5c0bb745d522a2c1836065a462d818a82dc42ead1874065a43210179830241001093088b2022d136382cd02e285d3c17d0577c4474379416710c4485f405e58bb78679a19b80d800bab46232311d0c2c4ebe09308baa44a90926828507ac824c21a041714127a254835ee0c380df7038a138f89eb046886690d4e828a05288200a24c91bee8dfb46cb8367c1b2c06e006df043c4413c4b1433441084467410010cd0040a4961a10849d6c10050ae2041c0585224bd1bf68d9f1b7d0b6e27390a660962933886fba4334413c19605d542db89cfc1ac51ace8cd2066d035a81afe4e3a08028df746fd2365c0d9c0d96037001b602140209e23f01002093c90090d6d0c2e060d8bb782910a2a846721b010cdc33ce0800885f0219040a87032366837e443c0413c1c0921fe4c2208008431042f040a8334233480d6205c217550c1226d9093245b981609272884ba04bb84a68200a24b9125e842c047f882786098b0a886612c3853b1376824f211d8493436686ddc32690b6c10cc0623a19586474100116dc09264249223bc1216102a0de08d9a1bad06b14669035a825364d7a19ae33fa1bae13c216ec097a084d92df86b3a33681afe4b0e11f624be096824ba092484b00ba90adf05b90b0a8200a278909e084cc04df08278559a2918515412790890102a0802843c0439082785d5a35991ace8cd7066d01a281afe4d42175686784679a335c0cdc068a03600275913ae8c474623217d817a42ede16dc0b8617550cf326790400424c235a90d6c8d6f46690335c0cdc0cee06830336c119e846844490112894bc10011756866806b504b0d1afc8cd703450275d13ac898a04c58102913642ede0b288b2a456f93208358a359d19a40cda06b5035fc25364b0e0b800fe645b70baa824f223a849341261111e125c427c212b80a88127a1b2c9108125f0827423082bc82d0c1261126488af046301419094c854c04a7049e897d8932849924be508c20af202d0a1c111c148d9706cd036b80dc2102944bb012f025341005126492e90814a25d80978125c025321b810dc48d97036701c081b36059442b888278200a36b91b5e8d9706cd036581c0c082742b8822982ca41005210210b0104f05711615049846bda1af919a4066a0340834282592049e444d09578200a1070107604fe42af09fa84cb09e28463850a85c38baa824c225bc0970127a0d028cd206bd81840623c35f919ae1a2a0a8404c4095e0ab384ad84a6869ba34e919a40cd706b501a282536274e191c92921afd04984347034dc09ec8ab3427922a581a36849e466d0d0786690d3788a20d3785d3a2e4c24f416e05d5433480d440d4e02c3059c8669019a81a2e0d1e027909eb85d5a180490bc19a86a5410842054127908b0102a23aa35aa0d6291d41acf0cd70d8d095a16cf116d09f10d7f466d0d67866b8d6684e9a21184ebc2898144e134a151e27ee144e278a19a406900a0d0b0a46cb8df78923846240c9886341ebd040144992175919368c4e0627831481ffe87b843e1249c4125c9225125f040146dd236ed1b7e8d9706cd01b441b2c0deb071d8209d0c9488fe055f8a3e88c3108983342336d19a4066e06bd835bc877c1005204624ca23624226125c885b46dd2365c6d3c10050bac908642362365c0db08e1b0367017910dbc0dfa05ed824b90858160a1936918903262325d0c620c7a1955040045d5a1360135e0bb74205235bd0cdc336e0d9c0e3f231305d64368248880da207100bc9040045d5a10290cd08cdb4669019b80ce00d1206b7810d0176e898b13af0913047d823f8810c326d1b2c8d9b48dc2365c0d9c0c7a071b038fc195486310c990c06176f09324497224bd122608fa094d0dba125d116d1a270d6a176f0cd21af70d2f434c233480cd40d7b06b590ef82db118482d4022a846d42d3c118e11b2080089720559a34dd1a748cd2066b819a00d1409d6421802198205447b813a68d1243452334819ae0d6a06bf10ef82002479421de8d6a46b7a33480cdc0d12066d91de8200235ed1afc8cd2066b819a00d14040a420b09d686cd06d282eb218700bc88c13470da365c38a43348358c334819b40d6a06bf90ef84cd013300bc884e0104f0d3b4623a33686bfc2ead12e40b6f0559a34dd1a748d3b46690335c19b40d6a0363035fc176e864645f58c468413a36591b368d970367038d81c7e1189192f0e1b4884092e8200a175923340b7604f1244ec0bc8899b05f10209d1b2c8d9b46cb81b381c6c0e3f08c4864c8413a11442534209d08a427de16ec44f217568d37434e233480cd40d6a033a03478176e844e060f09ef86bfa2acd19b434ee094c8462221f0c9b4667019986554407870f445b06afc3168146c9143191d05d642f22453c8bec365c6d7424c90bac85e448aba1c391c3c846006cd01b3811a68de603710229c13e4443218e6293a1af6311e0cd4347a0cd435ae0998099a22a7111e104f06ce1c3d0de243670da68499236b91b5e8d9706cd01b800de004a6454789f785d5a34bc1ad40a4e46390bb78200a1759132c09970413a17910da086d10e210dae46cb8e1b854789fe84992234d142c88a7054f84a68201044e836c08da85dba33486b54362d0cd434ba0cd08cd20ce109eb427b2184422744404897c100512648e1b470f21c411b2e06ce0368836b81b7406e2036811238200a24c90dd48dd743762365c0d9c0d9f06cb01b800db00dbe0413a24b9125e841c222106ea09e10d9646cb86ea827b2311d1a3c866a0d7d0c4745e78c8e8697a334834b4129913ce8dc646cf8dde847d10c3849921b800de404a6454f8a128497a386d1b2e36ea185c0c464282235ed19a41a421b2e1bca0dd4906346cb86e08499226ec08c004f04469a4361114e0e1b470f2365c0d9c0dba0371024b91224129a21a62eae0c2c2ede08028dae436c240751b2e06ce06cb0386c0dbc0dd7086c024b9125e84f0441d8215c413c4354413c1ba82774365c1c36436209c017920bac8608030305e484dd84ee85a7102986232311d0c2c060e176f09bb09e10dae46cb8d9685d5a18000c042ede12648452041fa234d11f40462094d04a6425a08d3824c232690b780b7a174f0bab45dba17d809d489d642980993824c232690ca00651093d049843f103e2c24f41005214a092f436f236f90d9c0d9f036c037ec11b4883a16150401420e0107811b4908b16150932446d211b108a808bf094d04014848024b90dbc8dbe43670367c0db00dfb0236221582c24100510a6042c0236216110db086ce1bf505d64607030282f2410051b5c0dba02362214c497436591b368d970367036b81b7406e20497224bd126488da4236212b00968129a16940611188f05a802b80b0a8200a175920aa8d9706cb01b801c360827483182789181e0c0b0bc9040144992375d0dd886ce06cf81b601b7c092e4497a214c122408d3425604a68200a36e80dd4092e44f1213b918160857082308278245026f8125c84ee46df2367c376417591b2c86d046cb81b440dd4071004f12303c2f2410051b2c0ddb03790209d13cc04e102300a128453023f8125e85d646dd236ed1b2e0d9a070d81b480bc88aeb107f04014499211b111b4846104630229808a8082742532366d0d9c1b8a0bac8dae436c2365c0d9c0e1b06eb8278909dc85fa030405e482eb2326d0c14060c027e07a18200a24c91114088b11a70cd71a0d0498479983cfc24f41001093086680340810291f64127a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21584 25679 == neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21584 25679 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 107)) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 72, 86, 97, 106, 113, 125, 128, 145, 193, 214] := by
    by_contra hno
    have : (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b36 b43 b48 b53 b56 b62 b64 b72 b96 b107
