import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 44531361898505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 82209907429036952849072140)) (.fork (leaf 79724190736521) (leaf 97316511015053))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 119307280507029))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 119307280490633) (leaf 119309428007061))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))))) (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749201) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56628540203047) (leaf 56628540137479)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005338427527) (leaf 127005875298439))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 22542605918217) (.fork (leaf 31338833174537) (leaf 31338833158153)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 131404458746023)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)))) (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453874649108426571926) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719513) (leaf 106115288703129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042086981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 44535120437257) (leaf 48933166948361)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 128107668906181) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (.fork (leaf 59929625501773) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232238784583)))))) (.fork (.fork (.fork (.fork (leaf 61029271347279) (leaf 61028331806735)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 131406606491847) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001))) (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804250415303) (.fork (leaf 122609976533143) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 123709622509721)) (.fork (leaf 123709622395033) (leaf 138003542139035))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 123710025212121) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 123709890961617)) (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 7181459523))) (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 70926084202605)) (.fork (leaf 62129856946257) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 66528440393785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (leaf 17114816731))) (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (leaf 4292907))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (leaf 4260191))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4276583)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4563499))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (leaf 4456879))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (.fork (leaf 4407767) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4522461) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4473319)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4473335) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))))) (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (leaf 1597459))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 116559910174766) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 14698315828) (leaf 123157382692916)))))) (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 123158993305676) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))))) (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x14fc8fff2319a12f41cee075a03be01e211e2c078e8b670fff230d214800e84074403b081df80f7807bd03e281f191f1e07c807cb03e5c8c400f7f5cf8893ddf0041f39184c0a7f42e1025dc856ae8528be085b9226b012258c208937074703a9885b48c261d5f0fff2303a1d900eda8edf0773017081d9c8c277c010a7e47ff917b08c028c6f22d987f8853f23ffc8bf20fee03eb013e08ade8c260ff50a7e62e3817088be407e203f28470e1754f8a41ffd16f20bc2c5bb22f322f780c2a07d807fb829f909f03bc68adf45e44787c5b0a18f810051ffe45da420b01d900eda8edf0773116ca15643ffc8ba00fee03fc01f581f5c45b207ff909a510fe1f860802c5c9420a83a3885b48c2721558749853f317191f6d16ce14fc85e162de22f7c18de0ff6027c115bd184e42ab0fcb11a38b510a7e47ff811000e700e76074f21d440ea804f88b510a7e427c457d853f23f9c09f00fff03a703b5c0fe487f522d023c380fa807d507f301fd08ade8c27864d040062cd210300f14078d15c0456f82f03164d0bca0fb7225981f917c521ffa0800c58d420501d408ade8c261d5d0a7f42f03160d0bc607c903ec825dc8b08be290ff9431e0fc5457c62bf915f5184f15c6080088170613c56f8200315dd102e456f46130774a22c115c92384a71502e14024a2b7a29f98adc1f768ad515ae0a3a0a7e434044a5845f45678244a24dc1cef0c0614fcc54d43400152027748daf436ca1a101a1e0d3e068701dd48aaa857603c80d07951f224f528f10fff03fd2ac808a9c874603a681d4628dc1fda185c10011ffe4541440b01d8c1dac076c476f1150c85561d9a0aec24f5683d04014244a3ffc8a688416024d01d680eda87702156215d87c0085ba0ed50cb747ff914a1199e0f1607f7b14a80fc68b5619e1450082bb1136df005148d1e1c07d521932f8a43fb43ffc8a244500628ea3bfc89f41e22708ab3588a3542ab0e91451421842f8a4862a85b921363e9b82bb05942185c3ffc0b3839a22282114287c7285a9214187e885ab016a88a0ac315557524f8a1648fbe87ff81e217c5c0b560f030fff227c113b91dfe0788478b0f8b885561e0608008fff020401d0c0e8c0e9e43a8913317c5242ab7c6b44e943b183df80fb444a589990fff2271216e4862ec4a66252a17083b6513751dbc07745f14909fe253512940ffb136a0b743f7a89640774226aa12f41ced0c7e1ffe44cc43a181df40f7c0f8e43e690c5d84d912d61ffe44ac453fa12f00fbc44c143c703ed8862e85b90218b99d8200312ed0812040a218bb12cd47cc1f74896e07902170b9a882bb01e40861285b9862f05768557059c1cd1112b9097b0c7e169e0fff03c401f581f5c3e39618ba15da18c4f8c808008a7f42f023ffc88b48556055702abc0ab0076403df01f500fac87d807db01010101e04bc222da15d8169e26f9053fa9be1167e07d1421c8e801281c89f703ca23e998902af48426806b35455511dd0c84065a436a21b550d08068603548355c3612b6da0910ba122232236bd0db08684034301a480d7a06c0036a01a500cb28c9622332122808f249521ffe05c9563d0cb65dc2a19750da88c9603420349c1afc3e020b6542ab1f3f3e29222b23ffc85903eba88a88fe7864d0fff2228b0ab43b6c3ffc889a07e1447f3dff853fa1785196e8fff1daa1104d0cd00bcf05eb03fbd0b840977043f90c810b4c4321214da167488728b761fbd0a7f584003f794c8e30e9436a21b550dac8dae434201a181a1e06880357035f80d8406c406d781b241b6e06b1035091068778a422f43708cf5513ee09f603cd30bc47a7429fd147c0a3f03dca1ec50c9c43d85f2142ab053f229fd1ffe07f907c70309884fe85b9184001fb561d2a6471d1a0e034741206d4436aa1b591b5c868403430343c0d100976043f81a780d440d4e035481ab81ade0d7e036101b101b5e06dc034701a740d4a0d57035d01af80d8206c906db81ac40d7806a121e821540147c0a3f03dc23d7d0c9c43d8026e2bb2a1cfc100114fc84c817d581035084c084f1b943657853fa3ffc879489f71c210b2983ccc1001091085e047ff90ec809b8c39f44cf8213886228418020d01064106e438403dc2269c5f200bce432007c8916be9f44049f05c9820021781106c04da0206a1098109e43a2426482f390c9805b5495226f000c501276360d0fff07afa13f21ac4100109108a7e42f0232d91ffe04dc44cf8213886228418020d01064106e438403dc2269c5f200bce432007c89186e0b5f432ea17250a6c04a10a950488453f217811ffe0a1621b202f3951ec84d2030081e9909bc0c674fa210dbd09c4b69802a00295c0b449e3148af040147ff81e6567d042294417a1b8408b2047c02b881b9821841781196c8fff02f107c8955a604d6461b842350cba86321cfa05a28200229fd0bc08fff0262820d809b4040d421201098109e352f03dc30cd10be405f404c78acd10f32852e21a110c003d34100514fe8cb7429c8cfa03904c2294417a1b8408ea07080398014290ce0323e0bc08cb647ff82f390998864c15cfa16d525488590033c818c83796afc10b4507f503f021d341dac07c5863705a0856539e77b6d07807cb105c2210a30ad53d1c3ffc1dae429e0fe505b984ff431442bb0f801f1cc3ab87cb00775861d04004206a50c821d43ffc0fec07fa47cf0adfdf4dcfad2039c3ffc0fc287d003f181f801d9c07e585c50ea685b50b1e053f232d91ffe05a2457f8d30418ce8c56083d21975157e2b15429683379beec30fc6f7c0cb6432ea315818ce861c375b0a7f5f0001f8c0f8007e003a4012f085c2de0a804885b91c0801f8811fc0a7e5f49a1a01f01c10051ffe0414020a83a7d0ea407552167216e4859e85767c0105c20e9342cc213f8749821c0d0790b741d3285848e8f03b281f680fb807d042e13eb4a159211a40e720760076b03b780ee4076642e11085114fe89771b3e21b810dc207347d47048961450b8a88554849a03b803b390b8509fe8544074903f181f940fc007e66039b0a2df01d0a44853a8fe703fa8170a039d0a6d0b7309ca14fe85e16131109fd179e0bd604bb810c40b4c421e84bd0489449b83a980eac05c20218c1ff82dcc274853f21a000eea0eaf15bf9098884c8fa861ffe078907d7109f83fd410c610a429f90d002e2a213c810c6135c29f91ffe05b903f6a1475627429f90a3c997284dcbe29098ba59416274adfd0b84fa4a0b741f127c72857607ff83fbc0ff207f220ff87e187f381fd6039c3ffc1f1c87ca03e6c1009de2829fd7c8242374553827d813ee0f4e43cd21ff514fc8c26028e8ae98845eb7c349f701b841b3e86d04368a1c940d080686068782efd177c86a206a7035bc1aec0daf035d01a800b8c05ce1f6c093456f7a2bfe14fc87fd461301474845e86e121149089c7a7418c00de40e2f072b0243d843e243a0dd406f52f8733d55f808f4cd0dc207b9437421bc82070adc60c28e6f214fe8a2f02a802a5c147c3e9b43dcaf904184c3f017d3105e1465ba3ffc83fe8c6f066701d500eac0772077381e381f2e0fb607fb017a017ae0cbe033101fe514fe897773c70fff05a7107cd0a40074203a201d840ef807bc03e329e9073da1f3a14fe85e047ff907990bca05e6075381d541dcc07cc03fc212f073da1ffa0bc08fff20ed2178c0bc8075003a903b7c0f920fee43fe29e91cf6c29f91ffe41ab433f01a000a8c054909dd236bd0d0806a420e521d0c0e8a076220800f8ea0d8b07000eea079013d201f7483840eaf7d3704401f17b7d183c801dd40fba0eaf1f17829fd13ee41b703ba40248200212210882044303a52511c39ec3ffc1d3c0e9f03b601db40f1102b614fcc0f6027c0100509128a7f47ff9053d104e0445022302238111e0936074fa207808240927024b106190aa20a7f451f828f808cc86e84374a1ba90dbc0dbf037081bb80e3806ec03790e88808ecf43a14fe897720c0a11996026ccde08ccb013037421ba50dd48dd6436f036fc0dc206e2037701bb01bee070007078389c0e40072d0379038bc0e2207260487a2439177e8bbe60ae229fd08ecbe4c1301015554908415d02842289d45bcb33c2f0c29fd0bc2857e42bea2db80ad084765f260980808fc85fe02aaa289c28443ffc81fa414903b601db40f1102ba080284896081a11b408dc08de024c81d680ec80926209e01da1785c1dd614fe8581025e01dd514fec13142a9040291ccc86de03783e3f853f222f80a3a0c26208221674822a076a465bae7c1299486f14379217181b7e06e105bb0383c0e4006ea15962c3a54c043e24033901d710a122fd40ebd0a7f43b521215147e0a3e037921d791d7e86e103750acb116ec3e2403350c3a535b62fca0eb92f1e0ed53e2f208009e91be5c1d800efa07be80e70a7f47ff81ce00e860e9e5f17812f1be5c100114fe8fff027b02a98154e054c02a8103790812040a022001ce00e860e9e453fa27d81d5c8a7e428e8309881be3b750e950581692f04014244a29f914fe85e147ff902e508dc0498024c81d680ec8076d440f824980eea851d0613027dc817485811cf824c1d0de286f246f3236fc0dc206e206e78389c0dd40718045381195165e953a76ea1da2080085e06041102c5097c097e03c823099dc8c3ffc81580e9f07c701f5a03d4100509128a7e453fb0225088a0446049b03a38124e3338074b227d813ee0465473fa1cf90dd28dd6461f836fc0dc40eaf439001c980a3a0c2605dfa1d310b9a8b7603350d1a1157e098f55a7407343df1021478701f460b02140e44eb3497820023ffc102c0817039c81d800ed8b9ed0ee90a7e47ff8e114708c0fff03fd23099f1dc100509128a7e453fa32dd804885c302e201714092a092f03f0300980b4c3e9f4391a1c910e4a8726436f036fc0dc206e2036e81bb80e380dcf0379037588050402942c0812f00fec851d0613100e980868550051f011a1119e9ced0453a20fc08b4041e1dacbd0e8200a243d121c97a85cdb020bd08ea0f5e5c3907ec853faf9047c50402f0487a24392f5089f704fb01e617dd41e9614fe855002a9028f81edebf0155913c331f9f0a7e434007f685ab0ee89f4fc1225196ebec0429281498149c0a4f024a024b80cc2066403e02fc210b3840141f5c07c2853fa160409780a7e453fa21fc7f3e8a2f02a801548147c0a3f07cf21ed51eae868006130ff0408008401453f232d90f8886421fee0ff790dbc06dd038c820bd0b000424022d015c416ec2f3b15692587967ee26e30206a17380da8afc802b0011c8106c0684032ea5f2909b8aad3029b0143144ec38fc0e46fb0608028a7e42070ff201e7e84d01fe8011a1299604480793a30fde81c1ba10dd486de037081b740ddc06f21bc83d0e9c062b91d6b14862e0374213650dbc1bf2080288df1fdb2107808d086e946eb236fc0dc4072003933ec19fd803cfd701886e946df81bb023b413407f4c0f27423b2375d0dd886de06df81b740dd273b6098c04dc469faded90d0c064106abaf55853f229fd7ec48aa704fb027dc1e7e8f2747cf21a0014fc8f9e4613014747f14090f4378a1bc91b7e06e103903ec2846f8fdd908ea07c447aba19085eaa8d5646aba1ab10d5a868403430343c0d1006c406d781b400d4c06ca68f104015fb421c591c5c8e2f436f036fc0dc206dd06e781ba8105e88a7022d04659f61a1b840dc006f2038a09890487410057e3e3f3e437081ba80e42072502342233d08b43f470417a1b750dbc0dd70378038381c4c0716072f0243d0bc285cd023b2ee9575588b2f601f0401420f020fc121e8de6437101c600af88b2f7e13040143700377c0de406fd070b038bc0e5007321b22a243d121c97a8437421ba50dbc0dbf038c81c700e5c072002c00fc845894082f42108173429ec3b59751905e143182ffa82f0ae0315c8e86e84374a1ba91bac862e036f036fc0dc206e2036e8393c0e400e2f03930d9150be285f902be22cb80b9aee9614fcbf0543400f9e853f23e79184c051d7d890400453f2df0d09a0053406cfa1b410da2868403430343c0d440d4e06b781b101b5e0d67035d01a8069823eda426e21065adec30fc27dc37c346cfa1b410da2868403430343c0d440d4e06b78359c0d7406a01f6c02c7815fefb3608008488453f210640892040d4248a94b8109c0a6e159404dc820021781161c88370206abc78109c056242fb04dc978f07c4839081c940b9a2efe7d423eb95f5d829fd0978f8de14fe84bc7d1b27a47d6f043178673e8d1f4da3099f01c100514fe85e147ff815640ab40f7e03ea83eb9082207d044bb8a31414febe2b443f82a9c9d7c40280b4cad7e14fc86807cd70489465ba170c0b88ee961ffc07de03febe9082f0a32dd0c30061a17238f4e83f3210e0184ed03214fe84bc1f45221fc73d6860e7d1339a90fcd0a7f45ab0fa01154e054c02a8027d869842bb9692f087f0200a29fd2062abb9037081b800dda0ddf0379038bc0afa857e57410da005e7a8a3e1cba812153b40042108ed0a7f433f04ee90db28d0f068701b180ffa0ffe03ef012f027f83e5d0a3c07e685ab0f96810fed52614fe855069870fff039e03ad81dfc0f0f03c4a1e301e3e3e2d43c8af8a40b841e0a09128cb74374a37591b7e06e2039001c98177e8672025285cd8344a5121558c10050912846d02370486858f04aeded9c3ffc7b6a1f86781c37dc6f05040042050f8a43a441001102e3e290ecd058178713e290f21079146133a5a83e82a315ab5415d9f11434bd6f9c868a036d13ba822e02d3c467c100114fc8a7f42f023ffc0d0006121c1ba12f4097c097e04bf813000e740e7703ac01d680ef8077d077f83c380f10878a078b01e340f1c080e025e0468c14fc96a97411399f7bff05d0023c85b4845f33e3853fa1d200fc60ece03c101f400fca07c003a483dfc12ee08be053f213e014fc8a7f5eeba2a9c13ec09f703d121e590a3a257b07ff8de09262eba091874ab29964ae86d4436b216040d080d0f06d781b700d7839fa0b453dbf1ee8240290e6886e103700a3654424f7242ca03dcc42dcb4139bc124c5d7412e7da14fe8a2f051f81eb54af6378257eba4c5d5c543a0973eb059c12bd829f96f04851d1cfb240290e68a8f851013c230fd308be1cdbb41e853fa15d87b583da707ff81fa17a001fea0b0205b0053faf48c7b4c84bc73d70a7f47ff8f5450aa00551054b8153874263d9c5daa07fa853f229fd1ffe0a3e051f81fe90f708f5f43270f5710dd086e9437521b781b7e06e1037e01bf80e040719038e0393c0e000e2f02c00d9157ae407a6429a013407ad8b7a40341a1a156f6c06840343013711a2c0d5e02640d95c21d4178508b839ea1c02217c50bf2e0220800840147ff8275809a009bf1bd20ded809b884c50263013200f32840d44e721091470c29f91ffe1ced1c0601e650f4c8c3f029a013406f58b7a46f6d0fff03fd2f3e01ffe3d2a1e99a1ba10dd486de037081fb51bce06f205bb0c3a545623c96184001b510daa87b847afa1a100d0c33f70357035f80d8406c40364afa38200a233d08d0bd29422d0379d105e86de020f2fd587ffbcfc8200a1225119e8468445b811689c5c1b751b7c86de06df81ba00de00dde1e7c029fd73d63d0d42a80122514fe8a3e0467a11a1261c88b7022d0128c08fc121614fe8fff04872243d724a89f71c2601e650fdaaca60ff504c6029486a682734160479200c261e7dbcf99c26380987ff8e0f1c04cf3dd12ec29fe797e3cba04872243d11dc08df053f23ffc701e3c961c9283d7d787c97a8437081ba170148e2f036f01fb51bce0b76032108ac461001a751874acfb84dc607b8436a21b550dac864e034201a181a1e06ae0362036581aae06be0360836dc0d6206bc1b3d0168974c6afab055b813710a0c8b5f4d75014a82e4c29f90a8405451e4daf2d50de086f2436f01b840dbaf0fa1ffe090e4487a23b8724a3c3e4bd421b840dd086de03f6a379c16ec22b118400c3a50f7086d4436aa19380d080686035701b101aae2b240a250fff07afaf2590de0902058bb090e4487a11d408e839250e73b81a88d1829fd1ffe0a3e051f81ee11ebe8c26053f232d91ffe064e1e2a0f1c478a28a56029501fb550e2af1e45bb0e8d00da8a6e30e068415d0d08065d42d121b700c548b3e0bc08cb65bc2099306fd4944b5bfb81a0d1a1c868943420343c0d1406a4035801b301b3e06d403518363c195c84de0320831fc6cbe0bce432ea1880189e319e14fc854515c603ffc0fdaaf3b1438abc7916ec06d4436aa1b5967dc068403430343c0d880d57035e0ac900b44afab09b906ea037a81005091288cf5629a59d9e1a0f0b80fba0eae78673c2e0f213c2d053faf0b80fec0977784d3c2714fd0489424e029f91f3c868006133b8483403c2495dca1839cf5c3099ddf429fd0bc28cb747ff81854185e0618030c8333c0cd00751076f03c580f9007d807fb82f3c17ac0cbf07f7a12f1e06c9c709fe429fd0c603bc61e012154873d2b2870370838bc1cac061473710fde59e10ef6014fc87fd43400e7480802890e4487a237c16ec30e94d3a81b550d0c0d5706b381af877d2082f5625211e80e3a8dbf5893040142b2811d4083c08e703d8a16310c84071a471b238dd0dbc0dbf03710379c0e480722726f0489436ea36f90dc086de06df81b840de0071a038e81bd4121c890f5de38127512cc04b1166d2c4509130c260ffb06dd5044829fd121c890f5c3ba2a9dc92c122514fe8cb75dcfa170c0b8805c5076b83c3c0faa066003318ee950e4687245dd101b781b7e06dd038e01cb81c6c072d04bb8cc9197bc29fd0bb88554176f0723436f01b7559acee650aac076403c001ef87448e89a080085e05dc2212f812fc077c03c501e3414fc84f8028e813711a7c86a1434201a201b5e0dae03c2a2dd834dc32da76f8852003a101d840efc07bd1d120e89c53fcedd90e8c076507bf029fd12eee8862ca00a7f5db623a9c1dcc0f1e03e60e89d56ae897714ff0489453fa32dd74ba8525029302938149e074303b001d881dfc07c9024a024b80cc20664025e0468ddaac2e9815be05dc55bf057c843fbb5382df34f98200a29fd0bc2bafd45538154013ee09f6079fa1f1176263b291d97a1b780dba07090727820bd56ccbb3702f8a15900af8885e042f814545e3c8b76766305e14304030385e3c8b76028b0be1c5e901ed61bae06f006fb038381cbc3ab0121f05e142b2811380afc857c5d31a2fbc763686de0707039785a56baac1c390f5787278ec6075b61196233c8e364597836fc0e482efa0e2c8e2e438c21b781b7e06e2036e81bb01bcc090f44872ec1108ea0f575c392f1e8200a11d9105e89ff023e01ed516ecbd2214febabe42a901f11147c0a3f03daa3d5d74d2040142f0aeb4c0afc857c5d31a2fbc75be86de03740375c0de0072312cea233d177c844e0216811d8090a8b6e49e706dd1cd3a11384b3a86e946eb236fc0dc40e36039301631164e2efa080285e142b2815905b2886de036e81c081c9e082f42f8aad9908480bfe03040181849e00b7604f30cfdc5e7c3cfe0f88baa8436f01ba01bae06f006fb038380e2c0e5e10ab89675121e844e023b2eab10ac80c8f64b705e142bf2e98d6e1c71e6080286dd037701bf00e040709072781cc47514082f42b2811384b3a86e94375236fc0dc20e360379038bc121c94f602be254740b188adf02ca0b91c194c301708fd05e142120e9c056ccba7402be215900be28bfe0304030380c0c09e6028b02dd81e7e87b559fb84b4d09a02f4842641acf8200a10b410bc1140119f0e2f438c21b840dc406ea06f30cd6848741c591c5e86de037081b740dd4cb360bc286300a7b015f90be29b460c293a57473b03ad80f0ca7a405bb37828200a122514fe8cb6465ba10c4744c846d023703b7c0978076a4242a1bc10de486de0370839980dd410bd42e3017280cd28b76033b0c3a50da8868406d781975746c0eb744fba157853f214b09d9c17810d2a8d2e43420343c1b3e06d40363019650cb486400d620cfe05e7412f1cf6429fd0978df3614fe84bc5d6d0ba6601537825d0d21f49577a86e1071783959b33ce85c0f082b5773d92b771d0a22dd83c349e8dcf641681b42431f80cb486d54343034980d7c1aff42d622e3c4734167178dc147414fe9a63451f028fc56408ef64d6687799cfeacd595fb0a366167e07d159a2b356865b2315c4f6e39f40cbb335664b533561f7d0a7e464b029bdcdec309c7bfc10050912846d121f0c261be2b7829bed378299f505e18244a1bd5cf2c1f8d0b501fa60e4a2e5720a70a7e5ce5216701ffcb9db07eb2e68109f2e762167e05a01cc487e59cd0229f90d000c26028e8e0343f8418c00de08de6436f01b880dba0718072bb87c853f213e073860fd65cd02e6f90b50da161ffc8c2615588512c169ee67673661f96173c33de0802857e42bea10850514168d71743ffd281c10050858085e0b330a7e463783fd81ffc8680030901fc116fc1f1b5b4b90778613895edbc141005105eb2cd42b884eb837541d401d4eaa120b54e676117c257b683d05e1465ba31bc0cca075403b901e381f2e0fb607fb017a017ae0cbe03310e6280fca8ffe4309016f1a0f415d808028a7f43180e5ad0aa00552051f040a90dc206e006ef81bc81c5e0e56030a015f90afab9750242a1085062c10050912885e0417a20fc08d08dd6437101c9868402efa14fc8a7f47ff8e3d90cfc0aa707ff2e3f1720c090f446f8e4942f50b91c437421ba50dd48dd6436f036fc0dc206e203f82379c1c4e0720071788ac40e4c2b7007bb23d990a34064205bb01938195e86d4436aa1b590d080686068781a541aae0d67035f01af0726e88e7131221604dea4122109128a7e42f021275703484a904b301060092285dc4295017180b9a850645afa16040bec1586091286dd437021b780dc206e8037a8233d6e0811a214fc97a8437421ba90dbc06e103f82379c45622b7007bb23d990a34064205bb01938195e86d4434201b1038a004f85e3d0489437821bc90dbc06e103750233d08d0b35a0258938f848721bc10de486de037081b759eac29f914fe863007ff21a00715a38dc0487279110de086f246f3215300dbc06e1037101ba80e4a0718072b82ef90c28057d492aa2cbc3bfc119670ee38ce0487ae3011bce86f5436f01b840dd007f04bd4213d86cb20c265e3d0630037821bc91bcc86de037081b880dd40725038c0395c177c86141c29057d853f229fd121eab7007b3228dc716884f604fb83cdd184c2ca60fe104894bd4276801bac849d437102598d78ce2ac184ce29a14fe86f24370840a913ece1ba09128a7f431802439121eb8771c410e22c711e86de038c81c700e5c05801c49a317d13ec1da013e31f008200a122545962c4a42c706e8071301c58708098921bce86de071301c581c7e0723131222efd11ce17360c60387b46f3a1b780e2c072a030a2e2e9c38aadc009ec1c8870eb06dd484eac4395b803d990fe08b765f0f0489593b07680ed4c12250c6006f04379237990dbc06e103710379c0e32072e037501c940e300e57062f82ef9177e861402bf215f570aa8b9602c50451024ec160045960571709d04014244a259810bc138f05978465853f23ffc1d3c076c1c228e1090d001fea14fc8fff028e87fa87ff8e0f03fd41005091288e7020f115287ff8a2200f4cb83603f0a16f1c08415d8701e0a7f47ff827dc0f328fff058f01fb516ec381653238c3a50c520c56036a21b550dac868403430343c0d880daf0d7401a940d9206bc1a3c05a28200a12250dba0de7508b0fff03f6a2dd861d2a7b7184034b3821c341e87ff81fb516ecd96208b812bb119f0fff178f07ed82be253d80ae20b2e3c19040142f0aa3790b32860a02b88d4b409b205f14417a5474603a84cd55af0a7e465b213400a6836960a25a22fc08c00685480f01a180cba8d4f20252ba91b480512d42c486834342aaac43e348684034301b300da80d9e57a1044a0b1105bd05bb8fbf9be2829fd6faa8aa705ab2fed82d30dedc14feb79e1faf2158437081b81bc94da7c65b429fd6624de7e51002158480501b8456be0e2f6a870a7f5441b7bf8637240f00c38061e4a5705a66f712dc014fd0400462b8d30469e234e8081b37a142c0b798869f21a810d080d0f0351035380d880daf03688d304a3e46b3d131e04c604c7050d928240684083d12ca826481904231e6b3e6f3e0b761f9d0a7f55dd2addc0dc20e2f1a9921541a4ec29fd56be2b295a5c21b840aa00e2f0e33354382f0a2e98177c87234392a1b780dc2071e071f0393c1c5e0b576d070b3e1b50944b8244229f914feb643433f015340aa40aa70805239991cce8734439b21b781b7e06e1037181ba00de00716039501c0c0dc00728037b0dc090b383710427c81684167c05a002188d9286eac891f03ac81db80ee207744b2801da556e02fc00ebb372503ff01ff00f2207ce07eba1f9957942bb943f8a1785121e890e51588a2a511be08ee07bba9930289684320341a1a150d128684034301a281a7c0d560358035781afe06c306c78d9b44e5805f1453f217810be4056405e72da81134e05690289216d50a800536360d371b478b84c110da28d0f0b2801fb90dac065a432134079b8a059406e2eaf414a3136584487aadc1b5e429f90efc0f1e028eb6589b86ad079b33cdb682f0c12256e06b41e03c1221fc08d088cf49c9224390946769a51b2a2020bc08cb65b79218e00c720771078f03edc0ffc8656436a21a100d06144b1a0f0db703f2410010910b6e242350235811ae046c048f81d640ec6076e020181018122c048d0218a8709b6da3c5c0fb208be1a0f01f89566adb262346db660bf0323e6d8836c81b6a2d078518ad99e14fcb41243c8ad0780f048b56180301de12c40051d1627078685ab2f3d83bf01ef4683c30071eff36bb43bf01ef40f9c84310487aadc06d2a08df4c0f04311b420daac087036b455df0d95961ac29f90f0407e651588adc00f6c87ad47dfa146178f410050bc2855902ad01f490fbcb6a003e8241dd6d2e7c566caa17820b50aec20d2a8d2f545781a100d140d9f036d1e0b861f84e48fbe1f89917506b0853f21468146e07b4480d8f568a25a1a0d1a1c86894f8d21a101a1e068a06cf81b641b1eae7a577cb0d65562512e587eadb2460720cf853fa28fc121eaf47121d076313d1876682f0217c80ac80bce42be2269c0ad204dc4302a144941ca86320280b65282f0a2ff80c0c24f0169f8a2acd67c10050bc2863002ac815680bd205ec180407d0853f232d90a5204c602a525114a23459415e2cc200a25c9aa0200416989eb41a253dfcaab465770488453f232d90a800535029b01245457e1976080285e142ac815680af81f420afcb52d0afb040142f0a22f8683c357f441701304098404c3026201d640efc0f17078f01040104c05ea02f681e0916ac362d59de8a7e853f229fd09f0087f1ae209c5842b086e103768377c0e10361303bc2d8546b0e93924f2222a5814ee0539022e0768008fc9a8f56670a7f454bb58a8200229f914fe89d61aff228f8147e0791477ba1de90d00308019f7014d009a01acf441b01318081a84250bed145b89c9279113b4008ee03c3211d913fe35ed5af021b110d8c8684068781b500db213ba187487918244a29fd196e8eee4e5c815553c14157e02842273d093a8671097614c09ae3012250f0cb5d6077ba23d8093a87914b2788c05ad1c29f91ffe05340268050550d080d3e06bb8367c359ea8d844c7841e818ce8c3f1ade05a2853f21a003c8c29fd153c055004fb027dc0ef0b5ab1ddd1e88565105e0462b8c03818ce8784430e8aee9179c86e103790243911dc14154342015b01a7c33b3359f0a7e43c8a1a006b4686d1468781b5861d21e1a0c600b1e1594a1b840e1007140717839580c28057e5ac921b110d0806d4032d29abc0c7ac9721ffe28d842b4216040b448786435e24689874c117009e495ef119f0a7f538b0155508b82e47462f0a310395a233e0910b573448f81d8c0edc077103b322d580ee89650053f213e1938c10050bc2b45f1aa8a15640ab428c503e82ae5d594c122514fe887f02be24ebd0e2c8e2e4717a1c610aa009f7036f036fc0dc206e206f3839981b9e06ea0392842f51bcc0bbe4487a12949e1429fd69f08a2f02a8015386a548b561a610856138cc06e10370038bc6a6404014244a32dd56929f0042ea817500cd28b97024ea379d0dbc0dce0374011a1119e9ced5b870401593fad1b57fcc58790c9c9c5e080285e142b82735853f23dfc0fc43525434007e6853f229fd086204f8051f028fc0f6c87e643d6ac20067ee1adb1a8222758681c34f5495d87c0136fa28800200a32dd08b805d502ea03efd119e866957e401ba1607a86de0207149a8200229f90f448534026806b3d099004c60206a10944dc4516e61009c7a14fcb467027c34ee853fa1e891f7c89f6681d040042128213c2c9429f969880f7f03f101f990d00d39608008837020c858985a7829fd69a20fbe55bb8aee951b206e11424a2a7813ec09f708bda1e890f2c844e081781ed967ee2f3f5e912b1c146c83efd61d2a647036a21b550d0806860362036bc0d9231ff550b0b561a5c2ac7159ac1781196c8c3f030f0187009ba065d45e721348b8fc29fd5304854c04fb0d275a4bc29f9196c86d4436aa1b591b5c9620434201a181a1e068806a701b101b5e06c9036881a845b7c065d4633a6b3d14decff256ee2bba437081bb40de40e2f5e790401465baac705652a0aa144b81b840de406fd038a038bc0e64090e4487abd1c4c48af5442070239c0842041e1158a53d856908de7426c01b7835508e3f0653219782e6c29f9196c8c3f0633a315820f4865d53b5a263c0a58058309cd0b9602c50113823002c510af9122d26310a7e428e81464146c07e647b3a3ddd10fed05e14fc8a7f42f0232d90c700639031d03edc0fc88b561a20010c4564289f70a0823cd968280a7e43ff251a50d000656436aa1a181aae2b2a03790406c121e87b2446faf55853fa15400862103143708377c0de40a7e453fa28f80ffc94690340019591e9e86d54e3d81a18177c8bbf435f017181fbe84014244a16b90b5888df055b81215275e885e04b302db823f41781196c85761a06218e01d4e0771682d2b2a20373411453f214743ff4ac75542c10c5440429f90ffc8680377505aa15bbade6853f2d0090ea0076e027c340695b807b0853f2d00d0d001ff23eb24c121ffe33e3074f01db00f8c11a367f7063250990a7e47ff8cf5c3fd46f2c8f9434f90d4286840344036b80cb4865943268325cd7441a8535c68688063f94f283170182027ac12250dc0948f437081248c11c29fd09780b4f19e90c7d0603e0ecf03e0829f909f00a7e47eba1a000a3ac1fe091286ea037a9b33853f2160466a88a2f0547015200a82054419ac0cf1914fc851d0eeb33c3453f214747cf4cf0114fc851d0ffb33bc453f214747ff414743c8ccee514fc851d0fed08fe053f228d80a3a07f14757b3a582f0232d9187c04e102762353d0d508686068781b140db00d9705e727a5032ec10c410de043404db826d80f9c07740a3c21a0d1a1c868943420343c0d14068d035201af41b3e0da6035181b641b1e301e19c10137867069c87461f01389573c861d044b215e0191c7c32283c76a2196c9478496421a0d0d0a8d0e4344a15e00d080686068781a280d2406bd036001b201b3e0da6068f8353c0d4606d906c78cd9918ac107a43190aac832ec12211ffe0c6744ef213b108ac84dd42450c2f4187c05c9047327368200a10b089ac29f90a3a3aba63b22b7764c90a7e59a1211000e700e7603a181d180e9a075103aa013e014fe843119a28ca31948429fd154e32f12015333a1994a11a40ec20a7e43baa1a0009f0c1fe0e720744666304654374237590dbc06e2073301c98d32429f909f0147846872343c0db213ba18400eaf853f213e066268ed603e2b316853fa17850c6009f604fb8cc6c162e858d45fb06268200a18c0089c046317ff082f853f21fd90d00c1fe6620cc3e154e3306201508fe60b30a7f5966219f8154e06810341010c465fc876061d90489473321cd925f286de037181ba00decbfc265e232eb197c8c1fc0ffabfb61dbc077220150723439321b780dc406dd06eb32cd873321cd90dbc06e3037401bd9932c1005091285e1465ba15640ab40ab607bf01f680fb805e90334a39991cce8736436f036fc0dc6071a039601c740dec32d045cb02ebc093a88b70b330630058babfec58b4c1f8200c10c4651832c243b0051e11a1c8d0f036c84ee861003e7a080285e1594581785653c8bde076f32b98345018a09f8429fd0bc084340a3c21a0d0d0a8d0e4344a1a100d0c0d0f034503f791a7c06c806cf8347c1a9e06d906c784ee8603c326344fb027dc1e9cb0c60f35328d194b251e11a1c8d0f036c84ee861001e4665228a7e4a3c23ff90d00c20214feb263454f0154194341d65938c23f98b941568156c07da03ee327d95ce84898244aaddc5e48117b546c8227c512e127608d092fa5ff330090244abc905728049d445b817542ccc1c8d0e4c86de037103759812c10010910846a046b0235c08d80ede03b90100c080c09160246a84389488489946c812255692afdf4f8022e580dd085d5223105080ef5099e0a11324d192bac5c83f0429f962e407c003f181f991f7c931742e081a00604ec93262e43b3a08008a7e453fac5c80e90076603f281e080fa007e647dfa3ef90d0026471874a1b510daa8dae434201a180d1006c406d781b240d1831ff021886df451003219430e02afc3e4484c5041b010e90992098f021201eb50f2c8a3f02970c86c119e86ea43708402126fa4dc608b808b729673213422e01e8920f41bad430f0c678200a233d0dd086e9436f036fc1bce0715038c81c701cdc058018bb82cd960808c4e02070319d63e4861e386f0a7f42f0227d813ee07a243cb230fc18ce907a53b1217d985ecaa11167e1d2a08028489453fa32dd0c601ca5498701978105e845a0467a1ba10dbc06e506f381c640e38072e024ea16000baa047a059b247246082572608028489453fa1785196eb19317efa6df4510006e84374a37590dbc0dbf037101b740dca0de7037f01c340e2a071c0727839bc0dc80def038001c301c6c0e6e03888c134634e05de5844817500baa05f14334a12750a64089f18c1223fc090608e70da801555105e98540a7d0489453fa1785196e8bae02e502e5860a20669424ea26fc0a7a125548e885725090208ff02f8a113862f215560912a8d94241012000dba86e0436f01b840dd00dee039181bd40e683180445b81188093a8b96180b04a88244a29fd196e88ce444f8127539aa4e06234a134c14cd0489465ba17500baa300d0cd304004244229f914fe85e142188c449088204420221812400e700e7603a181d180e9a075103aa0aa11167e057803a523ab91d2e868013238c3a50da886d5434201a181a9c06c406d781a940d92311b0dbe8a2005fbe86e84374a1b781b7e06dd06f381c540e380e4f0737837bc0e000e36072f839b8609a312442f9019000be2b06b13b581cf508a0312b073f2c1440c5c1c3c429881890275429fd13ac1bb74907a30dc0a5c23220e8105e042f0a2f3917fc05f15844ac1441cfc907a247d0a7e453fa27d828d68e7e585e84ab5376e85404e6f0a7e582c8c4350d0007743d6b310a1879ac1fc3fec1001091085e042350235808d8048d03ba21da55fb630e9436a21b550d08068606bf01b080d8806be13fe8a051179c8aef25fd30f1583f87919877ac1fc7ff4c3b560fe1f7a61d6b07f1f3d30e4583f8775865b219690cb2a722463f26aa983f81fd80fe2b0df180f8fd7853fa178128f084340341a1a151a1c8689434201a181a1e068a069f01b201b3e0d1f06a781b641b1e301e185c227d813ee07a943ce241d50af030bd05e7241e809a40c67492121384d67c32d90c3a276b4633a190c8ea432d93bf09b7d14400bf7d09c006e84374a1b781b7e06dd06f381c540e380e4f0737837bc1c6c0e6e18268c25d0c3a055e04c78319d17dc84dc46270190c133e065d580d831583d4c17810bc28cb6465ba2f3917fc05f15844a172860a2066943d4a19d820f44ede09128cb742ef217500baa0669424ea227c602cc06660eec1ee60f0c1f2119e9a7f08d1147842f021a25247a4fc628f085e04341a1a250d08068a06cf81b501b1e0659432d26b1017cc486a09128cb6465ba13143e448c36061b819750cec066942e5017790baa049d444f8701926a28a0e0c910a7e557421f390d08068003e1a1b1036aa9c8a09128a7f465ba2eb97f341005091288b7022d0bf74093a882f45cb0c0580950842108fc85de853b8c5f82f0aa3795fb816660802848942f0a1170119e86e84374a1b781b7e06dd06f381c640e380e4f0737020bd093a85800ed1812780be285f2382d059d0e2fac4e8467a11a1089c089f0200a7258244c2cfd58b416795c6c1bf80e04bf5a0dfc07024a5111c50310858e826c05168244a2e5809484d4614fe8aa708052ab24467495302bec1675464419a8093a849e382d0adf0b33089f21f3061415ef2b355101040142f0a399d51d68dbf02610130c0e06a36a166c859942ba0c5f8228062683030c5f8244a2efd25408723439321b780dc40de706eb0233d08d0845823f10a7f465ba1a040d04079107ff06cf4334c2e580b94049d4334a29dc23a211ab24ab04684467a1168da2418282bac1678589c859e3c552ae90dc1241e0cb509be09e506f0121f0a7e436a21b550d08068606d7836dc5f948c7f052b2608865b2bf0c32ec29f9196c865c052b02e3956c46e3418ac6eb6171cbe2a0c8426af436a21b550dac868403430343c0d0606c406ab81af80d8206cd035e0beb10800848842350235d7a7c3ffd7a0410010bc084c8026481035179c84d502b6a6a98200229f90bc08cb647ff819385f2084c8026481035179c8478026a815b80a2492a442daa19e80a6a174a0bc09acf44d382f390c380abf3e450a7e463f014b096e410010bc0a6af436a21b551b5c8684034301a200d060d1e0351035380d5206ae03620355c0d42144b17ad81374283caf670db82132409900bce483d053c0081a864c02b712a482002122114fc864e029a013400a2490144276212b0084c059108ad0a7e4294813185b6c9acf559204fd97900a7e8244aa25c4c269dfe0252ab48853f217810a0a85044264814a848242f3a4c9c29fa08ea0474130e21b781c4c07164c4922ea0da9144b37a904c602681acf97412b3797980a7f8341a34390d128684068781a281a7c0d56036a01b641b1ebcba154e0a9e596905e0465b2a1c50c9a0c9605e7219750992179c42869acf837b269a90dc60736201505290263050695420bc5916ec2c4e571502d3c1ffe05a50fd10a7f47ff8badc1fde07f9074f81db00eda078907c703eb80fe42ca605bb0991c5668a0f303ccab13932dc2b50031b2ab2c0da886d5436b278a82c400c4e03f421a100d0c0d0f03d321a0c1a3c0699035701b100d9c0d570358813e808620a7f47ff822f808b809760467a6f4d2fae06e8437081b780dc006f2037e838bc0e500de703810adc056e20f5f43dc285f514fc85e055b32bb2441e8862c42fa0baf9359e85455649040142f02178517fc05e202f8a90940bf204f542be2217c26cc29f9196c9a95033c815295168052a20af04315d6b2b77566b0489453faba685d068499024d01dc01dce2ca605bb0acd11d6eac4e5565858800ed0875c427d012f008b808cf4374237590dbc06e2073301c995ddc100509128a7f422281118111c2ca605bb0991c5668873e5627218d9186c16200627039fd09f404bc0467ab91d0dd28a962bd12d2b5cf90a7f42a9040292724890e4e738e668200a29fd0bc2ae6542ac81568156c0f7e03ea81e85594c0b76159a21e55186c2acb027d01f4909780450022e04a050baaab4a14feae5a43bc2b2984c8e0eee431b213e8189c0a7f425e1bf19653829fd0978b94209128cb7437a81c94209e85c302e20bb78244a32dd5c8c8526052783cfd4c8e0636462701170af8c1785196e86301710219980ee405e805eb81ea116ec2b3456272ab2c0da88fd6434201a0c37a686e10370038bc1cac06141123210050afc857d42b2a0c582f0232d90da886d643420343c0d880daf03688aa6831b4100514fe85e1465bab8105bee8c2f030c018640c340f4e565301e69557e86e103700117034fc86e8436f01c080e381e22427a21669152c085f0af5882f8244a32dd0b8605c403d2a1771594c0723439321e610dbc06e2036e9abb8818a1b840dc02de012bd8b1390da886d643420343c0d0606d106372a200201420811565ade2967d270d83512ac4b395b0fbe476794788244a32dd5b8e2dce08050b6b80f469c36165302efd177c8f2e4d3f21ba10dbc05d502ea0379ca3ec399951d606de03d1a1ba0594c21570f2526470637218700c3ca1fe165e08a7441f857c863f014b0ddc410010bc084d1026901035179c88370320276b853f219080a5204c60a07040142f0a15f94f5015f60800848856cfa11a811ac08d702360247c0ec00ed6020181018122c048d129a28438244a32dd5a542d7f429001498149e2d8603e22b6405a563cfe0dd0072312cea16285dfc29fd13ec1a89437421b780e042647022e018d9189c13d214fe86dd436f01ba00f88ad2b143f0f3f8244a32dd5a722d4216bb21b7556ee86de02e19c30853fab5805ace87ec168a8acdd1e5e8a3e051f84fb81edc87ae546c21340098cb57e09128cb756ad829fd566e87a442a72cfa9695ad5e888d1acf8244a32dd5aae85c303d2a2efd27686a2614fc8a7f568a8acdd0a9c0a3e051f8b3e80f3c879d43c921908098c2c3e42948367d0da0ab6f434201a18187ca21e14fe8a9e02a82cda8200a17850c101182027aa1174417c1f1414fe88be168a8aba14dca8f26434201a200d8806d2146c03cf913ecb43a2c40b2d65a4e2d2556922b7783e28b2843f64b4890a402ca10f890a7f465bab43c0f8613fa03d2227d838e61a8954758b3e90cd2a8cf23010489453fa114013ee259d54792cfb845f2d0c8dbe8a3acd324122109128a7f465b2b2850a42052202920247859ee855002a70b3e81e7caceb07932855d59c8460235129af04ed011808244229fd196c8521029101490123c2cea567583cf913ec1c73389b086759c504894a2c83c9908a028f20878212483b4049be0bc0a8fb138f221b80d12941b4345013489f8429f9599487d403ec0addc577486e1037901f750d00051d599d05fa133d090f446f869a856e0986e593a2cc743fa2cbb9662a3f9965dc29f914feacbb43fb21a000a3a2cbd04fb07a58b100b2d43f64addc577486e1037681bc81c5eb2d216ecb13a0802890e4487a45ed113e044e0417a11d910bc261c42be21b780b1470c2283ca64705bb031b9187c061d45d12c4f436a21a100d069c7a196e8615066781d441dbc0ff71646029f914fe89f704fb01e691e9c93ee03fea1a005880a3620800840142442122514fc8a7f4547815200a880a36028c81ec50f72901b437081ba80dea072505dfa2ef91fbc85c605cb01275095204b404b3024390de086de036e827dc13ec046543cd23d390890044e09f704264212a082f546c21245084827024238040d8200a12250de086f2436f01b841bce06ea02342233d113e044e201908cf4216882f85bf8196918fc064045d10b96177f289808030489437a038d8093a8b960251858d8244a2ef912cc53864c8e3f7a174c94be196c86364637230f80c3a2527528d819e8244ca1c609128a7f4a25a10c8086a2ba40341a1a151a1c8689434201a181a1e068a034681a401a7c06b003660367c0da80d1f06cf034b80db20d8f098b04ee827f806364637231383c282b9e15e801fd80f2207fd07cf03ff81fae87a943ce2af285774abb955bb813e80dc206f2037e838bc0e502be142a902a5c147c0a3f15c5869a857280f7747b3aafac08c28897424f012750baa045e059ba13d50ae0057109b3048842f021150115e84f542570267c203c1acf42fa06208200a29fd5304890e42a682a7c20148e664733a1b781b7e0dff038185f18105e856502292bc3853f232d90a3a2a6b10b88a36c310429f90a3a07f615e2a1b855dd428bc436c987a0bc294f60a8e817c50bf413aa5748aea60e4a073408051a64839a2baa95beaaddc20148e66439a21b780dc2071603942b6682be21c591c5e86de0370839982014ad36289686894a24109986972ae8084ac29f90ff88680144c93e588e91c5086372ae3865b41b750dc086de037081c8c0dea414e0dc20e2f0218857c838e21c750dbc0dbf03918399cd324ae1097147850f7f4a21498b41c090e0686de06df81c8c0de80e6751c105e0431b231b9189e4ff6184c1e420b841f9a275a1c960b50278d15a6aaddc0dc20e2f56cd06e0496321b840dea0734142590bd95b40a7f95b38a7f865b2367d0da286840687836bc0dac9882147c8ac6147ea27a080285e142bf215f50ac80565142105f18244a1b81258c86e102ea81bd45658a1c9093b048953d1a1b81258c86e102ea01755595c1a5535468684353306f5039281cd051be42f6169e7d16169e0bbf485ea82a80e468726437081b780dc40ddf03790379c1bac090e51588119508b411fa16ac1da74cc9272e0803164f18dd0adf05d302ef90e4686de038c81c70ed944f3065bc1bd546841b840deaab0213bc89d7483d2263c26ec1001109c26bf4e67087f53050400543d05e0847305ad946ca1b750dc086de037081c8c0deaa3562346ac4e171c064319bf040042442ac3108d408d602360247d57341221196c9e0e157a218700aba1478421c021bc55528683468721a250a42052403420343c0d14068d035201ae40d700d8f0a1c2ad182f02aba928f0868943450363c179c8ad602bd215703e1caac4a3c44f4880541a680d606c4214fc85e043b4a1dd10ab80680156b015e915ac2ada05e7281dd0b24187049ec4bfa4dc032da089a13aa14fcaaa445472ab5830e2aca895c059982bd217810ad40ad6057f8aae85e741871341c190095fc4b8c37441225196e85c302e201e950bba8b4f022e1e358392a8d5853fa1c04517c8530044f04e9824421870206690aa4250044a954b85e09276230dcf8d4190c5f747c690c3c0cb64687293e53dfc8d0f06279f6082f0215e928f0a4f943001efe82f0232d90d6a86b64f47a1a101a1e06c406d781b4418dc861c030f1e2c835aa1ad91adc8684068781a200d880daf0368836b80cb2aa8642f0232d917fe064a0fb10c6694370bce9300a71482002122114fc8fff0204810280880044102210110c08880490039c039d80e86074603a683a790ea20754020101014122e048e027c2a6582f0232d90bc40be60316233b8657429fd08622985025e029f9196caa3842dc83ab90d00051d117426a65544a20f45514019700cd40684073f235f80d840b4f053fa32dd2fae0669429e017811ffe0e974b2509f343916863642e90187841e60c4e0300016d50e949c3c447702e58931c29f952560a7f544182d3c54262a2e42bb0a8644c029c2e0e908eae453f214745304a557544b04d20314858dc31b429fd51ec22e854f306a650e7a8684027d035380d880e7e483d04ed853fa27d828d68e7e54f30a1f1295c29fd0bc08a2f02a80a788179c86c4436321a101a1e0d1606b301ae41b3e06d4036c831b90c6c8eae507a2a7e00b7808be0e33010e953e48b7f0ac50cb6466b032b914fe8a3e03270741865b232dd0cba92b1033b039f90cd29c7b0e3982efd0e9485c60b0d0a7e429609cdd187c63da14fe8cb7447f028f8147e0eae43a0a1d01134e064d14df27198539c86840357036bc531a866a0334a1750f80432d91ffe0d3e035c81b000d980d9f036a06b3d18dca2d146572a1c4098c0579066b29ac865b23ffc53548684069f035980d7206c003660367c0da81acf4637232b950e204c6066b015880b9005860c410a7e4357036bc531a8c7f065721b550dac8dae43430343c0d100d67035f01a440da2068c0350831b908749acf430f011850ac20542050fa14001d2ea5573e890a7e465b219753ccc85360627899250b62144a0bc085e202f929819300a65b853f229fd0bc085e1465ba22f80978294042dc83ab90d00051d0cb707d850cec1208073f227d8528a8c3602fa0187417cc061c0d67a1cf50cb4874a44cf811400da886d642d506f4d08d08684068785f5c0dc206e9434f01b440cd28728039481cc81b7e04d6431b27ea90b9405f1471b02858189c05c002c7215c0194e0af60c1b0c6e4368a343c0dac1fc014fd290b149b031b90da0868603528a4dc28d62882525b098f09c90a7e433f015182774a92d46d7a51ad0d0806a409cb0a7e549521a00757429fd18dc86d04368a1a181a1e06ba03648345c0dac291445178a4550aec0a3f075721d013f8c84c90320815e45f74a44021d429f9521a043a428e03ab91d2e8b7f238310aa1424874a830e818700e7a946b03a5216a808a004684374237590dbc06e2073301c98201412fa177f061d04c79a82927d0748837081b8146cc178141e8860103019a928200a29fd0a6005310869a44180dc2a396080287344beba1b84087c0877251b06e00467211a110ac9cb6089a20be177ea84b177d0719038e0160059b433586574117027946868200c31b90c6c861d20f5048945a782ef90ba805d5145f849d8244a29fd0a600a5e0253071e1276811a218dc8636430f230885ab07d08244a29fd196e853204a792f08cdc8cb78244a29fd0dea0704024ea29dc116c13d20e0c070804ff05088200223bc0a2484b0421408ae834aaa1e10d08061c33c104d00f5304c609b9100a47b3a39990e688736436f01b840dc606f0037001bd85102243e0bc086c405e72327d28148ba86cfc10b0f06c1754116e13074825011e8121e840145a782ef9258c07264417a1b88083c0dd608cb09f614ff06a203529c8793258d2e853fa2a9c5100402a44ec1226169e6cf616ec8ba208b809f6119f103c49551bb7825f025f826e417810d2a8d2e43420343c1b3e06c63c2d0642195d0a7e427c286782f0232d90cb2865a45f306ba119dc319a14fca848453f229fd0bc0867e055384029420a8774473321cd10e6c85e2028e81b780dc206e30fb0a83cc0de006f60d4a81965456206d44e0b8ebe827084ec8244a9e0865bc9805347c2d3c5086851d0ee9049d423d082f942087698573882f853f217811ffe27a013d20a0b919fc13ba436c21b650d0c0d0f06bf81b0c0d8c0bce5402a9d080c048256086205e0465b23ffc4ff627fc03b32a024179c86c44362a1b190d080686068781af40d800d9f06bf81b0c0db2280f42cf02cfc50288aee28010cb647ff816d116cc8cef0ba50cb6431b231b9411e104246772094940221a101afc0ad6106805b4835e81b00196c8fff104b215e0167e50020c9881fe0aec9f9e14fe85e042a8028fc420a877443aea19080cb486d4436aa1a100d0c06c406ab81af80d8206cd05e729048282417810ee8a7d205e729f140d8886c5436321a100d0c0d0f06cf81b500d680d7f036181b640cb48659456f03258d7cc9ecd0d0806ae06bf01b093e5c79993c54465a1ffe064c13a102d9d41c8174a12cc12760bc08bce436221a101acc06bd036001b501ffe20f4432d2167418fc056125050cb6432e030f82c94319e0bc0869c069f01b500cb4865943210180c17fe1acf53a084cc82b902b980be28566105f04bc14ff0401421e021f8417c29fd086204bc02f029e384ed286c4436321a101a1e06bd036a01b642774278f42fa819683ba44bf83ba49dfc3ba41225196e8e4f439421b780dc20723037a81cd0217a8bbe45cb0172821a0127614fc8fff0340058790c9c06d4436aa1a100d0c06ae06bf01b080d7c051045b3a16d125fc853602e922c7c954c263c0c3a2fba14fc8ebe53b2a1a003ba429fd4e9485504eb10fff0b27819004e4492bf4633a31b90dac8abf062b92fd82f021dd10c802722436aa1a180d7c12fe42d7217d80b8c17ca085ea4c443aec29fd205486e1037001bc8147c13924e74a2b1906820d186b301af40d800d9f0633a18d9187e0c3e0d7d815842d6c30f8272c32385afc17c50acc83160bc089a7026d02f390c8c141a10ee043e105f0a7e42f0232d90ca2065005e72197509920646052b050682f0219650cb4864c2695040044339ae482002363d0d1408670437141188c520e585ab13ab861307dd932d89c2d0b381114437081b800de4090f5183090e937d81dd00f9c07fe03c801f7414fca57b027c21cd82442367d0da08684034301a540d304e8614fc86804dbb05bc1f3f040042f0232d9155c0aaf03de03ebc1f3e857a4f47a1ad50d6c8d6e43420343c0d100daf0368836b8cb1c34dc0d646c421b5e8684036a26af832ea187818fe4b72080085e0465b299d84d7c85e502f3018e00c72063a075381f911fbea514032b21b510daa8dae434201a180d100683035f035b84d1e07ea42ae02d790af4884f020d040d8200217812ca026b1425f025f812fe04c0039d01df00f14080e0b549a63853f213e1353432d90cb486594e29231fc192c4aba0c504a92084c084e0a25040042f0232d94d04257b134822ab8155e0faf07cfa3e990af4964f035aa35b918dc86840344036bc1b5c065a497706599345216a822289e4449c9246010c2c7ff41f7e87e207df2593c464c0c6e430f22e8928882d3c22289e4449c921b8411be06e0037908cb52f5092834c3904004244229f9102c081702350235808d8091f03b701dc40806076643b4a2df80a3a0a7e427c20508244a2d5842b093924f2221b840dc006f2460b20f30cb305a6088a21b840dc00ddf037901c501c5e072803990243d121ca6464c59053402681476836ca343c1a1c512e0c6c92aa48af0b762c9f04014244a82a834d4049d5158825980964047a0abf22ef9105e872343922107808421182036f036fc2a3a057c432a038d80b1891a102ca1abf8200a9891081c041e105507c0126e205d508fd040142f0a20bd10bc953a0cba8c97195d0a7e428c8f77915f0489820021781155c055807d321eb10c840b76465f04014244a12751bce86f4436f036fc1bae0dde023b2103823f4187866fc29f90f9c87c3434002dd9196c858465bc122514fc8492024f0977d0d00054912f10978d0ee807ce03ff01ff00f200eae03ee897940fcca5e7437921b840e2005a6053fa8b5045c61556121e85a63b41057612bd9f5887ff87fa87ff8167045ee1fea09128a7e453fa32dd1ffe257f42520253c14bc053002990243d0de086f2436f01b841ccc06ea0392819a50cec259b52e2a27bc0f328b5645a9241912e0096cd1ffe25b20f8d0a7e47ff81fe11e6c87b2516a216a00fd48c3f03ff23f7d146e0b76392725b142d322d487ff83fb80ed8078803eb01e651ebe8a7e42f023ffc0ff48a3712ce090713ec286d642f10343c45d086d1273f05a908d10fff4a610a7e47ff896001fdc07f8074f01db00f1007c603eb01e651ebe87e144f78962d0b3890561ffe250307ff81fe914fc85e0451b87d850bc41ffe461f22e882ea05dd9273a16c04a64a57712bc01f990b741fc60b7853c609128a7f52b621294121e86f0437921b780dc20e660388256482d3029fd45b60bbf42aaa1c8d0dbc0e664ac705554200a12254a6a090f44872239c08e804a5129d093cd10bc042c4aab0eae45bb0e9782f0a952c0b4c10bd437081c501c5e057d42be217e42b4416a0217a8bbf437081c8d0e488714071781ca00e6006de06df81bf80e04070d038e039b918a429fd196e902f453b01b85183c1699171c1dd116ec1da61ffe07fa45bb07ed856f85b8824424b2108aa1246196c865d49589a8484df09e7865b2946c195c86d4436b21a101a1e0daf128721b440cba86790c6d0cb6464b8858032ec1781196c8638031c8cae83ff23f7d16fc1f920f9c87c345bf0f7f82f0232d90d880daf036e02f390cba8c4f067ba915c0ca03dde0b741fb60bc08cb64357036bc0db80512432ea180467bc16e874bc51082f0416e87e7416e83e1c462063741d990b741da60802882f4949847e820021781099204c8206f0cb6468727bf91a1e062a3ec10a7f52088243d0de086f1437921b781b7e06e10382839981bde07000707839b80dd4071002aaa299c499c965003c8246d861f831b948b42c3e080085e047ff892f9097c097e04bf813000e74075803be01e210f14078d04070698c3c843ffc48daa47e07f701fe00ed807c603eb0468c483205e0465ba3ffc48a20f5f524a819a50cd422e842f104aa43ec2a49d5245817300ce407a643f6a1fa10a148640030e01314da8c3ffc09509ab1422401a101ade247d044f87e8853fa3ffc0cec0a76029e07d850f7087a6432681350a38c29fd196e853c029c819a513fc06720a1305e1465ba18c009d289ce467314cc85a7a2e38200212211ffe061c0637291710da08444057fa1a183c5406ba0360819690b1286400b910fff03ba01f380ffc07fa43ee88b8d0b38246302d321cd853f229fd196e89ee04f781ea548b21e7218dc8b0e495a86d0829e022789e4c1781196c86c406d781b70246a2f3a14fc8a7f465ba3ffc1fdc07f803b601f180fac243c44f7027bc0f4c8799429e0227808c8866942542277c19cc13a60bc08cb747ff890710da886d643420343c0d8806d10637218d9484a85e2030e018743ec287e843cca19d8114c066942e604a8853fa32dd1ffe22e8483d019a821f41e9a18fe064145d1065a432ca190515dc167008d088cf422d138f87ff82cfc37a21fa247a429fa09108489453f217811ffe08df0473811d0094a04a3118483fb80ff00e9e03b601e200f8c07d603fd23d7d0fda8a370321019690da886d5436b21a100d0c0d0f034181a540d440d4e035481ab81ade0d7606bf01b080d880daf036e01a380d4a0d5706b381af80d8206c9036681ac40d7806d10248a8d1d0b38238705e722ff8234623b711e6229580a52122d4d7d818810b042d7e09108a7e42f0232d91ffe05044d7f013f50a6a064d02a521449262c095604ab818100c0213000633a33dc3ec4168a08008401453f229fd0bc28fff059f8168408d086e84374a1ba91bac86de06df81b840dc406dd037f01c640e380e4f073301c001c6c0e6e0379040bc0e22082f42f8a24390f70855542120116811dc085e029a81934081a85125190013500f3284de029481328de8417c823460a7e42f0a32d9196e8fff11ae01f8546cc8a560294819750f328676023421ba10dd286ea436f036fc0dc20e4f07330389c1cbe0e6e0717817c50cd286480a7b2460c2b44100108028fff02832265c132c040d43cca1090291e20be14fc8cb647ff82cfc0abc059e05afa17250cb8066a052b030dc36009d11028226c1835fc099703d3213f5217048261ffe234048d1831b92552103f030e13d7853f217811ffe0bce519c81f8509f07d3e0800857608d188ba118dc9a980d80218783e88841d0ac3065a48c60b5e8244232d90a42052303e1a3d590c846e3e40560fbf47df2593c88e4190409924afe0bc290a2453fa32dd137e84f0029e016690cd2858048e2818882c7429fd0bc28cb742be215f545e285f902b4226f9137e853c3e1d0b4f3b411e33196d21c90cd304894e59055f8093a9ce71bcf0cb746f3a1bd90dbc06e3039181cd8177c8bbf42ea1107853fa8b5045b60555517187680487c17850af8857d42fc817c52138060645cf06840341944b8f3320f48200a11f0085c09e70a7d0cb7437821bc9209486de0370819f01ccc66e209128710438921b840dc606f207271dff8244a1290129e532a368222cc0f550a7e429c0174467bc785c53f412250baa05a605df21c8d0e4a86de037081c700de40b364258890e85c78cdf836e8379c2cb612760c92215510b008ad943dc1ff614fea24a42a682a7c44928abe121ea26f121d21711156287b83fb410050bc28fff114f2130809880789480521e451cce864e06df83bdd0e14145a091285e0465b289a444dc900a473321cd10e6c86de037081b8c0de00dff037001bd8121e890e446f889bc43dc0f774328085ac0ca2065d47eba2f390d88868406ab0367c18dc8c36066b019b8187c079c513a03d9d2cb60474093b0a7e428c01419098a045009d5226a09130a7e47ff81fe90c987ec642d840be1ffe21ee03fd21781196c900a42e102ed81d5c07e643f8a8954179ca17c4362219400d08065d46cf87a1c637410010bc08bff03010860c3d1e057a4206a1570084812f91faf2245512387ec87ff419307ff451e03f2c88f1447c0fff10f7a29f90b8421f4439b0a7e50fa07f68244a32dd1ffe222942e1817101e1e07f242eea1c950dc2222a07b7a406c1ebc87f6453f228dd079c19383fb410050bc2a1f14261013101cec2220077ba19383c8c122114fc8a7f42f0232d9142c21f350fa885f117fe0603064f018d90cba8d9f4369219a80d080688034a835380d6421fb028b2299c152c0539097624f400ef0849e03bd2277909228a5604ab028d82a541c251c2c86de037081bc04326243e14fc851d41e7090e49880a2e87ff887b40ff4864c3f6505e0465b286cc179c86c443420367c18dc86364627033b8439621cd43270873114fc8a7f465b232dd430c065d507a219a8187c0a3703cb21eb50a5c101b437081c400e684d4e430c1f9a40561eda438e218e121d0b9702d310bd8244a32d9436aa1b443270197542d6066a07eba16a034d41da0024ea12c812cc1abf484e8bbe880d9c8890c7090f8fd9217c82f022ffc0c6c8d9f436821a100d0c06a906ab8194409fa0a7e465b286180c9807e647bba8638121e890e446f832780cba866a10c9a1b8420360f6743f8a72200c8a0a560a090cb7437a81c400e68218c0cd306f24370a1588244a29fd11ec0a76024ea12902aac15d9015c1b840dc05ea2080085e045ff818083d1e08370af514780fc305e0465b22f390d8886c5434201a181b3e0da7031b233b8329417810d129efe434502ffc9f8423d90ab41781196c8650032881975179c861e099006c490ab082f8f7f144b833a05cd82f0236bd0db2868406878367c0d8c164b0c6d0b56206305a92ddd08e7093b0a7f42f0232d9145e0a3e051f88450179c86c44362a1b191b1e868403430343c0d140d3e06ab035980d7a0d9f06af034b80db206890637218d919dc20f40200229f9196c8eae07b3a3ddd0cba8a56066b019b40c3c147803f32849d0a1c04780ddc84dc82bb0847d0a1a04dc4264014000ac20b5f0fe304004244229f90a088503420e010350fe289a6023887d3050f4178117fe063646cfa1b450d080d0f06d781b583d2c8cb64326819280cb492880f550400424423ffc08d408d6023601d641dac076c476f01dc80806209603b32170841e0a0f12015205c196d064c064b1f6182d31b3d82f0283100c6c8d9f4342035f80d880bce506802d9d0b9c7c02411629fa080285e0465b216d116ce856903020173819ec0bbe4825028980e4a890f475f21b841c5e102f4210857c82b605b48326077482f0a2b7c174c057c42bea2ef90bf2072342f8a1b78727c15c4417c178141780c6e46cfa1a101afc06c410460bce82f028284416020b2436c21b650d0c0d0f06bf81b19051c32d9415219760bc08cb64627819e4179c93d90d8b0ba64111209142f021af50d080d7e0362081e05e742178417c1781196c8bff067702f390d8886c643420343c0d7a06d94125207e0ee905d216cf0cb6504801975411e1da640ba32da196c866d066b05ae83001e2f851321504288c1b7837846b4409128ba60983a11f411ee189a093b1c660dbe9a64856b05b482f0232d940b4a0774b28080f8f33418002da41781196c8bce436221b150d8c868403430343c0d7a0d9f036a035fc0db206364fc5281840cac8cee032ea19b40b5c1da6196c8cd6032a819750cf22d9e3ec2865c401505e046372367d0da28684068781b100dac0bce4b2811f3902187d8525928cb6436a21b590d080d0f06bf01b440c6c867906770b6782f0232d90bc41e6650162187819ac066d032d21b550dac8dae43430343c0d100d67035f01b441adc05ae031b2158c0c0015ea3cd231ba09128a7e453fa1781196e9ffd429281498149e074303e483e790aaa8680070fa36fc0e001650100ba1789004c32d93ec2865c10052803418dc86d14f412343c0c806a22186c061c030ea0018f2f85e0865b259403ccc865c0fff230d80c3c0c3e03e123c9d08a013a639167a0a08008488453f217813f248441022201d180ea0075103aa010081d5c86800fe3217883fb20c6e436821b450d0c0d0f06b381ae80d6c06d6028e81781196c9e66432ca196919ae0602063f02c3c927432d92ca01e66432e019a80c3c0cd60d4ca1d290cb4868402d501b590d880daf068781b44210e1c4d1cfd0a7e4fdf031b90da28d0f036b0147425927d86186c1fb2430e018740e94873d42d50114008d086e8436f03998fd5429f90bc08bce436221a101b3e0636428e9f8a8200a29fd196e85f2030e018740e94873d4228011a10dd28dbf03800389c1c6c16500fb0a19d80cd285ca02988163909d48422159f0a7e4fafa1f640fbc86800fbf07dc53f1251e235326f2e0bc08683468721a250d080d0f034501b500db20d8f0f1d8bce8fb8a51e10bc08cb64341a34393dfc8684068782ffc189e06d4036c9e3c8f8d031b91b3e86d04368a1a100d0c0d0f0362036581b5e06c9035b01b583e703e9e0c3c19763c9a795e0db219760bc08cb64fac21858185c06344ac60d9f853f27c850d001f1b4e5407d1d0bc08cb64fa59f46853f228dc247a51e20a6a124617fe0c4f032ea3358f9d47d043dfc51e236fa2efe196c8cd603368b5f8f9ca1781196c8c3705f30197519dc158d0cad1f050bc1040042f0232d93e52057a455f01578081a8bce4427078c1189e0bff032ea31f832b410010bc08aef042781035106c13d543200bee83c881ff41ffc07f14f84a7c4028f08683468721a101a1e0d9f3e2310774687259081a1e144318dd061c030e9e858334a19208c1c12210940093f16bf05e04f5b230d83e020bce46c7a1a280d1251e215ac7bf2169e1b7d177d06834f498d0e8f7c83f5d3da67bd60c3c055c02bd27908f47c12250b541ee2431487a110f52866a02e506df408b81e4242ef2233d156e05d5037424a050dbc089f20970400465b27a3c0c6c857a46cfa2af80d08068306cb036bc081a9e87042707a5432ec100114fc854309dd218c40db086d94f4781a181a1e057a46a783438156e055c055f03f5d081a85aa021201094109c09de03d4a713536fa1b4402e504ad8940c7ad139504eea080085e0465b231b91b3e86d143420343c0d0606c406cb036bc0d6c0bce456b015e90ab80abe07eba10350b540424042707a540cba866a0f42018153688137103288f77862783278302c1a101a1e0d9f036c9e89835aa1ad90d080d0f06d781b44277418da084a1036187c061e0f1a1df88314878b83d4c100114fc85e04340079950bc41e664f352180017fe0659436aa1b591b5c8686068781a201ace06d106b7031b90af4861e041b8563831b21b451a1e06d623e71223392905e0465b279343cae865c0f2e02f3937961a830d8905e04f2ca2f98ddd431b92c9a1b460bc08cb6432ea6a650d0806c40d7402f390cb49198207f05e046d7a1b650d080d0f06cf81b500d8c11fb18dd102a489f090e82f0232d90c000c4f02bd24f5032ec479832b41781196c8c3705f301975192c195a2768233e0b543f5e0c50062a3c5b0b9f0923064c0c0b0bff0b690b4f389b1e1e0cbb0bce4627865d836a21b590d080d0f0362036bc0da21e140c6d05e1465ba18600c34279e0bc08daf436ca1a101a1e0d9f0363111d828d065985e72313c31b41781196c862a031401975207e2f3a2b181ad610bc166a09b213d63974197609128a7f46ffa1c010dbc0dbf06f381bc41c3e049d4aa9090e8819090f8244a128c129c090f45dfa4350379429fd3b568552054b815380ffa0489453fa32dd0f22079c43ef03ff8147c0a3f0ee621248113c0468437421ba51bac86de06df81b880dfc0719038e0393c0e620e6606f781c000e4c1dba42e08120c24de04a842c002eb8172e1db948c306548ee3a1204261c1ced494192558244a40a90dc206e0037681bc83b6204014467a532c105e84760216048589e20bbf82f0a32dd0cd285d40d5fa18b418bc42920b0016660dd08dd6436f01b881bce0726352107fd07ff1da88a87049d8ed287f18ed013928258849d8e6901e44ed0c15d00c5c166a0fbc767a091284a336af079c4200a12253b18900a473321cd10e6c86de037081b8c0dd006e0037b0233d08d094cb044f100c8200a122514fe8cb74e9821248093c089e0a47811a10dd086e946eb21b781b7e06e2037281bf80e1a0719038e0393c1ccc0def0380038d80e5a07110393015553a68865e033502e5c0bbc84a845dfa173811fe04740473820bd0ee807ce03ff01ff01d5c11c3022d074ed13ac053907bba75501fae8b3f3a9d05e142c0818900b1c9be942ff04ea87eba16000ab81d4742b4810c109e2166a09108cb642bd21ad50d08069506bf036bc0922865d4477819402dac1785137e053e44e7213a536a00bf70be30cb74e88819a5137e535e08028489453fa32dd3a041d0d0467a11a1299604500e8d819a53a4205554e4b8e1e8244a32dd12ce067c024ea6d246f3c122514fe8e66439b21b780dc60e1e037b0155512ce127614fe8cb74beb843e8e414122514fe8cb74374237590dbc06e206f3839980e221aa5093b048942f0a32dd0c60065e0e7504c3839da86e8436f0379c0e32071c0397012750b001a7a02ea822dc166c9a800b3304014467a532c94741604e72c379d121c86de037417a88244a29fd196e8fd7488b011a121ac1b3d0374237590dbc06e206f381c44093a855542ea814f42610177a14fe8a9f054b01e440f3887de0298814c009128cb74e5d811a10dd086de06f383998093a866942eb072f0116e15832b9309d6389b0450394b061e18dd0401453fa10401ddc85300297011d89c9412252724890e425205ea1196e8dd6488321b880ce845f20db28d0f068714788244a32dd367a1b7d0334a17500bbc85cd471fa1c810dbc0dbf06f381ba480741b780dba0de720191bcb0c6d0a7e42f0232d90c70063903ff219610d004a9614fc86800b250c6e8a9a8a7e82002122109cc84e3422084de853fa69e80aaa93e14388a11640dc46de60e469020386d05fa0a11048945dfa2ef9129e05d638cf048942e502efd0e468726436f01b881bce0dd60467a11a1116c47e238aa12761ccc8736436f01b8c0dd00723037b102782f021b510dac8684068781b100da20c6e431b21870a224379d14cc86de1c2f05e04e17a17810c200c1e179d040142f0a32dd08b808cf4374237590dbc06e2038101c640e380e66073781c440e4c100a38590cb74df886cf436fa100a286f049e38090723439321b780dc40de706eb17c383918bbf832d219650c82465e0cd29c29455b1c088244a29fd196e866942ea014f018bc1c0842ef26afd0aaa84f548e886fc436628580428a0253c931c462428846f2c3808868406cf81b5018ce865a461b018f4e03435dd0d788684068781b58dd84175018bc2cda14fe853235650488453f21781196c8cb7434a81b101b5e06dc0248a2f390cba8538033b0192819ee866942e702e5c2ef410050bc284c2026181de108b808cf4af789e7865ba6cf4201406694def8233d08d0845c022d06d103d1c12250dd086e9436f036fc1bce0e5f073701275172e06480ceb0b1e0b4506ea0c11a227c2344122109c485064239024fc44b41781196c9bc0032ea36bd0db28684068781b500d8c164b0cb305e0465b2313c19dc0bce4d9f86598ac6865a8264040d85c70cdf853f232d91a9c0daf032ea315814de13ba196c86c406d79ad28244229f90bc08cb647ff81b510dac86840687834780d440d4e0362036bc0db806bc036882f390cba86364633a29bc0c9405a2461f833dd09ba12ad49830257822b419692f901412196c8fff0320819690da886d643420343c1b5e06bc03688197520788c5602d121870633c1c9936f086e2022d03758467c1c8d0e4c86de037103758119e8468445b938f8200229f9196c8642032d21b510daa8684034301a0c0d440d4e0354836bc1aae04fd0281a5e700a0a854002948197508e404dd062b1b3e825285b7423441b591a1e0d3603589b10898f8cb6823424dc50dd0847c022d01b780dca4e0e0dbc0e3f039193938727a1b7839541005089c089f27210a7e451b865988c586c48983040d8244a39990e688736436f01b840dc606e8037001bd8119e96b4201b045c053fa32dd363a88cf45d301ba11bac86de037101c701ccc0e6f039302cdd2014066945df216d80a7819f614fe8cb7422e0233d0dd086de0398839981cde06540805019a50a785f6609108cb647ff814880918091e025c14578244232d90a4613f609108a7e47ff8174912ae095f0a950c7f0a0d0c7e16bd0488453f212a8919c3ffc0b081726196c8fff032ea335835328b664633a16402e941c985df46a250dd2918046df82e58113e6542203c8a172fbf05e0465b21b101b5e6aea10dc1036196c8d3e4350a1a100d1006c406d7836b8d69417811b5e86d943420343c0da806c6032d26ad032cc6ae432ec2ef9213a379e14fc84f809b90cb6469f21a850d08068806d7836b80cb49abc0cb305e0465b233580c7c164b18cf0cb74733039bcd35c31fcc7bc3758d3f4474c5e7417810cb486594320819285e7419040c9a2f3a172e19d6196c8d9f036a019690cb2863d0677019d5186c319e0e0c0e16027f05168334a14f42aac32d90d2a8d2f434201a281b3e06d4036d0484431b45fe8352c692865b432d90cdc066c254d0cb6433c019e80cb291980c6d1054177d0489453fa44d0093a8a77089395768d438401836b065a8467a11a108b24bc61b5e92aa0c6d0c6e497084e383050c5f822d12f18200a233d29960459105f0a7f453b822d80aaa956a119f0cb6434aa34bd0d08068a036a01b680cb48659463f11f4833e866986f3a1bd90dbc06e3039181cd8274432de14fc8a7f465b268a4349811a30cb7a16703418947344fb03bbd09b88d3e469fa1a100d0c0d4e06d781a942e3e065d4296144588d186918cb7c367c0da80c6e466b065a8200a12250b38043d043b020bd0dba86e0436f01b840e4606f5039a0127520141312453fa32dd0b84048003c0a2cfc0f0685d5045b81779270285ca029e86698200a122514fe84920d05a2a7c154e100a473321cd10dbc06e1037801b803430843d043b082f8200a29f9316e8bb603c2a63c0090898a50417a53b80eec89ef0c7597bd8cefa13d833d4196f453f229fd196c859c0cf6a17080f0285a102cf051cd2dbc89f6034203bbd1a3c0d4e06d7813712e3e1242432ea34fd0c64052c034301a94271c32dd285214c8316f04014cb7a1670087a08760417a51450b8404820cea878186cf8c6e853f266dc1dde89ee0bdea67150b84048203c0a65bd0802859c021e821d8167e082f43c1a1b750dc0889f05cb01b780dc20dee039181cd09a8c1005196e996f42ce010f410ec082f43702662d258c86e1033e01cd0265842f6331219a3053f229fd0f0a98f40c78012110de486e103880155514bc053003bca1dd92fbe09ef0bfaa1670c75c10052346199242e101e0532de859c021e821d8167e082f43c1a1b7508b8089f036f01ba0467465bd0802859c021e821d8105e98f40244a65f053fc100509128a7f44770629432be848008d1865bd0b381975021e820bd0dba86e0436f01b841c3c10bd44a78555853fa299c0a720ef6450f2493435741371196c8d3e435021a850d080d0f0344036bc0da20dae031b231b90cb48659467711e68ca7a23fc31e8195a05a798eb853f229fd13de07764298022780aaa93e1470fa1764a48437bc254464c83298859c317b0a7e453fa651513de07764298063d02aac122514fe8cb6465ba64740ef297df0c9601555094805320487a1bc10dbc0e660334a19d80cba924d1b5f0e1e438821b780dc206dd037918b7853fa32d914ce0539077b263ed143c868406af2367c0da80686031b219650db0484214fe8cb7423a02978121e86f04378a1bc90dbc0dbf0370839981cdc071002aaa64310a78426a14fe8cb742aaa299c0a7805390334a3bd9172e18fb43420367c0da80c6e432d230d80c7a19d6196c86ae06d78287d192e19760d4a903918dd0a7f4533814e42ca63bda14fc88df023a01de5146e5f2e091298a34b55062f50b8417d803c0a1e15167e0783422e0233d0dd086e946eb21b781b7e06e2036e8379c0df206fe038101c540e380e4f0733039bc1bde0e36038881c98318a049d4b280227c172c17ce26a30a7f4254829dc0baa163549cf25725089c46fe31761803316504894249050a42722040144872243d314a08e7105f0401453f244510dc206e0037902439121e98a50417a11d40ef28a37300d0a7e423e17fe8244a6145092416aa0bec029f931140779451b988d8200a32dd0b8214860417a239c121e94ca437824129172e06de05d393d183c2a1908248a196a14fe8474052f0594030d4187e447704f8514fe8a67029c85f7077b429fd196e9820424221b840de086f1437c01c400e6806de06df815550e0a053c029c819a513fc0b9709c484a8853fa17852ff80484437821bc50de486de06df81b840dca070507278383c0e200555429c827f8141e850942fe817c50ae809ae022e84308244a29f914fe98030b550603d304686e103700377c0de41838422c8233d0dd0981b436f014681bce06f9073303bd9093a8539023e139e8200a29f93040882f423a8243d0b820785428e8593c18dc9826023f24d25089c044d03c1a30fc3bb423d81dec92452c3d0489437501bd49db410050dc006f20417a11d42424122514fe97fc022c8233d0dd086de06f381be41ccc049d453b939e8244a29f90ef28a370bef85fd52c6a8e1e42549118888a21b840de45fe20912900a439b21b8c0dec5e8e1dec851a0477011f0b2bc1a181a7e1372121e88df0be58785853fa32d90f0a86420b27819690c6c86d4436aa1a100d0c06ae06d78355c0cba8503433d033b80a500a1f02aaa14e477b431fc2f3897c80cb50a1e43572462cb0f4175033ec40291ccc8734439b21b780dc206e3037401b800dec5f0e11be047403bca19080cb48505436aa1a186abc1005085c042c09eb04014244a233d08d08459045b138b8777a5c8d0b3817a04805239990e6886de037081ba00de006e00bd5217080f028b3f03c1a233d08b44be6121c890f4200a233d08d0842c020f082f824ea12a42d54599e14fc97924254829b8bcc429f9146e0c7f052b05038244a5b790d080d4e0b6d04a1c80a4122114fc8cb64bbca16e40b84078143c2a16840b3c16de4342034780d2a0d4e06d7812452e3e12b44921219750a800541031902e3c9d84122114fc8cb64ba785d5c0922849e088a21b840de4090e4487a23b811be1762032ea5c7d1a9c86a843420343c1aac0d5f2eb70a7e46d7a1b610d08068606ab035782eb00ef6480d971d88460a7e865b21a591a5e868603450353c0db4171f0cbb172c03bca5d2d08e84e4a09128a7e453fa44510dc206e003790406c2cb6090e477b2127511dc051a029a0379d29808785450f21b780a50052e063f01ab90e460776434202efd187c0db602e30cdf853f228dc18fe0a560281a355d0d0c06d50b55065a8b5705b002dda08be2e350a7e462b108e83bca28dc0a54140a09108489453f25c30093a849e0248a1a550d2c86840343034f81a3e0d4f2d190a7e465b2379d0dea86de037081ba02dbc8684068f035381b5e12b442a0814d014de0ef6432ea5bd12d4e0779480da16e42c941e1618dc8c3e030f01dd90f068b4f022804688244a29f914dc16e0024ea379d0dbc06e805a78233d08a809d74b6f8d4e8b6d21a101a7c5b6e1bac92fb177f165009b90cb6465ba35381b5e1014427621150189c0c56032ea2d3c0cd408cf4374237590dbc06e2038c81c701ccc07260334a1750166c85de45cb05808244a40291ccc8734439b21b780dc206e3037401b800dec049d4200a2d3c119e8468422d01130417c1225095204920b4ca2dd83c2c1e0516fc1e1614fc8cb646cfa1b410d080686068f035381b5e0d57095a2150014de12880a070a7e4b33822f82c6a968a031b2367d0da286840687834781a9c06a0095a2150426e4100514fe8cb74627022dc0baa0b4f0467a4c380dd086ea46eb21b780dc206e2038a81c640e380e66073781bc80e4c0b36459ba596d0bbc858042e0817080b940669429e847442b92840e0aeb100a473321cd10dbc06e1037801b802cbc165b2c6b05c102e102ed8b20c1005121c890f423d1015877b258790c9c118a0a23161e43270507c36a4147453f41b452c948d0f064b139485ff8bce865b2367d0da286840687836bc0dac11960cbb161b1b3f0a7f433f01a080a9a0a9f02a902a9c0d0205da02ec161986cfa47dc276c100109108a7e42f0212f80980075803be01de50f0a8a370321019690da886d5434201a180d2a0d570248a11c4282c1b51239c1b5a14fc851a03270659834201a0c83bc100509128cb74aef0579d0830160a0334a39990dbc06e803780233d08d084b129690a7e42f0a32dd185e0618030c818680ea20ede078b01f200fb00ff703fea3f790fc686120af581e6913de15ee03f4a4ca41e9c88b60467a13d121741ba2089c058d493b84688a65a11340dd2908a09d305e14af1a17b817bc572a196e8669473321b780dd0446e0bc28cb745ef817c018de0c77031e019940ea8077203c703e5c1f6c0ff605eb83ff90fca87f0430905704116e04014467a1ba10dbc06dd037c820bd08f412da08028a7e42070106009f006300acf83cdd2b5607a8499483f59089c0468437421b780e2a071c0397015d418be08b7166f08b60467a1ba10dbc06f9037e01bf80e0404b644df023d809b213ca14fc94cb437421ba50dbc0dbf037c81bf80e000e0f0ac5222d8096c88f607bb214680c9c0659436a21a100d0651e214fc87a844df853cc0a120f66451b94fb853fa55c02ae4150d4298951e8244a29fd222886e103790243912cc04b205df215551c9c86e30e250a7f454f95198ab5a40291ccc86de037414cb8aa895688388a1b886eb429fd299686e84374a1ba91bac86de06df81b840dc406fe038001bc80e2209bf0a7985555152e048124ab0489453fa12110964155614fe854e054b014c4196e844d0a65a1ba10dd28dd6436f036fc0dc406fe038e0393c1ccc0e6f038001c800e4c09bf0334a17580bbc953242e6a23fc931c147414fc8a361ecf152d024221bc90dc206ea2997048942f0a12c42a4205de4a65a1ba51b7e072002e6a469423a217c60e4c86e206eb14cb888314cb82f0a15f929ec0bef0be305520805239990e6a86de037101bc01bfe0dfe0487a26fca79c25985df432dd2996844d037421ba51bac86de06df81b880dfc0e66038001c98137e100a0274a2efd19cc441a14fc8fb607ff21f950d0051ee0bc2857c4607857e8a61040186d7065a85bb0fbf826881348969c12251ccc8736436f01b8c0de00dee037b0127508a208e7025421768487c12250dba86e0436f01b840de00723037a8243d28402efe091285e1465ba18c00cbc067c02ef22538172c09ce4274a2fdc312c11342344243d227c42f60de086f2482521b780dc20e66285d041e021009ce853fa32dd1bce86f4436f036fc1c3c0723038701555177c867c0a7d041e090904014244a32dd0c60148f0417a113408d086e84374a1b781b7e0de7037f052690e00072d024ea26fc0cbc09ce4274a239c099a126f0c4b0489465ba379c1ccc138f024ea19a508d088e705cb928b894484a88244a1b750dc086de037081ba00dea0468444f049d8244a32dd0dc092c6437082e9c0dea0734085ea4cb024ec41e8633c21bc086813ac0200221bc9d0429f90d00064e28e30a7f44fb8776832ca1b510d0806a90357013f050fc29fd13ee1cf614fc85e0465b218e00c7207fe43dd21a00184c051d029a01340195c918a285b06a206a712c0853fa27dc7934122114fc8cb6429081f390d00152a091286e0437081bd40e681430093b04004219010d4206c4fbc9fe430fc272c14d832ec30f8271c18a05e741b649dd41a0d1a1c868943420343c0d140d9f036c8363c27744476131e138e222e177a080086830a0aa1098206c1a0d0d08345a196e92c649e190bd82f0232d90c720c76143f0489436ea1b810dbc06e1037801bd4217a890f4252849d88c48a1f853fa27d813ee1e4a0800840d4342a1a181a3e0d4f256906a90357013f050f4503020041a24206c29fd13ec3d3e14fe89f60f4106c546c72363d0d0c06880345035780d540689027e0103508f0287a0b5a8b5e466b85c9830e8bce82f02307c9e9c10010bc0886704370103525908689460f818440d140d8f179d068a1b1f0cb6436221b190d080d0f06cf81b64207812e2215305e0465b21858185c18d614fe8555470f21c450dbc06e209c78375823441a181afe2d9e0b922d7e0b483efa15ac2f3a24481ad60c222f3a0dc21cd21ccc19a608e8090f49e424220378c1cd00cd2872525db132c0951040142f0a13040988283e177c8b97222f0489465ba1275096805d60232a19a50b94229e14fc8cb6467f107b89710c67824ea22d8467c4bec6eb432d90cba8c3e063f12dc8818a15f10dc238be247a4b4e1c3c8711438921b780dc406e306f3837581c9c409e228c2efa0944124608681036187c31ba14fe8cb74467a12d91bac85d60371019a50e220a5f0aab06d60cb305cd0bbd090f489f10318987082f8200a12250dba0de70417a113024ec10051b7c0e0f0417a20f8083c283e135e057408610489437a81be8223c127608028489437421ba90dbc06e1036e8379c0de4082f422601078995c100509128a7f423421ba10dd28dd6436f036fc0dc406dd06f381be41ccc0def038881c98105e900a09ad012750a7408f624910489453fa32dd11ce135144a782e5c0aaa8a760cd30a7f465ba12a10bbc8532222f04ce0567042383200bce8200a122514fe8cb7423421ba10dd286ea46eb21b781b7e06e1037101b741bce0e6606f781bc80e22082f4805011d4090888f6024ea29780aaa84a8453b02e5c334c121111ec1276187e0b3f02ae031b9259086d1456b8343c0d6c15ea255431ba17dc86c84364a1a100d0c0daf036811d5897005e082e10fbf8244229f912de096e092305d5177d06e1203706f0436f07098244a1b750dc086de037081ba0807c1728334c412848741001251813ba0bc08cb6430b030b8633c2c990b3a2bfa0c802d7a0b448d0f0d7906e20e4d0b9623010401473321cd10dbc06e1037401b8008d0844e105f0bbf484f0669866b11f482ea0bbe8244a29fd196e853a053b012750cd286f643718736836f0e66861f065d881c86a5895882f3918ce92aa0d890cb6432d21b510daa86840343036bc1b6e0cdf0cbb040042f0232d9081a868348f2a1a100c2c0c2e06cf8c67864b0659820024264206c1b750dc086de037081c8c0e68411209ba40520cb48bee436aa1a18364c3ffc169e0b4e0fc308cf4941871c82ea85de834306ba84eba13b118ae115a196c8c56083d2428032ec35380d88107a09dd06841b3f05e042fa82f9c0cb4919818dd06594302a1b510d08365a080290bd437081b80105e844e023421ba11bac86de0371039980e4c42ee1b7c8dbf1bbd08cf4234222dc8fc41168417c1b80417c10a0276412a10dd28dbf1bdf0c7f0cbb049d422a0379d119e86de0dd105c90b5b0489423421ba10dd286de06df8379c1c6c049d45cb058e887886e9853f232d90d3a06d8032ea14b014ac133209128a7f44fb8114008d086e84374a1b781b7e0de706f78491824ec100509129255436f01ba008d088cf4227022dc08b4049d4417a1bd50dc21b82249612261ffe0d7f036181b4023ec05d216cd05630af50684069f04dc86f381be4093a85d5045b84b685cb04a886d721a200d421372091084ed4276212b822b41348276c32d90d068d0e43420343c0da81232436c91e9832ea192867bc12b42a5417811b3e06d40633a2ffc32cc1781196c92230633a2ffc189e0659432ea1b510d0836be196c8d9f4368a1a101a1e0daf036b019750c941966196c8683468721a101a1e0d9f036a01b6418ce86594677065d837421ba50dbc0dbf037f01c0085cc19382dac29f914de0c5602f0213b91a9c8d4f434201a181b3e06d403628319d0cb48be6179d0596162f089f093b06841a9d0c5702cf0636864b065d83260659865b21a551a5e868403450367c0da806da0633a19650cb4864a066b065d82f0232d90d068d0e4344a1a101a1e068a06cf81b500db20d8f032d22f3917cc063e0633a315832ec18f832ec343c363417852138862d23210684068781b101b5e06d1211b05e142ba010c1182c2cde0bc28bf623810c27061307e68320065a82fe0675853fa17850aaa91b8431702cdd0c1813d608028a7f42f0a32dd0be291ab0334a46850a620ace04df020bd085c13ca08028c5e059ba19f510bc0b6f0aeb0623026684e8827c0a7e868786d6865ba172819ce163a0bc2856502bf215f1232a0c0f0be311190dad064c179d0c7e0cb505e142bf215f117de05950b190c170cfb0cae4350a1a206d74461c36ac1a1036a41b510d081aba0da086860d7d05e1460b818242cc4189033ac15940ae015f21bac91064371017280e4c2efe0802916745cb042f5177e86e1039221c990dc006f206df81b881bde0dd602542239c105e88760232a10b0487410050912915d443b010f4105e86e0489e81b840dea127609129150082502ef9121c8723439321b780dc40de706eb012750962119609128cb748a2012751bce86f6436f01b8c0e46073605dfa172888bc1225096809660232a24390dd486e10de50cb7436ea1b810dbc06e1039181cd021a442f610ae233e14fe8cb746f3a1bd90dbc06e3070f01c8c0e6c055545dfa2ef90b94438209128a7f425a8437d0aaa85ca038922efd0dc6393a0baa12da179c861c18dd08b7119f06a0468786d1881c049d82ea066987eba11403ce4122514fe8cb7437a81c400e4a0734085ea1275177c84b502eb015550ce819a609128cb74374237590dbc06e206f3839980e4c049d4334a17585df414f0334c10050bc28559055b01f49172c0bbf48528b1786df8e368244a29fd196e90d605dfa2ef90b9410df024ea379d0dec86de0371838780e6c0555433e06698244a29fd196e85d6025a819a50aaa8e66436f0e1e8244a432453fc1b84392c433c244c2ef90b9405d60cd306ea037a81c94119c849d425a0bbe8391a1c991c9c86de037101b8c1bce0dd6038901275119c89670aab0725039a040285dfc1b78381426fc4e74100109108a7e446b8103509f884fd4214810a80c88053405f724051132c13760aba2c3a14fc8cb6481e041ec6374422471b417c5137e04e945fb89ce83632343c36cc39990dbc1c8e0ba8062d166f066a0cd305e0465b21a0d212241d60bc08cb6434aa41a50d0806160617101f853784ec881e1087829a0146850f436fc380436fc392436fc707c1781196c90814617041e9207e197614fc85e0465b218d10c6c8616067f865d82f0232d9185c41620800843620870a7e42f0232d90d068d0e4344a1a101a1e068a06cf81b641b1e417614fc85e0465b21a551a5c8d2f43420343c0d140d9f036301b682078065d467f840fc0c6c8629179d048847ff81f18248c175424ec2ef9177e85d505cb049d8244a29fd097204ba093b0de7093b06f0437921b780dc20e660392840285df42198206c1221196c891f0cbb0a7e467f830dc637429f919fc0c560c6d06860da106de1bcf0bce4206a363d0d141a260c381616094a2efe0e68100a20550401437001bc8105e847c121d06ea037a81c9408d088cf4244a2ef9177e84b404a7049d836f06dd86cf8634853f229580a30152a080286e0037902439121e847c023a882f853f227b84ebc29f914de0c5613bd06f50467a22dc24ec127508b020be14fe9001196f0401437001c180e10082f44ff011d4507c1a040d0419a6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13886 17981 == neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13886 17981 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| pos 124)) (b4 : f 4 = true) (b20 : f 20 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 41, 87, 90, 113, 145, 153, 168, 207, 212, 248] := by
    by_contra hno
    have : (neg 4 ||| neg 20 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 72 ||| neg 76 ||| pos 84 ||| neg 103 ||| pos 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b20 b43 b45 b56 b72 b76 b84 b103 b106 b124
