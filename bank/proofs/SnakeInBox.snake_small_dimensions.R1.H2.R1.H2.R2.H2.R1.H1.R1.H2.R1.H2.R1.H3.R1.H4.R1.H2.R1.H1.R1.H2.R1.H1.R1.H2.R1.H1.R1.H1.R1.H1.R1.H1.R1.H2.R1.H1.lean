import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230797))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 31338833174537)) (.fork (leaf 57727112241161) (.fork (leaf 31338833158153) (leaf 57728185999369)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))) (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 96218744414351) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 47833655336967) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259986953)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 59929625468997)))))) (.fork (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344237589254090412032012)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609439695047))) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 134704738771093)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 65426915254343)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 52232641372183) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804116066455) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582734) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690018385)) (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129722695761)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69826975162455) (leaf 69826975031351))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))))) (.fork (.fork (.fork (.fork (leaf 136905775554745) (leaf 141303956300009)) (.fork (leaf 141303956283625) (.fork (leaf 136905641238713) (leaf 136904835801273)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599003)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4210951) (leaf 4260103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4325663)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4276537))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4309359)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4407695) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4522391) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4506023))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4506085) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 113261912113206)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 37716295688)))) (.fork (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38387613732))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 39193231434))))) (.fork (.fork (.fork (leaf 40133034092) (leaf 40267268206)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061)))) (.fork (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5145195))) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669)))))) (.fork (.fork (.fork (.fork (leaf 5309055) (leaf 5374599)) (.fork (leaf 5390985) (.fork (leaf 44297167421) (leaf 44834103871)))) (.fork (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 45639508545))) (.fork (leaf 5571231) (.fork (leaf 5653161) (leaf 5735091))))) (.fork (.fork (.fork (leaf 5817021) (leaf 48458424905)) (.fork (leaf 5997267) (.fork (leaf 6079197) (leaf 6161127)))) (.fork (.fork (leaf 6243057) (.fork (leaf 6324987) (leaf 6406917))) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f30a9589d8269d30c010fee87ffc2fd23e690fdd831ec3a7608bb0a9d8299c144e0c7d046c82a0c3a820b19061082abc111a15c30f168ff827cd30c010eaa87f74634229a905ac87d6411b20c8305378207c65a20bc10ea0854ec3e761d3b045d8279c182e3dd10ba985474181e1e690fb882f54144a29e10b354a6a65a521fdc98d4c32b44c5121a993148787466812ea98bee875644f420a6f04188af84115a173d0b4f89b443d3524a98579874aa715308010bee857f416b21f590b9e829bc103e1e9b05798342c3a5609ab13784b4a6195a0c7d1328898a2725308990f8c8c4a618fa08d90ea04f8a62ad61e631b14c27cc16b526298600820c418621ea11114c32443a813c29860082e243aaa0b551de487ffa50530c0105c48755416aa1fff0f418b32477930a850b42829bc155e1d5905ac8a54441021eb904438321c3a76173b0a9d85bec2f0e1d410448877442ea2090512a84b32673620a6f0600875542fba1fdd0fff8264c521227890f9e829f4626208f305cd8256c14861dfd10248303c174a1fa5040f833bc2eb208990609882043d72358118d08321c3a820a630b9d87dd42d86304985b3827f240931d551c9889dc47ec21eb893c4c30043aaa1fdd12448303c7262151d13b88e3c43d72081f046c8320c2b4a0cef0f8c89a263a823a898a9d87cec3a7608bb04f38305c7ba217529244c30043aaa1fdd05d287e94103e0cef0bac87d6418fa0a670ab3874ec3d7608870b5d87ae43e321d409484c75542fba2b710b3e879f412fa2df10607879a417aa166b0f35823cc15e6152b0f1585aac4ec208050abc82d142d3e1d910557833bc115a1d191040820c25be308011c9889dc43d72081f1178823cc1216152b0f5589bc64ec2080505128748414a122f18b1582aac2af20b451a7082aba71e30c010fee8b2c418fa15a117b8c299c6ee33ee104c449dc62eb21f5916584adc63aaa31310479858ac2cd60b9b05ea879a4181e3fb1125087a6c15e60d0b0e95826ac4ec208050b4f87644115a08310fdd882043a7617e905338c6427f6317dd0521857f43bfa0bfd1658830142eb20b2b040f87bcc2b5616249cd8c75542ab21d5905ac8207c59620c0f0f3482e9417aa166b047987aac63a12cb1860087f747262151d0f5c8bc4418fa0c990b7e875042a761f3b0e9d822ec13ce0c171698cf7443ea535318b0e87d4a4a630891047c4e4c62a3a39909498c7874732131318bee854ac2d36173d0efe87ff418093a318530875843d0132319ee882ad2446317dd0fff859ac3cd608f3057985a6c2c161e2b0b9e834442b860b7893e8c2d6c17aa09f30ab54cf462f92175111f04f74616aa0cd30bb982dcc3e6539d198408799a53a31d3b0fdd4c7467e4215590fb88207a5da3095b0f314db4615e61e2a9368c2bcc3a5624e09568c200c114532d18fff8774418621d910402854ac11e6095b0b3187cb43e46169e97a8c22ec3ccd3751845d856ea4ea30b8905aa87eec10f61d3b0b9d85bec2f0e25518be487c5411f12951860087f74163217191728c75046ca30c7d1328c5aec3d7615669528c74ec14cd325185008344244a30c7b06184f1462e7a2c51847985a6a68a30af30b55491462fba1fff0b15878ac11e60af30b4d8556c2e7a166305018af8267231f7304798202a7b2309790abc85f0c1a2125918b5c8e64645c2291094c8c33041a2131918400875543fba1fff054289d84100a0c0505288768c3a421579055785c643a320c7d067787d645022081e9788c300417120a670f338559c3a7608bb0f5d87eec2ef609fb0b5d8b04252230c0105c48221c150e16870e9d822ec1576153b0b7d831ec19f62c118ea0826242b121dc119f04a0462b4a0a249808c221c2d7120118e9d8221a7fc31fff0abc8798c4fc31e2b05798556a57c32ee10fff4cf863b62272091f0c2e2416aa16fb062385f242caa0d0494f0c23cc3d5531e18ac48299c7dc31d3b0bbd4bb863a4636e18b318301412b608f30a954cb863a760c469170c221c48822ce18e9d85bea69c31d1906774938617321d5913b0829ba61c309891070c5bc42f913f61840f8569411320cee93b0c75543ffe0a850f918301246c308d9063e4f5863fba0b4304a1831f24ac308010bee824343c1a2a61060187a0418ea173c9330c748c2e793a618f9689a0254c317dd0fff87dcc2be608f30ef9833ac12b61d9b0f068598c3cc60c030ebe85cf24f431fff0ea882d4453420a6f0b4f854ac3e4608f31cd0c256c2cc529a18ec88da8263431fff0f16824b44d02169e9b50c7ffc3aa20b51053785a7c3e4616049e50c75642d712ca18fdd874ec2a7524a18bee87ffc13060b830b9e482862ea217c89f90c2e642ab20a25040f49c862f9215a90ee84ac863b1208d3058e85c742bb92d218bd885f226a431d550bee85cf414061d39059c85e942a312e218ec48234c17a617d305a44a8863fba08fd04cc48886180237c10ac4823ec19f608bb055d831ec2c4e0c310be085a326f830c010ee08208457830c311c6085a3247830b890618820c42d2215510be44e706180222c104c4823ec19f608bb055d831ec2c4e083104d082a3245830c010b50876846983083105468e30618f628c1845d8289a61831fdd0aa18590c18f92f41860087eec2ef608310b50826226683153b0f9d874ec11761fbb0bbd827ec528309890ac48850617120c310418854a42b5217c89d20c7ffc2a5a17c30f3148906195a15750b464b1063a861e43063e4910618020b89054385a1c11760abb063d833ec131215890b5085bc43ba23d818a9485f225b030abb0b434d6063fba153b0b5d874ec3d7608870ab387ae43a860c7c9340c300417120831061882d443ea22c81864885a4449031d410be487cec610308bb04fd482063fba1fbb063d874ec11760a67054387ae411720b0305a1831f26a0308010ec48767c16be0bdf13004840618020b890af0877843ba126018f4082d242de632018f798792a44031d890557876bc169134018400876243ee60a4b0f408797c1691) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc49146c9234791b177b1646c74ec14ce30c09246c30042b12270d0ea087ec411de30791b86ce7446181270d8b5d8ec363d76156718604cc3618021d890eaa8234c3ffe0ae50b7287b9413ca09570eab876dc2f6e084f052787c7c113e1d9f0bcf87e7c10921e4904e988d1459aa1e831b6a820bc3d0a3c7510fa87694103e30c105338799c2ace1d3b045d87aec2ef627c490fac30043fba26f511ba826224deb0c0105aa855c456ea15890438875043e7608bb04fd8c364103e2775053782e14195a334093bac5e646d8a0a2495bac30043fba23758bbd87dec3a76173b0a9d8299c13761d41063e8324411fa1f7d193a8288274eb0c01164082e2264eb0c010a9d8c21278eb0b550fff85884476a33b50f16824b42d3e0b510efa8ef547faa0b85149a829ba676b27a11cda48ed63aaa1da5040f857c44b6b2f7118604e6d610020b550fee87ffc5c6a0b850fc2829bc155e293504c48ff542ef608fb0efa82c343a7608bb0b4f8299c18f61f23063e82f442cc60a7d0ff08256c48a209790479820643ee61e80949ac55c42be2081f0bcc8ba525c6b0b891dea82c347faa16f118608299c3cce1d3b045d87eec2ef609fb0ee88f6042b113fd584c485e842ef61d3b0edd4ef5618021fdd17a0820c43a760c7b0533822ec18fa08fb051387df413121da10f864db5616aa08451eb08299c5e221d3b06568bd0259ab0b551a4a8588441aa082f04228964241ab1d550fee87ffc3d0a3255040f857c41312177b057d874ec3d760a670ff385f9c7caa0c7c90aac216457c13e5586698f7443ea6175305f18a95611261f32992ac75543ffe1da5164a826242b12157104588de543b061f8304218f6526f2b0b55174a85e6414de0b8506568e7027b2b17dd0b9e85a6c11e60aab0fad8278c18e2174506774ba5610020a250f55826ac11e60af30ae5833cc7fb12c959d9287f72692b0c010fee8e7945e220c7d1d0a87504195a22209b8acf9e460f22bd90b7d87bec3a76173b041387f1c3fea0c8c9c8ac20042fba0a59062c85cf43d0236158ecd898563be615f29d0ac54ec16761f3b19a0874ec2e7608bb045685dec104e09e70fe38305c13121fdd1d448f7443ea60afd064685bb43fe92de584b987a8a6bcb08bb060b8f74273cb0801060082d54190a0b850fc282114116a0a6f0557820bc6e4a08590fcc85e64103e21651ad287f646aca1d4105a087a043ee608f30505858ac12b609791d20834426acb1fdd0b5d8cf143d761567063e4859610020c010bee87ffc3f063131041c85cf411e61e9b0ecd858ac15e61df304bc855e43a5615f30ff08768c3d02160505a0832b43b221d41165082f426b4b0c010fee8aa9416821d410a9d85aec3a761ebb04138559c64892aa5840085f743d021f730af9823cc3be6080b0ae58766c3ec2173d060c85ce26e4b1fdd1a928ec962ef60cfb0e9d82aec14ce162719224d49618020b8904c4856242ae22c251b6282894103e1ef10bd885f2413f608bb0f9d8c212584b0c0105c4875543b4a17a5040f833bc7f8b1ef105d887ec4490127c584fd85aec60f21d4099e2c334c2a761f3b1d44874ec1176089304f38305c3e660be30fa94bb1659c217c89b62c20042fba1fff0f55826ac2b5608f3057987bcc2b961e9b058582cac4ec208050602829443c421d23059c8cd163f06173c91a2c2d543fba0b9910428fa14448a0b850422857641a0e0b070e9d85cec104e16671922c890418f922458eaa87f743ffe37591788820bc18fa1e851902876942f4a081f0677896142ef60afb0e9d87aec3fce17e7128249616180209890ac487c943f6226889f42cda145e2230c09b42c300416aa0b850422857641a0e0b070e9d85cec2ef60b3b1442c5624610b08710ea04821618021fdd0ad0826242ef60cfb0e9d82aec14ce16271682c31f4618222409282c75543ffe3759041787a14640a17a506778c3047ba20c130fa94c81618021d550bee87f743ffe20b90f418760c3f06173d0b4d87a6c3b3608f30579877cc2cd61d2b04d5857cc17aa1e690607854745b722f790ad082e841312177b067d82bec3a760abb0f5d8299c3fce16270bf3831f47ba20c8d057e87d4a5ef30c010fee8bc4418fa27b91cbc875042a763a890e9d87c947b713979911087dd4115a3bd91f3cc5dec19f60afb0e9d82aec3d7617c70ff38589c2fce3dd1064685d4c2d261ff4983cc2e24131215890f78876c42f9127b9840f87764144a0d070ab88ddc27b73177b04c44b6e610020c010fee8320c751234b90ea082d0444421e81045685a7c4ec20a6f056c8207c19e20a249a5cc5b6473820a6f045689d842d3d20b99f6c8303c6fb21fbb063d874ec1176153b0b7d85f1c14ce08fb0513884e27273153904bc8c4e66da21dca909ccc3043c3a0c0105c487f74131215890ad087504444208210ed8822b4191a17c90541827c43fe93fd9859c8a3642a7137d98656886a24fb308f304ad4ef6610e2158895ecc77c4143a098891ecc32b47bb31e9106184b7663ffe15230e9185a7c14de31d984568876611a208309f6cc20043aaa1e6905ea859ac12d608f30f7987dcc17960b39126cc31842ac21e80946cc23043d0130d985c488366131215890f788b4826eb317d9141485d0c18021d550fee8f0a45e322a991f4c833bc733220810f5c8c684110e0c870b43874ec2e760abb0a9d8299c3fce1d4705f3831f452620a7d06078baa4174a1d41040f855647ba20c1305378554c65a20b250ee082f1273332299044c874ec3f7629a89f4cc75543f4a15a5060789dc4103d2a998fee87cf44f1122998a9d89e2418021d55064c822643a820cef0bac85694103d2f198fee89fa471522fe90bf48d8643f760c7b0e9d822ec14ce1fe70ef3831f47ba216fd1a984b86611e6171a9b0cc755463422ea916588a544181e0aaf0f3482f543cd60af30656878ac18621fe104bc4bfa64102358118d449fa63aaa1fdd053e8d3a441021eb904438e4c43a760c0f0a9d8299c3cd22629063e82f54115a0b590b3585a7c14de) (ReplayFast.packedGroup 6 0x1d9b047987bcc3be6170b0f25857cc4ba71ed104e8830442c223dcc90e9c20042fba1f730b4d8776c495a1d5b0f7982f2c2e720b39040c830643d0228d38b2c85cf261a7171b064d823cc13e6169b0eed82d6c56a72c2d12564cd4e16aa1fff0f16824b42a5a1d2d05968277c59463bdd132985ebc3f0a33dc9329c5ee410021d5505aa85f743ffe33dd0e9a82e14108a0b6f0e9789a4c3daa15d516d68292c3c9608f30f798572c2c56099b161688c8c103215390b9c821642e82173d0ae185de24d270c010ec482e2444c6335d177e8c44c7f860b41040c875042a760b3b0e9d85cec2ef61d2704538a2f417a20c2d1d3a85ca4175238bd1cd14e44e16920cb104444c44e18021d8905c4875543ffe17a30fd18d4f4585a0cbf045f82d041032169b0f4d8266c2ffe1d41047982bcc3de60bff0a9d858ac2cd61d2b0f25827ac3bfe1d3b04c6857fc3c0e1f3f04ff826643dfe1d3f0b7f82bfc19fe08ff0fbf85dfc16fe157f0b3f821fc2f7e1dbf1f3182f443b221f51121e85f2414721fc90f1f82d24157e1d950f5f82f542c0a0a79049f4f98e3b121d550ff08e9d42ef217290b0a82d2244c70b8905a8877d4105a1f270e9d87eec2ef6082705e885a442f921729177e8f68c3d06097504464f68e3b122903040c8f28c7347170f0ab085ce42b9617cb0479827cc1496084b05a4832c445470bed04444f28e2de238bc9651c30042df61efb04fd874ec2e7608bb0e938229c3e76315d0ea082d443bea082c9191c20043aaa17dd0fff829a42cd20cd50aea8b6b46a020a4b0b258792c3f3208f3057987bcc2b961d2b04cd82ce42a721e21060c899843c093fc3840082e243aaa08d30fff8bbf44efa290319ae88e0c3b2215d10fa885f243f9227430f408d4043ee60cf30b798765411e60af30f79859ac12b61d2b0bed82f543c2a08330b918318c2cf2160493a1c76243aaa08d30fff87e6418c2170f1e21854e47a5a15cb04798292c2a561ddb05a4890f43b2a172305ea8785410653c43860085fa43fd20bef05d88ae0c3a76153b0ea0875d4169a0a211ba885c9a5707177b0f0e8562247070c0105c482f4419223a750ea085ca42a760b3b0e9d85cec2ef608a7061687e7417522c830630892f2590708010eaa8234c3d0235010fb985bcc2c2a08f30f798202c2cd6171b0bed87d8417aa0bed05ca827747207159d04194a40e10021d8905c48755411a61fff0b1082d443bea1e81041687dcc2de61f27047987bcc3a76162b0b358256c3c9617db0fdd82f443fc216910be485ca41692161505ea82e5410660bc3063185fe416f12efd8eaa821942f4a1da50b878747c2a3a20fd05a8877d42be2082d04c48fb843e4d20fd86008b3342ef62d5d0fbd49df610020c0105c4875542fba08d30fff8c2f43d0216210fcc8cd74167215cb0ee585f2c11e60af304f98292c2a56169b0eed8582c3c56084b14de8750419220bd10fa8890f42f920ba3195685c8c3f92173d04198344418321e150bbc4a6f61712153b059d874ec2e76177b0e938229c517a0c2d05e88e9d417522c3d125ec5c3c717b1e1d04c44a2f62ba22d3c985ec5f743ee615f30479877cc2b961d9b0b9c82ce4183208590b9e4b4f612ea0b4c9a9ec7ffc3d0617a30fd1832fc117e17ff05ff877fc2bfe09ff0f7f85bfc15fe3e5d19ee4b0f62ee20bed0f84490f63b120b890eaa876443ea21e050be4876543f920b489deec2e244dba0b5499eec2e2416aa2add05a8877d4105a1f270453874ec2e761fbb0f7d89a044dbb1d690bb485f2255bb0c0105c482d5466ba26810eb485da474ea17c90b7d827ec3a7608bb0e9387cec169a2b5d8eba8750266bb0c010fdd821ec5abb1d3b0b9d854ec164e1d4118aec75d419220b4c9f2ec200418020b550f9a874d4170a084505b7874bc585a169b0f4d8266c3b3608f3057987bcc3be615cb0b3587fcc3a561e4b04f5857cc5b5a098d0f4087cfc2c421f99067f823fc3efe177f05bf8d4743a821d75064882d343a4e0b270e9d85cec2df6087b0fbd8309c77da0bd10b46822343b22151d067a85c3c2ee20aa09a8ec54ec16761f3b0e9d85cec1176177b0583827ec2bb20b3f04bf829fc10fe17bf0edf8755477da3aed043285e943b4a170f0a8e82624789a15889df6c20043b120b890eaa8788418c21e050b8787a543b2a151d04c48747c16921ef11376c7f242f913aed8eaa878fc12720abf0b5f87afc137e15bf05df87efc18fe1e7f0ebf85cfc3f72087905ea824fc17f215d10a9f4f5b6180233411110875024adb08b50fa94e5b62df21e35067c4c5b63aaa1fff064285a143d0a17af0e978a9b616321eb89936c5bd43c19226d842282d5278db08f305b78256c48db1fff0f318598c2b860bc31fd6c5f7411a61fff0e9185c8c575b173d04198266c7b5b1ef30bed4b6b63b121d550534859a4169129ad85258792c2a9608f30f79877cc12b6099b041d892b2655b1fff0e918548c16de08d104ef492b62fba08d30fff8798c2cc615c305e18dcb62e7a092304194ecb63aaa08150ff482f547a5b166b04b5823cc3de6169b05e58b0b42a71212d8479859aa7c5b08f30f7582fac3d1a1ecc9d16c23cc15e61fcb0f158f0b62b7209789616c5f743ffe1d8319a24e0b616aa1eb9055c8761417b13fcd8579877aa5f9b171b0f8d823cc15e61eeb0ef58263414993dcd85a482e443d0135cd970c85a6a4b9b1d290ed64e7364d9a0b5494e6c2d6c639b09f3064d487363de6089a9f66c297416912ecd8a9c854842e7126cd8f8a82be2759b0b55042287ae2659b0c9b0eee48b3611e6152b0f024b336180209890ac48f134451a2d4d0ea087ec4104208ef1b8a8c1e4115a16fb11a6c5a347a9b1d3b04134b5363fba153b0f9d85aec3a7608bb0f5d8279c182e1567063e8e9367caa3dd10fa98304c11dd3c4d860082e2417de3fc50e8f4e13618020b890fee8334c3ec608e3057187fbc2e3e3d8d04c48ff142b113d8d860082d542ef61f7b057d874ec2e761ebb0a9d8751c2fce1d410ea987ec42a6a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17030ba987ab42aa52cc78600875543fba1fff0f5c85ae463f62951058c87c0c15060c830eb787504150a153b059d87cec3a76173b045d82e1c13ce08a70ac3858b417721edf049687c8c3d220b550fff8774418d20cb5049a85d4c15f209ed0b618298c16b6085d04f98cb32670f0c010fdd831ec3a7608bb0a9d82a1c50f529878fee8a54418fa1eb910088299a6d0f0c0104438321c150e1d3b0b9d822ec2a761787063d8750411220b1912bd4821e2fba08d30fff8298c1646152304198a6ec2e7a3d078f3e856ca5a0f0c0105aa87f744ff61d410a9d874ec3f76088704f387ae42d722951064185d4c196a1e910ee84d01e11a61fff0fe5854ac3bb609b904198bfee2e460c049bfdc5c8c106527fb85c48334c11220b190f5c8321c5df6173b0af285f942f0e08f898fdc7ae42d720b5914a84bbee180208870543874ec1176153b0b7d831ec52f52cfb8a9d87cec2d761d3b045d87aec13ce0c170ab387f7419a63a891ee88324c3e261f53063e82f8c3e65257b9fdd82d5272f70abb05f34a5ee3a823bdd0448877427cf70c010fee8334c3ec608e3043782d4c13ce0be70e9d82aec2a761687143dca9b43a81307b8ea08326418f93fbb8f7c824d43ba137bb8e9d8279a4f77173b0af34eeee77ba1dd095ddc234c3ffe171b064d823cc13e61ddb05ad8e2ea53771d89046987a74133a214a975dc5cec2f0d36bb857c85f543e093abb86568df6a55770bfd0f394caee10ba15dc915dc2d542ab208550b5c884ec160938bb85318770c106530bb8f0a855e241771d890fff8598c6c760ccd041d857743be616290aa582d225a7709f104c44d4ee10021d890bc887e446e65313b8ace857724277201106234f8ee3d720a130ecc4d8ee2fba08d30fff8598c3cc6152305918912a58771d8905ee830a41111383b8f8282dba50771d8904698292c3bb62fdb9c8182d226fb71d5505aa87ffc74961fe1152d874d4166a1fd51d2d85c3c3cd2275b06488cf7466963a7519ae820c413be1d910ba882dbc3e46097519ad87ffc3e1a168d067a87a0c2cc63e2d04ad49d6e180209811cad8cd6e13da1e9119ee85ebc13be240b15a54e56e2d22334b15758300413423f6b14e8820c24cb70bed15a54e96e11ca0b54952dcbeac2e1e2d9b16d68292c3c96154b0f48823cc3de61df30bd78256c1336083b12568efcc3d062af291cdc89ac13a13d9b8fb482d525b371e1d1ccd89aaa4b3715c10f404e66e18020b8905aa87da41922169119758826c66821d4117a0874ec2df617c911e085bc418f60989045d823ea41370b55041a82114170a15d10e9782dbc6a361e831e8dc25d42d192d1b8622824926a371d5512368256c2ab61d5b05ad823cc15e61ef304f985cac3d561e2b05e5855ac75d61d3b0bbd856241312157119f587fa4102a17a50a9c825e42bf20bd499f5c7554188a29eb1e2687a542f321da505124a7ae3aaa16210af88747c3d2a17990ed28ba5275d73f6b1575c25d43e1932eb860082e24104e16270e9d82aec2a7616fb067d8c3843a813f6b860082e243eba153b0b7d8201c10ce1d410be48768417ea1df50bae821a252d7278b18b5c7dcc2de615f3047987bcc3be6095b0bed8766c4959226b8f1085b4278d70a5d062e8852a68d70c010eba8770450d7168d0ac48589c7f570abb067d4beae3aaa1e69175589aac735630d30e978ef742df61d3b04138d2ca735709751dee85bec3a761d2712194baae4d962aab1355c7a442f5d3aab860a824a255570c9110958b2ac6e961d2e9655c75542fba08d30fff8219443a608f30ae5859ac12b61739059c8798c2cc60b7d050182f0c3cf2173d05ea8266c14e6380a9095c762417121d5505aa87a0c2d22374b0e9782194585a169b04cd823cc3de624b30b0e82aac3c9608270b138cd2c3a760abb045a85bec17ce1f530be485b8c1426172905f782d243fd20c150558833124d971e91064885ebc6e961d2f132587dcc2de615f3047987bcc3be6095b0bed8766c56a5374b85aa82114669634b295a5c21743bb9334b86008209c144e1d3b045d854ec2df60c7b11e08750242970b4904198552c3be6083a9325c936410013a4b96f98f02c7d15324b85a48892e6402099a9e25c5d043d012c4b8e9185c8c4897173d0f61820ca5097082505224c12e3b1208d305258776c6f17303305a449e2e1002086104b087a0267170b4d0b468f62e164e173b06134d62e41c21d4092c5c74ec3a4d398b96708ef72531708010f3087e843d013e8b84ba82d343a4e0b270e9d85cec2a7616fb043d87dec184e390b0b878ef741862080105aa892cc69661e830e978558418c21e810fc282e143ee63c6d0bd74e42e17120b550f0e87c344c162e0b8ab482da42f91260b8600826242b121da118424882e14e60bd49e05c2d543a6a0b3510054902e6de60b549c05c7bcc2fb608329805c31cc1065200b8618821ec2e760b27169e49fce11ca2af29df9c2d543f0a08450bd78ad4c3a5d2df39fb98b4f26be7158912f9c5cec3ef539f38bc385cec190d31f38b8d823cc2d362c2d15994dbce61a61f650e974ebce150e16b89579c2d542a3a1f691e79ce7047ad92cf38b8d8326c49e708f304f985a6c3bb60b5b12564fdce17120b550e9382c9c3a76173b0b7d821ec3ef60c271dee830c43a6a0b850fc28211416de17af0e978eecc2e5217c91239823cc2d362c2d14398874a48e7095b15d9891b250e71d55043285e942e1e0bef0a8e89ece176215889dd9c8ecc57671e8312594cece2b52098891d9c762417121d5512368256c11e60a4b10e982d2410ca1da50fe485c3c3a3e17c90a8e88ace3de209889e59c7c2419521ddc9a59c5d0c496709750b0e85a3251670c010f5c85ae43e3217590ea04dcce169208110f404ecce72da0b549599c5f743ffe089b064d87bcc13e60bcb05ad8a8ca526717dd0fff87c2c19161ef30ef982f2c2eb62a33859c85ce43cc61663050182df42e7924338aa685a7417da0bdc9819c25741065203386458974a7fa708010ec485a6c1336) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381f8fff85c6c11360c9b047987bcc13e60c5b05e582d6c167216630ffc8228a5bdf0b5d04344d7be168a17450b60826c253df08f30fb94c7be2cc23a7690f7c2d543f0a08ad15798c3042c862f1105a88ef5245df1df50ea04f3be13f608bb0f338de3c7ead38ef840085c6c193608f304f987d2c111609a90b68824847895336f85a285d142d82091896b7c31c414262b0e92b7c75543b960bcb057987bcc2f56096b10274d9be10020b390460854e254df2d4f0f404c9be3ffe1e6b0ab58b1be15e609f3042d82d6c3f861e629837c55142a29206f8f9087a027f5f2ecd04004bebe10ea1e809bd7c5cf43c06090305764aebe3b120b4905258792c2a9634f7047987bcc3be6095b061d8266c107620869b57c5f7475ae1ffe9d57c5c2417ba32af90e687e2a455f1f710b844f2be15621d449657c2ab46a2d34af8eaa82e944e5d38af846987ffc17d61ddb041982c8c2cba09cc9397c20043b121d550bee82ba43dd2084f05a782d24132a1d7105124c4be3ffe220f16168f8a25c5f0cb10f404d8be16aa1693062a85fc43d49322f860082d543fba1d850f5c85ae416b21d59183d4c0be2e363d4f0fb64ff3e2df617c897e7c76243aaa1fed06328764c2db61edb047987bcc1496089b0eee82f743cba099d05a44fb3e17122e0b05aa4db3e19a617e7050b8df5a559f0b551e6787f72459f0a1104e84f33e2a7616bb1efb8ea243a761ebb05b985c4c13ce156713cb4dd3e10ba15ed057a8a53c16da171b1ea7c23cc2c352d4f840c828642a29254f8ad28205417a9294f8af68ad2a629f1fdd0a9d87cec2d761d3b045d87aec13ce0c170ab38f7446f1e17531efb87d4c2e263b969827cf45c13cd204f8a8a82f527f1f08bb04fd85f226f1f2c410fee49e3e19a60a670f33874ec117609e7060b8f744431e1f329cc7c54ec3a81298f862c87e643f29218f8f898754a7d1f3a0f05264ba3e794231fa9b47cc2ec3aa9268f85aa8239416aa1f650efb48a3e16aa08e50f874b23e14260c710ac48e23e2ef60afb0e9d87aec3fce17e716984dc3e3aaa1fe917db4ec3e4f161ed09587c5f14661f158912f98751a7a1f08bb063d4b43e18021fdd0eda82ed42c5e096f0b0f832345dee360f8f1387aec3d0d3a0f9fe68556a541f1f1b195d4c83e3a4a0a649107c76243aaa08d3057285b9417a9380f8ff387cca501f0a59042c87e52401f1f61049c4ffde3a760ca70ff385ab47ba22bf785d687d4c4f7615a69efbc334c2a761f3b0e9d822ec13ce0c170f998f7445b6d2ef785aa876147f6d26f78bbd82bec3a761ebb0ff385f9c59ef3dd10ea94d3de3ffe0a4b15bb8234c3ffe0a4b0aa5823cc3be6095b041d8d9da56ef08f30ee18bb4246ef1ddd0b2e8fc9a5aef08f30f1d4d5de11a61fff0b4d8266c11e61ef304ad85f6c6cef16630591820ca74ef0b610f404a9de4c9617391655858642a292c77932585ce268ef17b10ac4491de18020b890e9882cc43d121e369fdbc55642d712fb7840a855e26f6f0c83063e49ede141209889ddbc2fb43bb92bb78409856b2676f16551e5b48ede3d7239f3047c4b6de2fc61f529adbc31ec572e08bb05ac8ebca636f15f104c4486de3fba0cd30fb18f9ec3ede0b530eac82f9c5b0216b89e5bc5f24596f3bdd054887742496f0cad15794e2de49ae23d8945bc30043fba22410b4682a3418fa1d750bfa87502566f17dd046987ffc3f36095b0531859f445ad39379cbd8589a526f2c2d1e6b85a6c13361d9b047987bcc3be6170b0f25857cc69ad3c378fee8334c104e16270e9d82aec14ce1fe705f3831f46faf1f331ee885c4c2ea52bd78e9d87f9a67af0c230b9d823d4102630489aebc2e2419a61de50bf2830bc49ae21a70eac85ae442760d049d6bc5e0c2b06173c996bc5cec164d22d78b5987f0a79af2c2d1b0a89e2a69af3a570f684935e18f62b9719c3822ec11b23af29fabc7f742df609fb1a73874ec117608870f3387ae42d72171911b04955e3aaa09690fc88a95c12b608f30fb98292c4f163a579a9d8274254af363b0eed85f6c11e61ef30b8d85bcc4176278b04e84c15e3d223bba902bc5bec69ce1d3b0eac8c0424f2f1f531dcbc204c18f92b978fee87eec18f61d3b045d8299c150e2a97063e4a65e173a0bb298cbc7e742bb921978eee859743cba2b169b4bc27f42e760b669d4bcf45c2ef52a978b8c87ae2652f151b0b8d8c25a792f155b05ad82bcc13e61d1b064d8c25e3b3a15dc904bc7d1c118e1d3b0b9d8271c102e3230958bc256c7cce08f3141d4f45e3a761f46968bc29c4165135179b0b875524a2f0b55047285ec42b120b290fbd85cec2ff5361785b8826a43eda099505894c85e3aaa24a10bc9827546c7534179373822b43d2227e70b0e8f9ec151a22410afa8a61a4fcf0c0104138309c3a76173b0a9d8261c2f0e1d41058c8e19a53cf0bb70ebb8ef7243cf1d550fff85c8c172a16049373c7b7c3d3e2ae79dee88f6265cf0cad061848b9e3b123c6b04694b39e77ba3a609a73c30042df609fb0e9d822ec110e1f3b143d4bd9e2fba1fff0f618f41c3cc52b67864f8257c74c20a5e9eb3c234c12b63e67047987a743bb6083298b3cb6b43bb921678522875127ccf095b05ad823cc13e60a4b064d8b6b417b922678fff87a743b860bdd14e68218a70cf0b8905aa8334c11a208ad0618824d411f217e505dc4ae9e11e209a899d3c2d54196a3bdd0aa98d69e6f7616fa92d3c5f742cba1e730b0185732434f22a70b0e8f9ea5d4f1d550fff877545b5a28a70b314ca9e18ba29ba9153cf89c2c3a2d069653c23cc171534a78fb8823cc171617089453c9f64149530a7970c87772414f2bbb1f93c777417ba1e5d14dd49c9e3aaa17dd0fff877545b5a0a630b318792c2cfa1ef304cd85cf2624f0a910be44849e2d5208049f13c300417120b55066982274153a173316638221c190e16871b43874ec2e760abb0a9d8261c188e09bb0bc382f9c3a820891058c85f443ba20cb5061a824d411f20bb90fee8308c129a2987051082d64110a) (ReplayFast.packedGroup 6 0x8d30fff820cc60960c730b39878a44fa21662bb08c79d414195611846987ffc18ba0a5d141d8ac5c11e61e630fcd88b5ac4231fdd066987d8c19c617acb608c5c6cf7c231f2ba08cc304151954118bd794582c8230c730451510463b3a08f30a8d560462e162c511499520463f361fc2b808cbd44618150118f9687a443fa14011867582bacbfc308f30f798a0ec11360bdcabf0c75542f4a1da504775ef8611e61f7313c55af862e5a168ca5f0c2e2416aa0cd30bf2859bc2d5e5de19d9985614cbc14de185aa9138411ca79e0b2f0da5843a760b86bcf0c7f7419a67ee12cb08330c146609df0b968df6afdc30b550eef87dbc10de15850b96825d4d2c242e10e9d85cec2ef60827059d87bec721542e185838291ce2c15ce18fee82a9c2cce16ad063e8204c2f5944e185c482d542fee0bf70ac29a5843a760b870f7c824d4a6c208850eec82c1c2e0e1f070b9d822ec15761efb050382dec8ac1536185c48291c2c8e1e470b9d822ec15761efb0ebd8581c8ac317c90604821a2b2c3666128b05a5861a0e0c4738b0c77641109516186008fe7c61820a670ab3874ec3d76177b0b5d8a212ccc30b55049a87cd47d9e16fb0f7d857ec3a76173b055d82e1c160e0a470ec387be43bb21db9068287cbaf0c317dd0fff82df43d86173913ef823cc2b954061840082d542fba08d30fff823a419d21ee90f4b874dc189e1e4f0ba78333c2d9e1ecf049e85ce42b961dcb05e5823cc15e61ef3062d8776c2d56089b041982f742bba0cb305e1827b4168a168f0ec782fb413ee1d65255087c8c2a9e1f6910f752a8610ba08a2b950c20042fba08d30b599928419d216cf0b9c820cc7dbe15cab250c5f7411a66e21059c8572c3b960bcb0be5823cc15e61ef304f987dcc14961fcb062d8776c3c56085b044d8212c10660963061b85bdc139e085f066f830fc2c7e0c3d0b1e9b704587a08010eaa87a0482422e210eca8996c1145412184ce9bf0410321fc2b710c20043b121d550bee8234c14061ff933e085ce42b961dcb047982bcc14961ecb0fe587bac17d60c5b0eed878ac10b608a30419830f4df822e2104ca87aa41552095906509d702df831d8904ce858a45dbe1fc2b3e0c5f7416fa48c104b1830dc2dee09cf042f8337c187e163f22e09b7063e1e228f32e05d7062d9a178d0f46597062a3a6f00a2e0c20043b1260c1316082d24133a0c29256087f0c103266c10f908a63c1a122ca7043559b0610021e810fb9823cc171622a2a560c216c15e6178b362058b0610020a4b0b258792c11e60af30f7982e2c18d616f314c787a042d8222a2a460c5f74575a08d2a860c7bcc133560c18ec487aa411520bed37a0c7c24655e1ddcbba0c5b043d0157418400875542fba095b0aad8756c16b608f3057987bcc13e61f7304c58292c3d96086b0f7582fac3fd6161b0b4d8336c3bb6168b05a587e2c17960c9b0b9c82ce456420ce90bf48fffccc024841177f9f204a882163d0f879b1043b2a0995161e82562d8831d8905a4830a4454554418ec48a0ec3d527180bc20c56c43d0216191469521063b120b550b0493c0413da588134c082edc3aee1f77057b82924501e38bf060c85864116e16b70eb28745418e21f690fc28284c2f8a15470ea3874ec2e761fe70ae38c8c2d3037c81046e9c60610021d890eaa85f7411a60833141d87a743b2a09950554822a43d1a0aad2140820f412b20ca10b66889fa850337af0bee5f20610021d890aee87aa41692298f0f4085b0415820928ac40c258c186e16f704e78217c19be0c3f0b1f88a3cde03750105aa53c063b120b550eee82f743d52280f2a808258c186e16f704e78217c19be0c3f0b1f88a3c123a75018fb48ed7aaa030b55141d8e2fc18321619045b85adc3a2a5800a880c7eec18f61d3b045d854ec2df608fb0513823947215660184008762416aa17dd0f8087f5c2c021f890b248a03c2e7a0c190b0c82e5c18ae1d150ad888a8c112e58018fb4875942a3a2d6eb800c32b42b120c312000cf43c11f53fff8eaa8234c2ba608730b3985e54172a15950eee8d3fc5dfe39fe92ffcdc3477b939ff8bee88bfc2e7a09030b2c8cbfa5dff08010ec4858c43c620d090b1b4cbfe17da2a7e917fc20042fba083d147f4d3fe1002160917bf8a3fe12b20d01065087c8464fd2f7f8bee8240c2cb23e7e9dbfc3004668208310fdd831ec3a7608bb0b7d823ec52ff0989183c885fe2be21d409f3fc20043b122a7f0f18854c415d92a7f85788c9fe155a0aec913fc76243f2a1ea9106f82ab43bda0b1305764c1fe10021d890eaa85f7419d231f30b9e857742d361e9b04cd8766c133a08f3057987bcc3be615cb05d5859ac11961e4b0af982ce417aa0b4916a787a0416421f2104d44e2fe100217dd04ad8756c11e61ef30b4d82f2c2e7a0ce90b9c4ccfe12d60bd51e9fc78a43b392d3f8ec4875542fba08d30fff85cf463e61ec30f318256c16b608f304f98292c2ad60bd504d9824547d9a15dc9c1fc755411a61fff04b58756c17aa1eb30f3149f7e2fba08d30b4d8776c1066220f1897825ac16fa1ef305e585ce263bf17dd1e288dd7a7dbf08f30eed4bb7e3ffe173904bc82f2c2b721ef30bfc8756c2cc52cdf840085a2c2d5635ee9c6fc75543fd2081505a24837e3b12381f17afc7aa43bb9375f8eaa8ad7c3ffd3b5f94af8fe7a56bf15cb0b3587e6c12b6173905ea8798c3cf21fc294afc3004171230c105338799c2ace1d3b045d87aec2ef609fb0b5d856241312245f843885ec46b15285f84ba8e42a60bf302f0eee4817e2f3216249fcfc300417121fdd15678b87c2b120989043885ec43a8216f1138f4967e3fba177b057d874ec3d760a670ff385f9c7ba217531f2a82a4c18f9229f85c487eec18f61d3b045d85bec11f6309f93d985f22413f0ab5044a87cca5e3f177b16468b87a4e3f17c90b7d827ec3bf61d3b045d87aec13ce1e67050b8a47e7ba21f53040985f8c683d2e1f8fee85dec15f6388f0e9d87aec102617e305338d07e6d9e0c7c920fc7e6454dd)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d3b04d38284c17597b29b1948284cfa521dc51ee88af5c2a8d632985aa854d4fa530a1315fb574a616aa1e37291487da42d12177b0fbd82bec3a76173b0f5d8299c120e1d4733149af243d6e6e298fee8e23cec531fe306098d07acc531d551bc787cdc544217a50f5b9c8a614260bc4a914c2d543ed216890bbd87dec15f61d3b0b9d87aec14ce1d473fe48755416aa378f0f9b85e943d6e1d1520245ff2616aa1fdd35e487adc3a2a1dc504e285a6418fa1fe31b675af263aaa15a529a45cf2616aa17dd0fff85c6c19362cf30479827cc196e169b0eed82d6c3cc6166330e487b0c2e7a1d2327645872616aa08d30fff820cc2e464ec9855b856142c3a62c92564878daf5931d390ed282c8412b14ac985aa87a443ed27000b164c755416aa1fa5043287adc3e6e1d150ba193d22c9931ddb3488513263aaa08d30eed8d01c172a0832b864c825c16a950c98f849bd0417161f8b052e83174bfc14f498eaa87e9410ca1eb70f9b87464138a1d470b9d8321c7599534992cf856dac69309750ed650d263b1208d30b1482134f8914d49846982b4cf12155498b7e8dedaca931d3b0aa35152611321f59063e5652612ea6be0b4a4c20043b123fd33d24892b43bb617db041d823cc3de61df30b8585bcc2a9625d2bd24c20043b12095b0bad823cc3be61f730525880caf89316b30ece571262fba08d30b9e923042d360c73185351126177208f8bc24c308c11ea081304fe52126182e1f32b824c2a0c18f950498f5b8284c2f594049850987712ff131df505a88d302df1309c30ee18dcb2ef13099d117355e2617120b870bc3874ec2e7616fb043d98e22e7131fff1f478798ac71317c921c4c7d4410617d8984008762479ae3b0f04e888b3c3c223dcca2c4c2d543ffe1d8d048e9a3c43d061f830ec192a2412ea1f6926445ba262df609fb0efd874ec11761ebb04f38799c142e6908a544c7f7419a617bd047b8767c16be0bdf05199acc2991354890f4894222a9130c0105c482d543c821d310598823945c3e1688a844d022410da6708a044c5f74f1e20a4f04a787d3c2e7a224b16d659c26171264092504874ec2ef60bfb05c38279cfee217c90f7d827ec3bf6173b045d87aec2af61e67050b94424d2130b550fee82394523d5109860082d543fba0cd304f4877a410823b3304728f744144617530f998224c4f6d4a0985c485bec194e17c90b5685ec42f3a7f710ed687fec11761da6b204c30043b121d5505aa85f743fba08d30b949e3c413d21de905278253c3e9e15bd0b9e823942d361e9b04cd823cc15e61ef30b3585c6c12b60a5b0f2585f6c169249f10aee8a83c18ba0833048a947c417a949f1959b85674dfa151f18eaa87ffc3a9e172d0b468209c184e16270e9d85cec15761ee70ff385e1c19f60be71ee88eccc131217530b6187bc43d260a630fc785ecc3d2a08a2bc78c2d5411ca3f9eb478d314412ea66312db8543c611060c7cb078c5ec441c140f184aa87ccafee30b550f8a85ec4f6e14f718469820cc3f861ddb047987e6af6e3179d059456dc618020b550fee87ffccce20c6916d68292c11e6095b0f3185b0c82e260b104f4877a43f0a67b0b4b8d45847f3e1df5186095c443e194171860082e2416aa1d311d2d87e143d227000b338c3004171278710f20874c4166208f73138549c618460c7cb138ce96c3d12177b067d874ec15760a670b13832b488e330c10b465e1c63ffe6bb104798256c3cc616c330588300416aa1fdd04f4877a43f0a1f6933d8c7a4447b20cf9175d821ead7630c010fee8292c3bb660b104f4857a43bd20acf0ec482e243aaa0b55046987ffc3f0a1f690f4888f649e621fbb043d831ec4ea217b30e9d85cec1176172904aa820cc188e1787047d82d24122a0cf9047c85b0c2c6a1e6304c482d6c3de215a904f987e3c1a0a156b0ac79c2c63d2a0bd4a858ce0fc8a6160b185aa87e143ed27510af98c27d4de63172d0f8653cc616aa0cd30fc288f64c2621fbb0511958c2d6631fdd066987d0c11860cc31d5d50cc63b121d5505ad8f25c13e6156b064d9d74417a945318ec48755412d60b1b044d82f547a7e15dcb098c2d5419a61f8511ec99c443f760b9d2b18c74ec701d66318ec482d542fba08d3057287b942f6e0a4f0f8f8212413a65d111107859ac3cd6326f047982bcc2d36312f0abe87e143ed21e91166f833bc18e21d6538005bf4611a653d104195df462fba1f730af9823cc3be615cb0ecd854e41406173ca9e8c76243aaa08d30539831cc17aa32973ae8c78a42bb955d184008762410521eb104e887a043ca20aa0b8e8c76243aaa17dd046987ffc3cc6166305be9e1842e720c73053982f2c2bba1ef3199f52b462fba1fff0ae58256c85a30b3905018598ab9a31d55046987ffc15a609d33ea88798c12b6155b0ead823cc15e61ef30fb98292c3d96086b0f7582fac3fd6161b0b4d8336c3bb60b4b05e58b6b42e720b39169f85d54d3017d518eaa85f7411a61fff0f6187acc2d66173d0b4d87a6c13361d9b047982bcc3de61df30ea58572c2cd60c6b0f25857cc2e720b3916d696946f9020bd4b528c234c3ffe326f2c2887f0c441e09230fcd9b1467dbe0832a628c234c16ee1f4f05ef87b4cff2178518f8a85f22b0a317dd0fff85cf4717e169b0f31823cc90217f9185aa87f7412ea4b91159098a4414fa1f850fb4832b4ed2223d8a5c8c2d543fba0c690fc287a44195a23d90fdd821ec18f61d3b0b9d822ec2a7616fb053385e1c11f60a270b4687c3450be0d030b1a9944418f976918fdd831ec3a7608bb05338289c18fa168d068187c32a52356110eee58a463ffe1f1b16378326ab9231fff05ee8f99c3e361e633248c2bcc10b61fc2bc48c76243aaa08d30fff85acc13661e6305ad8ac5c13e6156b064d8bd7c17a9571195288209ace230b550fc287da43d220cad11ec87d34a62332d7043d58c463f5a0a670e9d8269aba230b55063487e14ea230cad288088f62ca230c23047e87be2f22331ef04005644615e61d1ab488c76243aaa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe70f438ef74645e3dd1041885ae42ea61ea1064182f62ac0b0b550fb28323a8c0b0b550fb2854bab40b0b5504b28547a940b0b5504b28307aa40b0c370b7b8273c10be0cdf061f93de412ea0cad19a58324457817805860087f74759a16b93802c5c6416323128b002c31741065400584138289c3a7608bb0b7d831ec2f923bdd21c451fe69ef20cad04138289c3a7608bb0b7d831ec77ba0c3106488cd2adbf33bdd2808537e6171216fb0f9385f243aba1f510516567e62e5a4238b4fcc7f7419a61f63047182d4ac3f30c0105c4874c43e625048b77cc28cc99f14ef9850985712edf31fff0ad1832b49ef20975061385cec164e15a70673875342a9a2bb70f488588ad9f31e3b2b0c533e63fba0bbd0bde85f5c11ee6b30bc7cddde49ef158f9860082e243a621f3131a4543e6866216952ba090cc2fef3098d062657de63f661662b7bcc22b4d5b14f7986568f46aeef308270f13874ec3d76153b053387a1cbaf14b798656825d43d22168d15e09f5e673160826aebcc300416aa1fdd04228eb34caf316b90fac85d6460f5597984f39bfa417cd4979840982dd42f5951799a2887c6ac2f30b5505c283412fcf308d30fff820cc3bb617db047987bcc12b6099b161692b443cc678612460549e63aaa08d304198776c2fb608f30f798572c1556166b0fad85bcc11560bd5132582914c87217450b0c8278aff730d09061282f52df7317e9066253ee6182a1744bbdcc5d0c2a5d57b984d1828b2cf731fdd05de85ef42fae49b8b5dcc2e242df60807043485f22c7730b8905aa85bec3e8e17c9062a87a92eb7308870b43874ec15761fe705f38f7442aa549b9847b96362e3730b550fee8334c3f7a1f630471878cc146e1ef70b97821bc3fde0b530bc2874543a3221b704fc960e2c5730b890fee8334c18fa3a4d0f8e832742aea2bb6b25cc26742bb944b9846982f743bba159d1805522e618021fdd0eda82ed4153e1d5f0baf82b7c188209bd0b1785d0c3aaa0b550669858743eca0c8d04138589c3c4e1d3b055d87aec1a0e1fe705f387a1c7ba21f530ba985b8c142617e30f7787ccc15620c1506628224c2fd2382cbb1cc78a44416283ab31cc200413a274390408874843d014a39be1c87552e4730c2719eb8f0dac4732e2f0444508e612ea170cbe1cc2e943f4a08eeb61cc58843a814c39852e8eedae8731fff059687b42c8730939142587512f07316b31825560e613ce15e70e9d85cec130e17872224500e613ce15e70e9d85cec194e15a72becc5ab42b5967d984ee82f5413661d9cadecc762411a636af0b4d8266cd23208f30f7985c6c3c9617db3aecc2f7414ba0c5d17ed517663b120829051482312d3b308d12808527663e122c3b065482d22c3b31e910f7c5076617da1f71286457b66105a1fcd0f1187e74566e15dcb36cc304c2d320c2304fe56b667d9e5e98b56cc27d415194ad985aa90d643fb952d9846885f42c5b30c0105c482d542bc20be10ecb8295c2f2e17850e8c87454476d58d98fee8334c3e8608c30661828cc757540d985aa87f74196a1f351f6785bec13f61d3b045d8221c13ce1e670f5c85ae42ea655490fa950d66d2b20cb51f6785bec13f61dfb0e9d822ec3d7609e70f3398a62d2b375991ee891a64a3321fdd0bbd8279cbd321f5304fd877ec18261fe3045d87aec3cce341eb52cc7cec6bca4698b92cc2b7ca4b30c0105c487f743b6a0bb5066b859dc153e1d5f0baf83104137a162f0f779a7a4191a08270b138789c3a760abb0f5d85bec1a0e1fe7067d82f9c3d0e3ecf1ee8826242b121f5305d887b142f921ef11c165b6663ea635a71f675d6663fce0c17050b874ec11761ebb0bbd87cec3bf65e98a8ccc74ec2df60a672d8c97a6618020b8904c4856243f620bb11ac551a663fba153b0b5d874ec3d7609e70ab398a66ec521f52a14cc300416aa1fdd05ab87edc153e0b9f062f830bc2a3a08450fb4832b4738222210ea0854ec2d761d3b0f5d8221c104e15670b5c88904e0920a8cad8cc2bec3d766e28a58cc300417120b550fee876d4176a0cd70b3b858bc191a084506568af04104e169117625a4662d36099b047987bcc2e361e4b18b35f86616aa0a370f7b85cbc108a24b6ab0cc5f743bfa2abaa30cc3004171209410ee4823dc3dee5488a90cd65243d3d6219840085f743ffe0ce90b74878047b217419843885ec465d564198b15878ac11e60af30f8d9406290330bc30ad95c0663d4e16aca80cc777414ba1ddd05ee8317450756fe98e9d82aec2a761687145959fa62fba1fff0eed82f6c2fb608f3057987bcc12b61e1b04cd8798c2cc615c30b9e957a610060c030476517a6172a1e72bcf4c7ffc1786368eb4f4c54743c1d49e98a8e8225ae3d3151d0b1b547a610620c310ba88754474e95ee98fdd831ec3a7608bb0a9d8299c150e322ebd74cfd5c49ae6ae99dee89a0295d3151d0afb5cba63b121f2904548e3bc3da17ce9840089e2c6a421d393a74c2b0413a154e9840087554761e278b3d649b042d1d30b5506698221c150e1d3b045d87f9c3b8e3dd1104f53da611a61f6b0ff58586c2d361ddb05568d8ec10660c5d2ed454da6dcd23e66b1b4c5f7411a61fff0f318598c2d661ec3065982f742e7a089b040187bccfcd14969846987ffc15a61dc31eb38798afcd31edb0ac9579a688d21ffeb734c256c16b608f304f98326c3bba0c5d052e8a0ead4d308010ec48234c18ba22e704198a0ec2c5217db047987bcc17e616f312cd511a6bf520bdd1f3385c6c11361663047987bcc2d360aeb31d457ea63ffe79a90eee85c6c11360c9b047987bcc13e6169b057582d6c2cc663a999368958287530c03040182db2bb5308d30fff87ecc12460b6d0fb685dc43de979a98bee8234c3ffe0c5d052e90044562e1e0d04868798c2cc60c030ebe85accb89166a9866987d1c3fce2a5505525aaa65ea20c16a554c300417121e4104a0874c4166217310f98857243b9208f70f7b85604e7920bdd0b4e858743aaa5d290fd2821943d6e1f373d948de3c14ce) (ReplayFast.packedGroup 6 0xc490fe497c54134a08650bd2876949552161d222a950d43fee15f70b878283c111e1e0f05878325c10da53690b318798cc6aa16c3050982f748972169d05ed85f6c15e61ef30656825d42b160c1b201c82ab4d86a1e71211a874ec3a4e09a70fa6856b43d2216ad05fb87a9ccfd20abb0578832ecd8714235853387f9c61822d30b61ac7eb4854a3ff704d3550d617120cd33bea87c74193a0a9d04678757c2fbe0a3f0619877bc14260c7121529dbe2efab1fdd0669917543ec608e30a99828dc3fde4dd50638825d42b1262112eeac7decdbab173b0ad35375616aa0cb51f678d69c3aa545d585c48334cfb2a7cd50af28779417ca0a9f060f9fb5615de0a130638877142a8e17470e9d87aec3e8e0ca70bd398b54e5ab16ad04ba85eb2c5ab16930ef882a92f9ab5a55060082d543fba50d50eda87ed43dde0a13063885eb491ab1f69386acd7cc2b4d50d585aa97d5481ab0a5706389ae52beab0b550fff9fe54a6d216630f3198d543ed21ddd042e827bc195a535584ba9a5c2c6ab08010bee85c6c3e3630d3047982bcc13161feb0b0d85a6c3bb616cb0556939542e7a352104018300c14020af10476539562fba08d30fff820f43d86739504195695619a61fff051994da43cc64cf9046987ffc133a496904e182f74dd2a6455b62885c6a88ab1fff0ae582f2c11e61ef30eed8226c3ab64055a25c8598aff2b0c71256c8c30414ce1e670e9d822ec2ef609fb1f6785622d72b1f692ff28b23ae72b08d30fff94da4bef26694becac300417121fdd04f482fa4132e164f0fc782e3c14260c7105e28551c3a8e61958e9d85cec2df61f7b33925ba563ffe4895049195a56a6d21662b34ac20042fba1fff29b4831742cc61e630eee85c8c16fa171b044d823cc3de61ecb0ff582f2c155a1d39182f87c8412b148958bee87ffcb892173d0b3189f642d355f15846987ffc63e60bdd0eee856748e2b64c93f3c96c5611e60c731cd052c562fba08d30a9e874f412c615630eb182d8c2ec60bd30be9830dc19ee16f704e78217c19be0c3f0b1f830f42c7a16d30ae994d14fe4a5ce53a0a827b4e42a4a15048e91f143e1d4a15b10a87552e42b1d55210a9885610ca4c14a10adb054123a57e50f875b056864a4c15848e87c3ae82b61e53c0a826949fca228ebc0ac7554dfca08650bd287c3c2fde0b550fb4831c4bfcb31e118605bf96de8a4fe585f691f14afcb08010ec48755416920a4b0f259431411e61ef31baf82e2c2b960bab0b358256c2de63a410b9c82ce417aa2d4f0a8a87a042a8a1f210684587963b12178926728755416aa7ae5237282194d6ca1f0ea372d0c94de897ae584d290c94451d6ae58eaa87ffc2d2a17552ba08598ce5421e62ae72dbd9413da4ce5b9a282d5411ca0b892272cc30414ce1e670e9d822ec2ef609fb1f67826242b1260f128b05bd96daca6765048e981143e1d6765b02287c3c451e0b5535b2c7da461820a670e9d85dec14ba09890ab88c17adacb1d892e529f1943e1e264b0fb985bcc11e61ef3055585c6c3c960bdd05a485a743c520c290ba28c3042c3a17ef04ba8299c12ce086d0509874ec157609a70f5395f62f8cb16091147824743b121d5505aa94e942e361f1b047982bcc149616ab05a487da461820a670f338559c3a7608bb0f5d85dec13f616bb0ac497a6411624fb90bf754e963aaa0b550eee87da461820a670f338559c3a7608bb0f5d87eec2ef609fb0b5d8217413121589332297a642bbe0b1f0bf7887bc115a1faf10a08e37c170a0aab0bb7823cc3d2a1eab102f50a96618209753188572963aaa09a5043285e943b4a1f0f058f8247416aa1f6918608299c451a1d3b0af88f6e2fe4b1d553c629ac94134a08652d9287c3ace4b3ecf0be487bc42d115b25848e9dd12d64b63250f8788a3c123a5b44b192d8114a84943258400876243aaa1fff3fc29b09411e61f73062d9a8943de61fab04b58226c3ab60bd50eee8598c3cba0ca9045187c24109609f30be585ce4483e0b38b512c20043f160bcb044487c242e720b390b60881bad84b1d8905c585c6c796554258eaa9d314e38a47c517108292ca18a08f305c58572c1756166b04ad8dd7c1112173905ea8e90460dd47c58400977143de616f30fc582f2c11121f09059c832c440dd5dc58ec4875543ffe096b044d8756c17ba16630f31878a4e5420bd4b8e2c762416aa264b0fb985bcc11e61ef3055585c6c3c960bdd05a485a743c520c290ba28587410da09750bf791fe4142608b5201c87d4ae98b0b550e9a82cd42c3a5204bc62c27b4918a0bed114752316e68a70c5a5a28fe7aa18b0a4b04798572c2e7262c1059c5bd1616aa75010f875dd163aaa08650bd287c3c95b217eeada2c7c3c76be4b45b7448fb3ae68b0bed0f8754d16ef0a0b2eb1a2dd9149c8943458bbd8a9443fba177b067d82bec711e1d3b055d87aec3fce16870bf38f7443d7216b92aa485d4afc8b0c011c9487f72dc8b08ad1e7953916123a78f0bb22c247481b156458b5487772cc8b297f06005191614aa1f32bd22c7f74e70a52451d66915242d715245844382a1c3a7608bb0b7d831ec59cd4c45855a8224c2e2a1f32b222c3074115a09f5167d9bde4eef24b04b822c5874629e5884b022c297416e2305ebfc2c76243d5208a937a053e1674620800bbc2c2d54108a67858ba191e162c3a47f8bdc2c20043e12090d04508bebae70b0a670f3398e163a7608bb0fdd827ec59cd6d858656996129b0b0b9d0fd65d6163aaa08650a9c5961618020b5504228f58414ce1e670ab3874ec11761ebb0fdd827ec2d763bdd3b42c30c447822228b342c5d0c3e6d46858ba18765af50b0c0105aa87e14186208310448855443a814285865687c34b90b08270513874ec117616fb063d8ab9a890b222906185e216800a0b88ac42c22b4a10a4b053bbc82a32a10b0c010afa877d43a8217750b468209c184e1d3b0b9d85bec2b4e3bdd1be097382960b0c010fee82a34104e0a270b138789c3a7608bb055d87aec2df60d07053387f9c18f6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb0b7d87f9c3b8e485d8be48f74418aa1f85055a5017616aa1fdd06699b6743ec608e30571828dc3fde086f26ea8745418e21dc53ff68751c3a76173b0fbd97fb2db3b659d2ace9d6761426731caacec284c14ad659d85aa992742fae0a570bcb831c43a2a7e9d137b8f66c2b117e9d844982a4cd53a1d3b0bbd8551c3b8a17250f445ea76157670190bd65aa763fba0cd3053387f9c846a0c7d186087ccc2bce1699041182dd46d2d649da98e82d542d26731d06389e5d42f5e1d152b8e8fb3c2df65ff50e9d85c942a8e1dc4ab8ec562496da1f7b0e9d85cec194e15a7396a5cc7617de436ca98edb47417de4dd526b65f47613ce5d1d845a8754ada3b0c0105c482d543fba0cd33cba8230c158617af26ea831c43a2a7fed0e9d854ec2df65fed0be487dec15f60c550f7885cec3d7663b90ea385f9c173217c50ea985fa4153208b50e9c87504ceda15cb05e587a8416de08f30f799aee4680e089b0fce8c4eaffdb177b0ac457fb6171216fb115985f22efdb0c0105c482d543fba0cd30f8e832743bae177704678757c2fbe0a3f0587877bc2a3e0baf05098745418e20bad04d38569c2f4e1d3b0b9d87aec2a761f4705338579c2e8e17c50b4c82a6418fa1d410549857c43db26f74b976c300417120b550e9885cc411ee1ef70f5b856dc196e0a130e8a877142a8e1d4705a3874ec2e7608bb0ff38579c3c2e3dd128b68224c3aa5576dbeca857dacedb0c010a9d8311c3a820cd9058252db62ef615470b4485c943b89436da6b68fb3c13f670113744535b6f1e23c8d22b6555b62c3e656dbfca823ba8adb31b728b05e5b618021fdd0fda87bbc18e217aca8b6c334c7ba229970f995f9b63aa60b531ee89aaa46181766d85c385e1c3a76173b0b7d821ecdbf16a6d8588824a294db086f3936c25d4c161526d997087eeac4db1d890eaa8234c3ffe31f32c0899f342c1277ad0aee878a42b3a099d23669f9e42cc60a73049182f5463be1e6b2c889c742ef5b08dd062e94eb2cf5b0c0105c482d543a620cb7047287e14959153ad84008300417121d550bee8234c3ffe7e79048a973442bfa4ad1047987dcc2fe6090b052585cac3d56086b0eed8874c18da085d0536859b4f05a16630f318788c14061d230b618770c19660b390ee582f2c15e61ef305a585aac12d6383f0b4a87e543f8a0925062295744198a09290bf4828643fc21e810b1082a843b22432d3296825042b921dc90f7b91624196d432d860082e2416aa0a4105f08215cbbc21796b296c3004a25a15410b278233c2b9e68f10f47544b618020b550fee92f84e45a5c4d0eda85ed42cbe096f04d785cb42b0a696112c582d32e45b0b8905aa8334c3e3a1edf0eb782ebc12ea172d0ac29a5844b161f4cbc16c556c3ab60b5b057987bcc13e60b4b05e5855ac2e720b390eaa8234cad9a0832b3e6c755411a61fff21a687bcc2de61d8b04e582f2c1836091b04cd85ce4167272cd0f318256c2ab60b5b047982bcc13e60a4b04358776c1696156b236685774cd9a0ad32b66c2454b4a166cdb0028234a8d9b1d89046e878a42b3a099d287c5cb36100217dd0fff82df42e7a1e0325688280c10b21659052c823cc2cc61e810f758776c43a6155b0560827042d820af305a5877ac10b6474d046e8e7fa8e9b1d5504698577412520915041987f0c2cba7f78a1a6c7ffc1616174b0535825ac3ab617db0b318798c3c465c0d0b619d93411e60bed0f1b8783c2bee0a0f05878325cb899764d8bee8234c2b964ad10b9c82df4849a0ad30539831cc60fe6a50a126c234cfaa20832ae26c20042fba08d30fff87dcc2fe6172b0f5585a6c6c767e8d0aee87e7418e608333ea8821b417da0c6d0536859b43d661dc306598e0fc2bfa0a030e9185a543f2a0b390fe2824943b960c450579957442d560929066287f84158217e90f408588415421d9126f05fa363b121d553b1c8234a9d1b08010bee87ffc11d20ce9057487ba43d2e1d3706278793c169e174f066787b3c3c020a3d0e9c8572c3b960bcb047982bcc3de60a4b0eed85a2c2d561d1b042d8236c12d6089b0ead8598c3cc61ded358696c3617da09f6b586c76243aaa0b550b0482394fc1a0b4904d89b83411a6510d0aee85acc3b3a083304f18e90414e61f4512b7544363b12304b0f548e0fafc1b1d5533069b8362f4a1da50ec79e5d42f1d660d846997034e41a08330fe183174c971720d8eaa8234c15a6159d048a90182b81b1d55046987ffc178616151105820ca881b08010bee9dfd419d20ae9042782d3c3a72400da22a9ddd2ffeb15913fb857fd62df61d3b0bbd87a22efeb0b55365a92fd4134a08e535da90fd4df694bf58eaa90bd4abea091d3c3a50fd63aaa08d304e98774c181e08653d3a557d68bea1d5f20fa517d6180269f50aa0907d2d3eb51f5367a82a7c83e951f58fee87ef483eb1d55277a87474133e43b4a77ac75548dea1f9f041f90ed28deb1d55257a8293c3e9e43b4a57ac7554a9ea0ce50acf90ed285eb17b705bb92aa4df696cf5aa7a8227c2abe63b4aa7ac755488ea7f750aeb82f7c564231f30bd2876942bde7975048f5fdd63aaa437521da5bdd63aa60a350f525ddd611a61fff0ae582f2c11e61ef3044d8756c17ba1ddd3c1c8798a86eb1d5504698755c3b3e09d30ee99e9d4caeb17a53fca833baf2eb6e75256c8c30414ce1e670e9d822ec2ef609fb1f6799912dceb16bb1d869a962eceb0b550fb48cc342c864ad8bd3ac5f743ffe220f0b35825ac2ad608f30f79827cc2d3627df05e582d6c85a2173cb23ac548c2cc544758eaa9e1d6d76a63b5060782194441e166b04b5823cc3de61f7335125bed663e60bdd0eee8234c3ffe4d493f3c96c5460956bb58eaa8343c5642086518f958ed63aaa43b5846987ffc8b6a086518f982f743bba4d49238a516d63aaa17dd0fff94da42cc61e63315a85c6c113631f3047987bcc3b4a1feb0b0d85a6c3bb60bcb272a98d54155a173d052e90ea2c56b08d305ee877742d6622e6b65ac30043b121d550fff85e241092) (ReplayFast.packedGroup 6 0x44fd18f99a3f416921d8d0400876248e8615dd0f54825749a067e790b9c82ce4b9a2383f050c859643de616f30f405298e3b121d5504328b2ac63e668fd05a48763499854c638eaa93ff4cd8609a5043285e943b4a1d8d0ec482e2416aa0cd32c1185ee459e629ad05a485ca4924643a30af282f9415de1f6906388284ca77953a3b16a8ea5c57b143a3860082e2416aa5ea30b20857843bc217d7051b87da4195a0bd10fdd831ec2cf61d3b045d87aecc4855ea3860082e24a94609410e9882cc42e6208f70f7b856042b6e1eb71ecd85a243ef6259f0b9d8241c3a8e2a2139145528e16aa1f6933919e28e18020b890fee876d4176a1eef065687c34104e16270e9d82aec2df60cfb184f59c8e16aa1fdd06699a48c3ec608e30b8f87fbc709a0cad114f857c41312177b057d874ec3d7616fb0bf39747447816923b3dc9a00a9247170f0f1b8223c3c1e0a0f064b87fdcdc470b89043682974142609753c81857742f92169d0b389b0d2e4471fbb063d874ec11761fe70ef38b3dad84715850f9699a0ae84769d9293687c12c84717dd04698b12c3ffd5823b3e182d5c3f6e0a9f05cf8317c2d5e0a0f2fe1c2d543ed21f8511ec832b4f90567c3ab6e82d54f38663c30bcb8295c3f0a0c71256458f0ebb864a6d33dc9970abb870c010fee876d4176a5cc304d75970eff2a731d04775e70e2e1e088f0f078325ce3870bf728e1c32b4c3870b550fc299a0afd87173b043d57b0e3fba0cd30fa182b0c739956c3847d99912cd8731f32b819dc0c18021fdd38a1876d4176a0cd70b3b82a7cb9870b550fc290a12998708010ec485f748e8615dd04ae832a43d527e792681917f4707e1739059c834243de616c10b7987a2c13367840a3a1c75542fba1fff046e9d50cfcf23c970bca8598c3cc64d03352882df42e7175438eaa8234c3ffe0ad30b59826ccd5ca27d10f315c50e16aa1f850ec69fe0a828708313f21c7eec18f61d3b045d8299c144e7410b321c7d8c11c61d52bd21c7f7419a608c305618e0eae4870c01124082e22c4870a670ff38779c61826908b621c5bec88861d3b044887eec18614443860085bec13f61d3b045d87eec3e76083105a887502ff074f8333d69be0e17da1e36a7c1c334cd7061533051b825d4c1625b8385f68223ad7070cd329c19ce0e16666ef8a9c1c3004171261830af087784195a0b5505f68325c3ed21fd13cc1c7eec18f61d3b045d8299c144e6102b0c1dc20c195a6e8305f68283add070b550fb49f20c47b15683865699a0ef90623d91dee85bec13f61d3b045d94a0e104e1f3b0f339120af9071fbb063d874ec1176153b05338289c890730c1145b5e20e2e725883859c8586414323914b841c7a4496f20cad3c818c30477ba0a6714e8830c2ee074103368155c0e11a61fff2eee8874c2e7208f3060c8256c95a216630f318e90417865c02b681c2fb417ed4d038ae582f2c11e61ef32886942c2f20716fb04fd874ec117608270f339840e61824f78a081d580c10de16af05aa823943ed24c02ab01c234c3ffe5ddd10e985ce411e60c1904ad92b442cc63a412e689700e91820a7318ef5300e135e17af347e888042f2e0cb70b949a00e171278f1186097f943cce17b11fc75fff611de0c19040c8e4529ffb0c0105aa87f742a8209e905f48265c166e164f0ae790bf4134a55fd0f478b2ac89fa15f70eb282e3aabfb17b9317e91df28bfb1d550fff82e2c2f161f8b0425823cc15e61ef304f987dcc2d3616cb0bd5825ac3ab6383f0be582f542cc6173916a78a9dc6a4162fd8b049162285fb1d5533be82e3c2f4a477d0b04913f4c9fb45890f47513f63fd25ddd0b9c563f63fe21eecb47ec7ffc1496154b0479877cc12b6083b0b319d9343cc54f7d846887f42eefb0b550fc29edf2cefb5b7d23bec2fb42bed7b7d8548823e2b6fb0c71050994df4e6fb330f05e254df616aa09351f6782714ca9216fab6bec76243aaa17890fe4989b4134a1f55043285e943b4a0b8905aa8334ce3ba17b91679929f43e3a0c9d0587999f63bde0a13063887da4e1aa0baca53ed49f4166e576ca93ec300417120b552c3e825043a6215c9047b87bdc3c6e1f692ff291862b0fb5fbd303e904f418be7fbd0577581f6111e1ff73fdec284c9f795fbd854f904f43c1d4fbd85c482d5419a663bd0af282f94141e0aef063887da4a77b330f0ee258ef61802413d0b878325c3fee080f305e879c410da6e750ea0926f43a76593ca4dec2d543c0e154704138279cfcda08932d2e82e2416aa0cd30fae93de461822a210b338799c2e7608bb05dd8301c18ce09fb060b85f243e660c5505f8855442e2a08690ae285d74164a1df50bd0582f610da0b550fee8334cb27a1d3b0f038551c104e09a704f39f9b415260893269e831f4ea7a1e670be2822ec2e2a4848a69ec550c4481753d8fee831f4133209670bba9ea72b27b0a67211a8c304e27b0be7055d8589c9ef1413d85c482d543fba0cd3261e87d8c11c60ae3051b87fbc2e3e4dd506389ffb43a7616fb0fa385f2418aa1ef10552530f618020b550fee9e774e07a1db50f779e5b418e248d4b81ec2d54807a17d7206a500f6bfba1d1f32b657f7619a61fff3eee828cc99f23a410be1826741222095b39c48577411e6085d0f7582632fbbb7975398e577762b960bcb047987bcc2d361ddb0ead892b2f3bb559d050995f843dde759cb8eeddfb4adba576d2a6e8203c183e171f0e8f8795caad956dd860082e2416aa1d31059885cc43d6e1e37065b8745414261dc50ea385cec3ef61f690b445537617120cd32bb6903742bca1de505f282a7c18be7ed505075037618020b890fee9cd743b6a0cd70f778783c14260c713cb68269cc32a15a6b9aec2e2416aa405d044785c3c192e0bf70ffb8284c3a2a725d044982a4cd53a1d3b04e38759c13ce7a5d272e822ec13f60c17242e539763fba1e67063e8c30416ea66d8bd2ec2d54b4bb0cb512ff87d4a94bb0a2328b65c97616aa5c5d065a8754c731609e6ae2ec2e2416aa7e6d04f38779c3a76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb553065830bc2e5e152f0f1782f3c3b9e161d36115832e17120b55066982114cb665b4b2a9987c74193a0a9d3da5c5874edf15b4b8b0e9c6e2d6970b71052e833b2e6970c5d2b0c54d2e10ba0acd2b0c8829c3d195d4bad8993f4c86e6454b04748253cbbe5454b8eaa87ffcab161e830b318218c190a0a850f428261411aa764b0ba191dcaec97424b23258996cb2e5464b8b5a8235c14ee0c9f04af82d7c11be6d8505175092e100217dd0b8d8226c11e61ef3048587bac17d6169b0f1d87e2c3e1261f329c585ad4136a15b5046b829dc193e095f05af8237c145e1e6f0f668f584d2e60a5eb9c5cef741061538b8400965ccb3e61e8d0f668273411421e5d27995562e1326660ab2c5c200416aa17dd0b8d87c6c113608f3057987bcc14961eeb05f585a6c2ed61deb046d87e2c11121f09388587a5c3a6e0c4f0f2785d3c199e1ecf0f00828f48ee6084530458553c3b120b5520ec82dc42f1e0b490b329fe4ac1171d8905aa9076416e2085d0bc782d242cca57e30558830a410523bdd0b3a8763c9bc60a87045d831ecca161e8d04e6832b4aa171d9104185942e3ffe164d0ee19d8cc3bc6091317e75c42e2fba1fff1250965cc906608630bc9924cc2afa1e130b9e5982eb4160c4f064f977cab4170b5531f985f64108a740b0b5a8235c14ee095f23c25b02edfe6265b052f5d02e2fba5df30f4b874dc3c9e174f066787b3c147a093d2b0293fcc4cb6154f37f9d95cce0894ff38eaa87ffc11361ef30bcd8290c2cc6168525f9c5a3c7eae3bdd1c5b58fce8ee67ef30517977ceb2e6265b044d87bcc3f161f0905b885dc49e6559f38bee87ffc1386763312d385cf2c3e708010e9092e4afde708010eaa87ffc3d0a5933053185ad411ae0a7704af824042e020b550fff91e14170a1f850f3787abc17861d5504699432416e24f730b8d82a6c11e61df30eed8d0043ad608330b0a82e5417a94f73a80c98ad411e60b8b161d51dce10021d550bee87ffc19d20ae9064787a14127143738ae582f2c2f9608f30f79827cc14966f12b2b9c2d543eca08453222565ceb2665e72b4b9c299c3cce1d3b045d87eec13f63bdd18ec579ce10021d550fff821b483b250c905b885dc49e660bdd0eee940642d3a0c5d04798a6ec1716151b04449c78c587608b10f2587674c56a1ef304598218c14c616f30f4183214150a16850f4085ac4cb664eb30eeb85ddc119e1d5f0bef828fc3dbe152f2302875bc175e08ad046887a44bdd217d0b2d9c593c153e0b9f062f830bc3d3e166f0b57928143e5a08d10f489bace6b6e17d0a759c300416aa5cb30f208250411ee1ef70f9b832dc3d6e161d0e8c93de43eca7238ae59c300416aa50b30520859042fae0a370ecb956743eca161d04ba9b0d2a1675f332999826bc2c3a4b78af99c5874bfa56f338b0e99a0a9e6708010ec485c6c113608f30f7987dcc14961f8b1c8987a02a6671fff280c823cc17162c3b315a8218c3d064784aa99d14cc2c3a6fd2a299c2d543eca7044ac99dc0ccf4666918a499c234c2e36089b047987bcc3bb61edb0419832cc642d7633846987ffc46ee1dc3322a5e8ce3aaa1fff0f429c0cc63e6169b04cd823cc3de60b8b0f259c78a986717690e9d822ecff1244338a9d831ec3a821f110618520ce49420b92b819c75543ffe17d90f428b0b4c3c55fd3a5bc87a3adfa770830ad753f4e10025ed305258792c11e61ef305c582dac19d6171b361285bcc11121f0938c982f743bba69d32dec824343c1a1ec1045087a02d3a708010bee87804147a64d30b068ca9c3ce95ed3840085f74c126719326c9823a43d2e1d3706278793c2e9e0ccf0f6787804147a4d532a699a84ad9a71d550fff87a14f62554d3a2699934e2ada50c8a269c762411a61fff0b0692d4ce3c608890b8d87c6c10520c29047982bcc3bb6176b0f3a8317410ba08330ee18bf3296a7178b0fc582bcc3de6176b044d82f74133a1e74a6a9c7ffc3bba6f410b8d87c6c113608f3057987bcc3fd6161b0eed878ec2ed61f8b04449de4c3d060c4306479581488a60b5504229514c15621d8f05568284c83b20b6d0bc78584ceb724de2aa29c762416e20b48a229c762415ea154f0eb6825b4c08a41d905a485e3cff270ab10ec782d54108a7a44bbc9c75543ffe090d0f068598c10c608d529c952e4e3b121f29062854e4e11a61fff0eb6879cc10661dc30f3a5364e2fba1fff3f4996f643bba090d0f068218c3afa5c92b8c9c20042fba1eb504da85832fd271d550bee8234c3ffe5bd90486878342cc608630b42875f4b9260bdd38f187e342d6664910bc55724e1002171b0f8d8226c11e60af30f7987dcc2ed61f8b04449ee143d821e74b049c2bac2dd61ef304f99bc4e1136084b36895dc4e7a9a153aab89c31141449671385aa82e149ef97b1386219478ab627095b0ead82d6c11e61ef304f98292c3f160c9b3689dc78c3bb94d138ece82772ea2716b93f2287ae2ca27153b31c287ceaf2270a4b0f25823cc3de60b8b0b798992c111141138afa82232fc271fff06318256c98261d5abb09c2344596d56138fdd8935c8c271d3b05338de3ab427161d38415a84e7d9a1d88a509c5d042e217213852287d12a427336f04005884e3b121e9d04ce9230412ba0b48a609c23cc3de61f733209c992cd44944138eaa825a4441e61e33df0859aae02736e10fff5404e16aa0cd33adc87f8c3e660a55055a82b14194957e3860087f742df609fb0e9d822ec110e1f3b0f33995e43d7143e38bee85a6c62622be10b9e5378e3fba1eb90b5c8a2cc11321f591b285678e2a3a4ad8b4f1c570c2e7949e38539820cae3c749d90ec45478e2fb261e38ec48755411a6440d04f69338c3a920ce50eab85edc109e0a4f044f8267c3b3e1f9f04e98774c87ea7a7504d2995d299c71d5505aa93a34aec61d1d0aeb82ddc3e9e159f0aaf82f7c107e2b2135da8c7cc11ca17a53fca857baaec70b8905aa8334cdafa4c630f8e8327494c60b0f2eb1875949ac61deeaeb1c2d54ccfa4d638ec4875542f4a) (ReplayFast.packedGroup 6 0x6207af998300416aa1fdd0fb29601cd00e1db505da826bc2c3a4284ac03c3314a77568078eaa87e94cb75700785aa9efec185e172f0e978773c151e162f0f9b8765c2a5e1f852d095efee4c9661e2adfdc234c3ee616f3047987bcc12b617db389d5f7ee17da52fb2f7d88b9c11a61fff0eee85c6ca6d208f305318776c6ff571fbb97d876743bba1d1b057987c6abdf71d890bee87ffc3c52162929b4990642ef20a631236825f47f5972fba2088c12aa5f708010ec48755411a61fff0b618570c2f863fad25f5946ec2eaa1f550eca87a54172a283b041992304562e08f30bed820ec48da0b8b055585c6c3eb61ef30ef98260c3b0616f304558552c148a0b490fe4830a410da265b04f185c242e8a09210f4082d04cf76607b233d999ecacf677bb0fdb8593c153e627aab3dc7bdcd4f5667bb9c18334a8cf70b5504b287d943f9d6a7ba13d8593c153e0c5f313dde5ac185d427b85aa87f7419a653bb0fde821f43ec608e30b978777c674e08450b0e96524115a334ab03dc2e2419a60c9d054e85f7c9f770c333da55deeecf7271ab29dd59eee18020b890af085f842dae08ad0b0e935aaa7770b552add82a3c3a9e0845045685874f10a5948aaddd22e4cb77161d05aa9a6ec108a47f8b4ddc2d542f9e0a133675546ee2fba40bb235d87774d232171b167985cf411e66cf9395d51aee3ffe4abb0b3183174562d4abb862e9caee100217dd0469820cc91820bdb0fed85ff43ffa0af304f98342c3a5617eb049d857ac3c0a534b305dc788414a140bb8ec485f7411a617892e9d823cc2e36095b0eee891b42d52095d04199230417b61ffd0579874ac3c095d3b8bee8234c2d361ddb0f1d8c12c2e7a08330eee9586459e5493ba9b4891b2e277465b0419544ee10020b550bee85a0419d20ae90b7487ba43d2e1ecf0f0082c04147a093d0ba193d6c847608453c1d508ee3aaa0b5504d2859942aca178f0ec78d2bc182a3caebc1dda0ecc2364bf2b41dc234c106617b33c6d8234c3ffe0ad139ed8290c11c2658b0fd9829cc164617230b128553cb636098eb9edc75543ffe4ddb054285a14131e725b0b475376e3ffe42db0b4793b6c97d60a63326d830342f86098f0f4682b342a9e738529229944c645d4edb8eaa8234c3ffe1fb3053985c8c2c4a0bd504c785e3c102a6f5b0ec750b6e3ffe3cef1dee9d36c2e4654daba6dd936ca9b7625b04c75936e3aaa0b9506025e36e3aaa1fff04ea87d543f4a0ba50ec785e3cdeb62ffb04c75bd6eacb60b54a7adc755416aa08d3268d9f26cf0b608330bd99196c131e56052f2d8755416aa08d30fff9296c2d1e16851d208598cbc360a730b1282f542f1e0815042a8556482561d8eaf2dc7e94174a1d8f0bc79596e10aa155920955196e3aaa1fff054285c8c2cc54a5b84c79c96e79de3bdd312dcba3c16aa088705439a3a43a7608bb051a87f9c3b8e781abc2dc755411a61fff05699846c2d1e56052acd82b44e7360a850b6a96e6c3d3a2267045182ab48d355b9bb68d8553c3e5a7ae8b9cdc2d5411a61fff0f3185b0c19661eb305a29466c3b1d559b8eaa82d543ffe09d50fd28798c3b1e16c328cdc74543a3261d93f4dc2e1c2f0e1d3b0b9d854ec14ce0c873c0251a6e3b120af50bb687834141a0b7130f98782486361e74be4dc234cb136609b04199846c2d1e56051c5b9e26e79de3bdcac4dc75543ffe4beb0b318261411c1609b846987ffc3f660b230b918553c3dea098f2b02833b43ee25b1b8bc7822b411a257e32f749ce2ac637091305c950c6e169216cd05c6824a2da370af53b085346e16aa08d30fff832143b0a17850b318798c131e168f05e18dfeac2371d550fff85a14f3d15e1b8eaa8234c3ffe0ad30fd98598c10c616850fe15686e11a61fff0fb985bcc11e61ef30b8d8256c2fb60bdd0eee8218c2d666004b20dc2f74ef121ddcbc0dc2e2416aa08d306698292c3d561ddb041985ecc3e660895055a8595410aa17c90bc787f24695d5bebab4a87ffad7d74d49326452fae3aaa1fff2ea58269413aa1f55056a8219418ca1fa505d296aac17ba1ddd0b4e9c7ac3d067aaab8f5c334cadd61d3305998333c16be4c39062e8a6eccf7156eb85aa953ac185e0a8f0b97858bc3e6e1d970a9785f3c10da0a130b0e9b3ae12ea403912b691fe2a9d7676b04cb82cdc2c9e08cf05aa87ffca6d2265b05318753cc56a161d0fe485cb4b29208453c4259dae18020b890fff9d5ac2bc217e129b48996c14c616d70b61858742e5a4d6b84ba8ce2aead7696b0fdb82a7c18be796b860f85874f1f1696b85aa8211418021fdd0fff82034e356526b0eda82ed43abe5369132d8298c2cbe62b5045687f24f10a088ca935db1ac2e3e1fef2cbc85874d3f16c6bba358257ca8d5746bb605951ae3b1217dd046987ffca6d25019261c831742cc60a6304798a6ec2d66167d315a82e2c16d60b9b0521830a414ea093d0afe82c242ee26a690bf485874759a0887064385a1c3a76173b055d8299c3fce15a705f398ae2e3570c0105c4874c43e621dc90f7b87adc2c3a7d292c7c8f74457ae09a6bd55db9a42cc55aab8bee87ffc2e361f1b044d8326c11e60af30f79827cc14961fcb0a9587bac17d61feb0b0d85a6c3bb61e3b05a582bac2f360b5b0b318298c3d06167d0b6196cac3c7a7193052156cae10020b550bee948ac11d20ae90b7487a5c3a6e0c4f0f2785d3c199e1ecf064785e3c3b1e0c0504c7821542ab21d852095c2d5419a64de32bf18221c150e3bdd0e9d822ec3e8e1fe70ee38f744988a5012a915c300416aa17dd0fee85cf417fa17fd0ffe94d2ce79649cb04f48265c166e164f046782a3c3a9e3acd0422822b4110e0a870e9d822ec2df60c7b1dee8c7641062243d0ac75cf2e3fba0cd30fff8230c15861d330599874bc77e61d1f33dc85f0c3b8622bb226482dba93971d89046987ffc10da734b0419822cc2d660bc304dc90f8cd6960b490556823b4121209290ff090b2cc5b24ccaa165c2e242b921dc90b0e9cbb2999754cb0b0e8b43aa997))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb305ee945e4118974b78e8c92b64bd321e431ac05e2de3aaa0b550647854e43eaa17a50ed28763c2f1e1d15279b5bcde2a3a7974a79bc2d5419a61fff0fb487a44a26e098f380987c8c2a9e3a610fdd821ec14f61d3b0b9d82aec130e1fe70bc382f1c17723dd1057c82ad414464644a89bc2d5410aa091d3acc8f744156a09c70ee3874ec1176153b0b7d95b0ab46f0b5504d285d942a720c8ea91bc2474d7ad6237860082d543fba09e90ef48265c2c9e08cf0f4782a3c3a9e158f0f4885e1411a2766d1d99580de18020b8905aa874c416620cb704bb82adc3ed21f8534ec9000419116bd7860082e24bdae62d70af085f842f2e0b5504ba87da43f0a0cad27ab5975ed1ae1d88a2ebc7eec18f6167b0e9d822ec3d760a670ff38779c6f1e6908af6bc300417120b550f20825043a620b310ae48772411ee1ef704728bc7c3d1162d7aa6b9bd5c119e1d5f0bef828fcbf860baeaa6bc593c153e0b9f062f97f0c2d5d68d7b34b9015c2f1216290ace9865ceb2e58570b685bd5ebb864356a7abc7ffc1862087b0b9d82c9c169a1d4d0b6185a747cce1e62a9abc5624bbaa1daca1abc300416aa1fdd322b827a42bd21de90ae787a3c11ca0b8905aa87da43f0a1e913e2b822e4110e0c87054385a1c3a76173b045d82aec2df61787063d833ec60ae08f904c4856a4f0a17c578eaa82a3c8b1217a53800831c4171d6457a53682d543ed27466ac2bc9e2c2be65bfb0ef99b05c3b362556a02bc762411a61fff38fd82b4c2d661e630aad82d6c2eb62b170579827cc3be6160b064d8322cac8a7ee6aecbc256c2fb61d9b1b1d5d65e3ffe170b04458322c11e609f30ef98776c1936175b202a5865e3ffe090b0685823cc15e6171b04ad82f6c80a966978bee8234c3ffe0bdd1f3385c6c3e36089b064d82a6cff4e1e630b31823cc15e61ef304f9877cc3ee6090b052587b2c2e561eab043585a6c18b61ddb0b0585a2c169616cb0b5585eac17961dab0f6d8222c3ad6642322739545cc6d25c910419855f43f661592aa8bc20043b121d550bee8234cafce5c910419820f416fa157d063987ecc14e654e9320b85e24d82e0a29040882f543d0274e705329b39c188a1d250590854843da16c17840085b4413a21e2104a85905e3b121d5505a49fb9ce5d20b910f2c97f9c17aa1525390985452bfcf1d55056a9739cc9ce08c4abf3c20043b121d550bee8234c3ffe0ad30f61832cc3d6608a305018200cf9d25ee705a49fb9c17220aa90f9487a0417aa5ce70ad282914118a08c13a745fb9e8ece0800af73c20043b121d550bc4824a410221e81048c9b39cc5ce0bd506628b46c3f2962e78eaa87d54e9ce5ce786228c83ad9cf08010490998e2e9cf1d5522ec9939e2b4a0a44a273c20043b1250e70f40826c41052239aa873c200414020cc135b385b42becf1d890f54822a419d9776785aa8223cb6ce0bf6a3b3c5b4494261ed0adb3c7e14ad056b67840087a042ca21f4106608274286cf17dd0fff8798c2cc6363b3211957a41145656784ad8266c1076363aacb3c5f7411a66f890fff5c59e2ef6461321a25859eb0ce1e62a0b3c5f7411a61fff0b8d8326c11e609f30b4d8776c16b61e6337c48598a94cf0a5d04d45c99e18020b8906188cd043f761d410e9d876c47f9d746785aa832b4ce0e08e530e19a19ab0cf64230b315a19ea82278f1340185bc44b6960678b138feacf14d7fa78b8d8326c11e609f30b4d8776c16b6363aa3d3c31ec51821f0cadd3d9c1cf1e24ba785aa821bc195a1f8513f950e9e3aaa0c690aea8b6b414961e4b0aa5823cc3de61df304ad8266c10765aa70f418d8ec495a0cad33839ea9c94da68f105aa856bc11ca5354bd53dc9b43b9d5aa7b95385cbc3a5e78f0b953c7ffc585a16630f31892b4c8460975338382d54c16258a705c287cbaf14f74190ac45629e18020b890eaa87f743ffe744732c39609c8ff216b50eda82ed43eae0c770f278227c2abe0cdf0b17832343d0a0cad25bc8209c144e162704d7874ec11760abb0b7d831ec19f63bdd0618820c42d2278850be48597c2ea215a90496825bc61a61f2339138b6b45d4e6a278f259289ea1822c2cb913c2d544cb61e0f047282622f84f7f873fc48209c144e78850e9d822ec886544278b798266ca30d5827860082e243aaa0b550fee8334c3ffe09410e9882cc43e621d370bdb829dc16ee16f70fc085b243e6e1e850656825d49ef2082706138289c2c4e1d3b0b9d822ec157617bb06838299c3ece1fe70a8b8569c18f60cfb2c7c85eb42d3a0b9d0f999d51c166a17350fea820c447b20a89065b878dc3cd2081304298259418fa48c704bb83344125a0aa318698c65c3ae548c798ec8328c2bea09d90b415031e3c2a4818bfa3c300417120b5504229d11caa8e658734a387d9412821d310f98825d49ef20c270b9d8569cb1f217ad05ce9d51e10263c36aaa3c30043fba09e90af49ca1c19716947860082d543fba65870fb291fe43b6a0bb505c0832f4191a428504138309c2c4e1e270e9d85cec15761ebb0ff38241c17ce1e871ee88f8ec3ea57447860082e242bc21de1065693de4718217d0a423c22b4ff0e08270513930ccf1097f87860087f742d1a0a8d0bba82dd42bea1df517285ee1e2eca1f6937225ae1e16b631cd10cb5ce1e180208270b13874ec1576153b067d826242b1215a118425961e3fba1fbd0f7b91fe2b30f16230aa65a61e64962c2ca4c3c7dcc2d36518796169efeac30f0c0105c4857842fc20cad04ba892cc7b161d4cb343c755410ca593326a48992c6c2a2c2cb943cd83c9ef152878be882d444fcd428785f685f7411a61fff0eee8317410661ddb047982aac12b616630f3187c8c7f5a16c304e1855f416fa70070bec889b4f60e67078669874cce7057b078ec487f7419a6086d117399eec3f921e290614981ec8a0e1fbd043e854cc3dee4784a283c2e2416aa0cd33b03857942fca1fb70b2782a7c2d5e1f650f489fa6c15f17607860082e2416aa62070e9885cc4196e1f65316483314e355) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce731cf5be7e19a61fff0ad185f1c3f8e1d3b0b9d8749c134e08e70a9382a9cc73f158d0b56855342b5a1db30b115367e3aaa0b550f4787e1495925b71063885e94171d499f860082e2416aa469f0b20857843bc217d7051b87da4195a798305e851a7e18020b8905aa9827c12821d310598823dc3dee1f69054485dec19f61d3b055d8299c2c4e6102bc4fc7f74bfca3dd1054688904a1e21752b04fc2e2419a61fff0ad19d47c3e3a0a9d0eaf85f7c147e0c33065697f0cc0f6097518608550c863f0a670e9d8749c11ce5986a68fca7443e4d751f860082e2416aa1fdd2df7876d4176a17b5054f832b43ed21f0d04138289c2c4e1d3b045d82aec2df61f27063d833ec2f92172904728762417121d5505aa826242b1221410f78856a4175208450fc282e142c3e1fcd0b17826bc12de165f0ed28b3cc535a246d0f4a8763410ba0b49189d90cc2b7df0b550fb4832b43b1a67071d2d9f5bcc1de3b5f2fe1825d42d5e5ddd18b5913bc131215890438831c415de76ef0a9d85aec3a761ebb04138559c88e176ef8400830043aaa0b550ea08982c2c4216a10af887a0482860c1f0f0c82114170a15a50617859bc2f321538a277c5dec19f658ef8e9d82aec2a760a670b139120ac1df1fdd066987d8c11c60ce30a998777cff4e085d0aee825d42d3a63af3033856b43e1a15a712f98982afadf1fdd066982334ecde1f6304718338c2a66796fb1d78300412ea60670f86877d44c161d410fbd821c42e7615a70bd65d9be17120cd329aa877942fca0c010eaa97f0c2d5e09753dd7874ec2a760c4705338c304516e42990b139ce1c15760cfb04c48562410e20c710ea082bbc2c420b510af885e94a55e6179060f85e642cdd7baf8bbd8209ca4321f0d1860899444c1563af85aa854ec66825daf8e9d9f472db5f0b510fe6536be8f4e0c30bad7c2e24104e16270e9d82aec2df60cfb169d85f22e35f08010f408ce443ec141af85c48209c144e16271975874ec11760abb1a3585bec18f60cfb05e88cecc2f9152af84009777462d63fd8be57c2e24578278850a9489732e95f5ddd0ff4854e2c95f0c0104569f09af15f08ad3fc3562be759a0887054385a1c3a7608bb055d85bec18f60cfb14a053cbe18020b550f1b9211c121d472f84229ee1af65f0bed391756cbe17120c313d428c49ae65f0b550ba198cbe108a5546a197c285410657d2f8fb985bcc2be608f30f79877ccbb2d652f853387a1c18021fdd0b5c9c0143d71712f866987ccc2fc64a5ca097c7dcc2de615f3047987bcc3be6095b0bed8766c3cc659670b315a8be2cd624f30ab55c8be801a7c2f20b3925a4c8357c2fbda78b3cc17ba169d18b59833cce0e265b326785f64e39e0b55042285d0cc30e74cf27e78593c153e51cea7e7c300416aa1fdd36e79473c3b6a0bb50b2f87cb4111a0a273c42822ec2ed2169111285b73e18021fdd04f4857a43a9e0cb90f9687a1c3d761e271a595c73eb89e0b88a8e7c2d54e99e6785062f87a7c3e5a1f650ba18d2cc3aaa08270f139dde43a761ebb060f854ec14ce1e8705d28c8bc9a927dfb0b375d33eef72607aaa67c5874cb0d64cfaa8798e3c185e172f0a978765c3e6e0a8f20675833e53166948a067c2d549e9e0b85249d82f3a9e9f265b0f1791d3cce9f7385186051d3e2c3a58a6bda7c2d54ce0e4d4f2ea79543c3b2e1dcf0f9b82a3cbd1d5d4f8bec889b4a29d4d4f860087f743b6a0bb50bda8335c2cee0a9f0eaf99e3c135d514fa0a785e5ce89d414f860082d543fba424f04f4857a43bd217430fb287a44157223b70543824d411760c7b11ec5093e1712684f2e27c5724d89f1dc93342943dae89f0baf0b57821bc196e1e8f36c291e12d09f0c010fee90e3c3b6a0bb50bda8335c3c9e0a9f0eaf99e3ca46e1e0eb3c7c2d543f0a1e91065698e3c2e86088d3ebc93d5ac71f550f0b1750e3e18020b8905aa9fa3c2bc21de10f4b9063c3f0a698f2a878765ad31f0cad0be8831ec11760a271a595063ea46e0c96bf47c2d54bd1f1f850bee95edc81ee680f041e96a3cb01d7a8f9e508ce1ab51f4a8f3547dfe9c4cb54a8fbb0799c1cd11e0c5f0f4f85cb42c3a1e912a479543c185d548f85aa87d942e8624d7294394862d11f4d0f0fff94da42cc61fff0f3187b0cee1e171b047993da2ee1f08d305ee877742d3a71fb0639912e417b617db057987bcc14b616f3045185d0c850d4d0faa87854bc9c1d550f8eaa87ffc930e08652213823cc3de6166b0b8d8256c2fb60bdd0b3199a1cdfa14e0f8b979684aec1f08d30fff979a49f0a1f73067985bcc2be65a1b047982bcc3de61df30b8d8256c14b617db0ecd877743cc6642332085603e141e5ff6b407d17dc87ee53f7047987dcc97ee77f72ffbc2c3c111e170f2d095dfdef7f6172f0e97854bc3c5e1f2d0b0e9870a97ef0a0f3dfd830baa7ef171b04ad967da87ef0b550bec9fbdc173e0c5f0fb287a4479de69f6a2fbdfe9cd70e59f7af7b82f72d3ef1e9f0f969584c2fa20b510ba18d05afdef66f738db57bde11a61fff0f318598c2d6651b6b37bc5f743ffe171b064d9fe9c11e609f30b4d82d6c2e7a16630e9199c1ce1ee0a3f0f6f875bc8c0a1e910f9682344ac2617d0b87bc5d0ca1ef161d3fa3583de3eca0b54a07bc20042fba0ce905748313c2e9e0ccf0f67828f4127a09f73ac28323cac0a717705ee87774caee154f39c29944ca48a378f3c02595de11a61fff35c3859743cc616b327b85c5de11a61fff0b8d87c6c11360c9b054d98a4411e60af30f79827cc3be60ad304858292c2a561eab0fb587bac17d61feb0b0d8316c3bb60b4b0f1585aac2ed6085b060582bac2f361edb05ad875aca2761663042e9e26cf36e08a2abdbc200416aa17dd0b04948dc19d20ae90b7487ba4189e174f066787b3c147a5a373c5b87da479de151d375b5e6de3ffe1f230aa79584c74c171b7a94882f72a36f4f71046982b4c18e662910eee5bade3ffe71670ac4822c4a6d21e633a5b8763cc56e629127b8831743bb962b7846985acc3d66) (ReplayFast.packedGroup 6 0x16fb11f0831ecec25a6c18eaa82d543ffe1f690472822b5fe820a8f0f42938fcb87d8ac18456acb03e5830bed66c06cb07858215f705f6b3604e65e0a8ee160c755416aa1f6904728b23c171eff4105478b0b42f4a169b047982aacb292082705138589c3a7608bb055d87f9c18f60cfb05f38f7455a0215890fa987e14116216e30f4787fa4102a0cc4ffa0e8d0416a9bf418eaa82d5418d21e690aea877545b5a15f705258592c3c96154b0472823cc15e61ef30ef98256c3c360c1b04cd820ec155a08ad61a0ad504585a0a8f51a0c2114b15dc3418f6e82b74b29208270b13874ec15761fe7067d82f9c7ba2b480daa0c7ffc5d4e29ad0f3187a3c2d86642322c4988db72831fdd0669b59043f7a1f630471b05031283169b04cd823cc3de6171b0f25a85062fb6f980e0a0c2d548ff25949045a9cbfbbc830b550fb4ad903dc831d5505aa831a43cd2088f5b20c2394f2ddd6418456b99032c8359670f317990618021d550fee87ffdce0216b50eda82ed42f6a1fb50fab831dc3c9e089f0aaf8337c197a8e8172c082fb42e1a082706138589c3a76173b055d87f9c2b4e0be71ee8bf6042c5e1e850432bc104585a169b0ecd823cc3be60b8b0af98992d6081f041c3c09629b60830b550669822243e1208b10fb885eb42c3e17e304b2b3c043e65ef81840085a6c3b3608f30ef982e2c2b9615f3161e82224ee821738c3c0c755416aa0cd30e9a82e143f0a1f530ba9825bc135e0a130bf187bbc3e6608150449adc042c3dfd8185aa8211416aa170d5c4085da4f109cd818eaa8b0b410ca59330ecd898544c95e58185aa8783c3ed208e54cc07e6063b1208d33aec9a46333030b550fff8568cb3f25cc306138589cfe8e173b055d9629c164e0ce7067d82f9c116a15890fa985f8c135a5986c740c755416aa0c690f34877545b5a1e0f05258592c3c96154b0472823cc15e61ef30ef98256c3c360c1b04cd820ec155aa481744087b7415ba59f90b139fd1c157658a7067d82f9c116ab48184c485d4c2ae216130fb66920616aa2c2d0b178211571031f0d06139b754f95de88185aa87ffc5d4e1e6312568788cc84609af04b787e1411a269d97f80d347c1059bf018eee8317486cd9f018fff874b42ec26cd2e780c2d5416e608930ba96dc063aaa17990f4a8fb63ce030b553c578209c2c4e1d3b055d85bec3fce0be71dee8f744c95e1d355980de3fc3ea5d3018ec4875559a020b950eca82d243c9650c50f7985bcc4c95ed018b49832935a03753f3c42734068dfe4c1358807d4063fba0cd30ede82ef42f7a1f4304618330c15860bd70beb823dc199e1d9f045e85af466a6667ad880da7fda2030b1b044d9344bc20308010eaab2805ac0208f30fb587fac2c360aad2c7f87bd4fdfe17210bcaac003ac031d890eaa8546c2e3646ff04ee85e543b2a0aa90ece93ffc1146a000e500c20043aaa17dd0469824f4107a75ff04798282c15160b8b0565858ac1556151b0b8d91bfc3e12170904ee85d543b2a09950fa087674156616b30688856c5400253ff04018300c15e61e1b2fb36c0063e961feb0b0d8336c595da001846987ffc2e36095b04ee85acc18c54fff852d8596c3cb60af30f79827cc1036091b056d8332c595d53ff8679820ac3e56264b0adc8291416f25212baffc5f743fd6161b0556963fc2c061f6cb4ffc755411a6096b044d82f54136609dcbf7fc20048dfe08f30fa587dac3dea172115d351bfe3aaa08d30b358546c2e3667d8b97fce4dc12a552ff8b0e82d549ef208270b13874ec15760be723fc874d4846a78ff8bf19d51ab1ff0a5d247f5a3fe3c3a78f0a47fc2dc42ed970ff8b35875ac11e61df3054d94062beff159504195bdfe3fd21d44a7bfdda141801777f85e18785416f1677f8f4a9edfa8eff1f2d10ec5edfe4a9e1d54adbfc2e24c6fe5d7f05649267c161d637f85c483324933e0a0eaebfdf4fc111e170f30bf8ef742df609fb0e9d822ec104e1f3b0f33832b48905617faf9f8300413261d8d3bb3832b4f9062cf314d69a8bcf206427f061888f048ff20c9113868750284ff1d8905c48755416aa1fff042282e143bee17f728f1891b412b6155b29b4823cc15e6090b0a9587bac17d6169b0eed878ec3c5608db051d87a34857e17c90b9482d242c2a65bf0f9182174159a15dd0f36917a4507565bf8eaa8234c3ffe090f0fa882f443fc262bf3d5f82f54172a0833141d82f0c2ef215b30ff4830642bc57abf8eaa87d542c720c390f029908c2ef162bfb05d82002857f1d8905c4875542e921fc905a4954fcdc4617a50ffb5e2fe18020a670ab3874ec3d7608270b5d8ad743e197f3fa69f82d52be7f0b5504d2874d412ca1f6505b28203c3bee1ff73bb39d2bc2f320cad3e41947a42fed7d3f85aa974fe3ed26e3f234f534fe3f0a5b2eba9fc5a4465cd553f8eaa891b43b2a095b05ea823cc3c2a304b1e4b544fe16aa17b10bce8945c3c6a7000b71fce96c9c7f0b550bd8856243ef608fb0b9d822ec2ff60c7b065685a442f3a0c310f1a82ca2b87f0c0105aa87f74933e15410af4877a417d20997059b8593c119e0acf0ae782104157a15bd0fb482d54195a76df2def87a3c3f0a4b78adefc2d5474b653df319782a3aa7bf4f7904ba9cb7ceb5e725eaeefc7ffc3cc615c330ef5d77e12b6155b047982bcc3f961eeb0f15856e43d1a611b1c575877e3ffe1e630b3182f0c1646152324605db7e16aa0975047285d0c151e086d392f9367ce5bf1d5505aa8a6b4cebe1d3b0fdd85dec2b1208b1063882e3c2f4a08150ff49d2bcc1be158f286fc2e1463b160df923685e6412b6155b047982bcc2e5616ab10b359d7e3b120b890eaa85bec3e8e17c90b9487d441692161520af820c447c20c7b0ac7822ec11f6158904c4831c43de20b8f2bf087e3c2f3274aea0afc755416aa083505c28563c48da0b5b04f9855ac94be1f8f0ed29c2c294bf1ef104525c97e19a61fff0ad18753cff4e085d0aee85a749b3e17b937cf87fd43e1a08270613874ec2e760927065382c9c2b4e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9190d128c755416aa17dd0fffade443d1e1f8522c4878b4125a1d4f11ecb84443d221fbb13a887f942faa1d150f8a874ec3ea20b8f2bc487d1d08423b33252f8563c2d861f8f0f4a85e6417aa166b0ab58f4b411e609f30b0c85a6c16b6173d0e918318b6f2317b905aa832b412eae1910f1a854d42faaa391050985f8d8a228991043d831ec2e7608bb0b63823ec68ee0a94d1c8c755523220b8f5f48b66443d2a1f8f29d1a36441126cbe0c6c8c2e2416aa0cd35988874ec2df61f470ff39297c3e660c950be4766462b1e89910fdd9c88c3a76f190c4c8e22443ffdf191866987ffc2b469f10c8c8c31c4e6f9e191f14885a557d220b8f0509a3c437d2308010eaa8234c3ffe1fe9040a82f542cd61e6b04b5823cc15e61ef30fb9878ac2d5608db05e585ce47f5e1e810fa085d04198a177906598570c13c5e291c148adc4589221f8ec148c2d5414a6c5110ac782e14156a09c70ee382f1c3a7608bb055d85bec11f60a7b14a07124616aa1fff478882e3d2222158f05c2a4244e4468891d9d09d4fc3a9e092d3b6f6424616aa0cd30fff8568c18a60ab504e3874ed3e230c470573a19845bca0b04c788c571418e2330edb88f54442d2608934388874ec12eab310c388c2e2419a616fb0fa387f9c94be1f330be482e742d222516d988c2e2419a6177b04d3826242b121ef10bd885f2413f61dfb045d87aec2d4e0a170b56ac5843e65d51185aa832943e8e5daf38647144617120a130fc982e3d22221f8f065287d1c118e1d3b0b9d85dec3df620d8c888e67043aa9e11185aa87ffc3d1e1f8522c487a443c5a092d047c8753ca27e5788c708c755416aa1fff0b049ecbc10ca1e2d0496854b43a9e09757790a5044196a0c35049a87cd477ba16fb0f7d874ec2e760b870aa38291c118e86610ac7b30443d1eac118f48823e39823d3a15b8087e3d57c21f930652650463aaa0b550669aeb84116a08350f1a82e143f0a158f0f47b9b843f1eabe1050985f8c3f260b8f065282054118e0cc70b9d822ec3df60817058b87ccc2f660b890fff82fb537c20bc33f098788c3ae61f9d05ae89bb5a6019be1e41082ac4a4f1abe1f9f0b2f86194a304f0ea97cf8617120cd30b0985a4c11260bed6cf087ccc3fce0817060b874ec2e7608bb0f3d8551c134e157b046385a9c9df208a50b56820242f5a174904b8767863aaa1fff045982e756dc2c8214f7093be4171e0ab1293c831742e460b9505ea879cc5aee166acf70c551c2e8e1d3b0f5d8329c2f4e57d8db70c75542eaa16154ab079b863aaab7010f4a858543c2a9560dd70c2d55bb421e8f7d30874ec12f616fb062387d1c3d8e0ca7057387b9c3fce3dd168b0bf5843f1e94e1055aa9c842b8e0b8f0b9d8284c3a8e15c4ca70c755416aa0cd30b4abc38516c20a130bf182e3c3e6608150f2aadc042b1df0e18eaa8334c3ffe15730f9987a4c173a09f55db08234447c217050b488788cce26087b0b9d8751c164ed3a10fa682f542d86156b1b148318b76c30b890fff8568c2aaa09a30ba4937e316c372230ea98579c3bce173b045d8751c3b8ed3a17bd07f58617120b550669a95842d2a0c55052a85f243e661fc90459a558617da22e766806958616aa0cd3055ab0e84194a15c70b5687e4c1126173b0f998569d62c30b9d0ad67458616aa0cd30ff285f550cc2158f5b8087e3c114aed010652820242d5a1f93044987d443e660b9d0ad68569cfd860830c330c2344c2f1fa6185c482d5419a61fbb0f3d8551c158e09c704d38279da742f7a10a9a85f55b0c21f8f5b80a9c842b1e0b8f0468985e414260b150b8a8291c3aa6173b0f7d8205c2f921f3305ae87c4ca6c1d861861882d5419a6169167d08754c1126efa105e285c543e660817050b85cec3d7608c70efd885041149efa1854a825c49b09cfa1850985f8c1529f7a18eaa93be4171e1fe959d0adc043f1ef3a10b4a82f542cd6096b047987bcc3ee60bcb163b7ce8707420b54d9d0d1dfc2b1dd3a18eaa87f94102a4ef905c770e86e192ed00c1d0c2ad4e1920c5306527768617120b55066987a4543421d3b0fdd82e1c3fa26713047c87d442b1e1fe50bea822543e2ab7010be487e3c3df61dfb0b9d87aec118e0a17152a8329343431d8905c482d5412f616fb0fa38329c3f4e1fe71ee8bd2842d5a0bed495087d4411a217c90ac787f242f3a1f156980823e414ba1f8705a4822ecf2261da70458876b325430b550669a1084ecda158f047c87f942faa08955b8087ccc3f1e089306527d286171209f5745085d243ea2362f11f09d9b43f1e158f047c87f956e01e8a185c482d542f921f15047c85e1c108e173b055d8571c122e0ab53897855743e260a552c7e7bc8616aa1d35059a858d416ca09650b2982e3dd6421f8ed390c7554102ab7017d90c563c11a2617952908311bd6430b89043682fb51a421e8f0f48823e4170e1f873b36874ec11761f510b7d8329c3b4e17c90b56b34862f3a15acc690c7554102ab7010ac782345d842a5218e9d87eec8efd85218400830043b121d550fee87ffd728215410474827a42bd21de90b4b854dc149e094f0fa78273c2b9ebf4154e0878b4e65e0a8f0f42b2f042bee0bed0432a2084585a169b04cd8766c11e61ef30ef982e2c3c9615f313258b0f411121f090f4082dc544430cb105a4708863aaa1fe9040a85ce42b963a2d0ee57b0863ffe0c4711f085c14c2f21fc90f1185a559a027e1305e188b9b08430b890f489a7643f7627510e9d85d2447c1c8219173b4c0310431d5505aa8334cb292082705138589c3a7608bb055d85bec3fce0c7b05f38ef747ba2ad010e9a82e143f0a17530fa98563c3d1e0a130bf182e3c3e6608150449adc043f1dcbc185c48755416aa1f6904728b23cb2920b8f04138289c2c4e17a50e9d822ec157616fb063d833ed5a0209890ac482e143f0a17b10ac787a3c2f921ef10fc7a67063d2a17991d966a70715821d5505aa87ffd4d8215f73d9783214150a16850f428563c3d1e0a8f046887d94759a08870543874ec1176) (ReplayFast.packedGroup 6 0x21550b9e8570c18323fe0c084d8afc1671fe0986008562450d6177b067d875d43a760abb0a9d8589c3a821df505467982613daf980d304c2f74c4261ddcc304fa8245b59fa098eaa87ffc2d0a1e850ee77a82614961e4b0aa5823cc3de61df304ad8266c1076bed0d104c7ffc183215c30a9c8318c3bf21578ce04c9e2ca3c5ec09e204820cb581317dd0fff8748c3ff217f90b9e830642af231390a9c710262fba1fff062e85c8c3ce60c630a899a78b501308330b9e85c8c2b860c62d804c76243aaa08d30fff87a542f32dad175f8823cc3ee6152b0b9587aac3bb6c8d10622bc34417961ef304b582f542c2a1e1505a4820cc3e5217230f027afc63aaa15cb0b358256df5a21538d9f8c334c3ffe08b305e187ccc18c683f184498788c3ae5bdf18fe287ffd1be2152d3d9785874b6fd8df1cf78a97c43ffeb9f104968777cb425a5f18fffa67c43bbe092d5cf8decbdb3e3161d2ebf667c7a3e2161d2dbf878b4f906db710a8e8ed7ba3e31fff3d97878b4125a15af5b18a44443f92161d7b9867bc63fba0cd30f96ae3c43ec608e30671af9c5a5e217b97d788223c2a3ade40fd78eaac534e2172905c48e984d886087b0be485cec2b4eba70e978c21bc3b721fe94888b43c43ede1695046889a043f761d3b062383414173215391e968572c3b9608f3057987f2c3bb61e2b6c786e3c72ee23a60ec78c755411a61fe948889edfc2b721595308d820cba1e31d55040ab0344f6fda0f185aa874d42c6a0b6504b28239586e2170f0ffb8203c3c1e088f6db8832b52ee3161d3e4179dc62e820b10d3b8c30043fba0af9047c8308da7a1db718ec6832b596e223d905fb72dc63ffe1fe9488889a04121e092d2eef9542cebbdc3718fff9ecbd3e021e2d0496854b5ea02b7b15cb88597c3bbe917111ec876e4130e15870e9d822ec2c3a5282dcb8fa5c42c3e171f44b87a5c7bce21fef0f77a25c77ce20bb90edc9a76522e31fbb063d874ec11760a670513a14c37ce3bb3104c3779c75562d6710edc8261c3a761fbb13408c765f061d6718ec485ee534e217890eb882fb414bae100dd38c25d42c3acd20cd38c76243aaa0b4905588305518e2a071050c85864722a0b391f6c8572c3b961595047982bcc5076160b05a59a9b318e31d5504698992c2ac21f730b79823cc3de60a0b0ea5859ac2fb60b11049482f542b3a5f7ec438c755411a6099545e882f5412ba432ed038c75542e721dcb05e585f2c15e61ef304f985aac12d6084b3fdc875136f63f931625885ee50f62165f0eef9bccb0f631fdd75d8ae6c43fde1eef45d87aec63fba161f0b8fa2ec63d22eed1596882be42d860cfd05c487f74f10a6c4339c299a0dfda217c91860831f413da1fbb0fa8857d4fc261d3b04468788c3e4e1e4d04166e6c618021fdd3c42aaac5a3621db505da87c343ca6088ce8d8c762417126c430be485ca43ea2a2b105a4820c415621fbb0e9d854ec1a0e0a674d58827b54d62a3d1132569ac61112eed1042585fa413e6dab18be585ce3356344830f48bf4c355630a4b0f25823cc3de615cb0b798b1dc4c965882d158c76243aaa17995b8083054142a0b4922648792c11e61ef30ae585bcc4c960b38ca58d85e43e0a16a30eec712c618021fdd6a98a22c43b6a0bb50b2f9e2142c3a1f0cc458e82c42c3af5315b18821bda26215aed058ffcc410dea5310ad77fcc63aaa16155b8085875ea621fe943988777dee63156f3e41830c410620c910ba887544e4858731bc42a6cc576631d3b0fdd89a033663153b06838299c89061f6f7e98b0b443fc20b996110854e44c9629ef0ae57f4c618021fdd0f5e87dbd85a21dd905d0825d49b5df5318ff7b44c413ddd5318b0f85c7c3c3ea531bc429ce150a6330c112597e4c6171217490fe4858753062c3d148988587c2e3e1e1f6898df20c4d0191318b48830c43f760c7b0e9d822ec2a760a670513bd8c56c6209af04379120bec631eef4e186d8c610021d55040a87fa52222b2317ee8b08842b961dcb7618823cc15e6090b0b058c9442ca1b2319325855843ee616f3047987bcc1416162b06158344478599c318ff79120bd8631d890ae585f2c11e609f3052587d2c10960b4945e8875c419ba1f08fc18c26bc3dde911104b7660c7ffa2753f0fee821ec18f6173b045d8241c144e1e990aa187bf42d19803184ca9edfbffa30a91060087f7418621fbb043d831ec3a76173b045d8299c120e17870ad38289c739a0cfd0acc82e043f820c210b469884461818bd18eaa826543ae209a8e9e8c566418fa0c21208968f46694e1f72e1e8c2a444ea20c30fee8c2ce42e721fe93ffe6774618021fdd0aa0827a42bd21de905f4854dc149e094f0fa782b3c139e15cf0ec082104157a15bd0b0eb274616aa1fff7da8a874418d21f696568857db43a39ad10afbabb45e5a1fed18f968f7637da31fff0a96a59045d4deed1d968ab0435da31fff0496a1b445b5a0a4b0f258552c11e61ef30ef99959b0da36e3f2e1f7eb4617aa1e156e6876b462f32d4d0cd68c75543ffe1e696568decbc125af2d1c2908753b65a30b8905c39d9b43a761f511fe770b4616aa0b857a688a74463b1dcd18fff830643cf23fad063173346167262bf04027d346171216fb19e8753461496164b0f25823cc15e61ef30ae5826ac2de608ab0622bc34351a31d952533723462e561eab2b897c34610020b391b3782894f222092138d7703462cd61e6b04b5823cc15e61ef30fb987f2c2e561e2b0b5582f2d4aa1d75185c482d5419a616fb0ff3903c42f91fb518eaa82d5534a20c690f3487b542baa2dad0afb8292c2c961e4b04a58239411e60af30f79827cc2b96162b05558786c2de608ab060d828ac155ab1514928a954610021fe90a9c8febc2e721e810fa085d04defe0979052285e642b71b15185aa87ffc3d1e1f8522c4878b4125a1edd056e8753c12eae1110f489730c9e6217d50618833d43f7627510e9d87d4416ba176d0403855c410d19a518eaa82d551c2215f70fb48239544a217a54928c2e3c1426)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a553f36689a63b121d5505eaa31a530d20caf34ff824542f3221271100631a63aaa08d3066987ffc17aa9869045987accd3fe1f33063187e7507e198698ec48234c106615150bc4a0d23e0d3aba97fd4b41a618020b5527bf878d4170ab9a90ab77fea63aaaefa905ea85a55cf51efa98ec48755411a61e150b0a820cc1692095d698079ea63b121d55046987654172a0b49041985675c392b3f0d5d4c2d542c8a93a90f0f93dfc3c6ac5a8c9d4ef6a416aa4f7f0f1a82e158b52156eded4c76243aaa08d35b8087a543c2a16151bc5ac4036b530b55052f8ef7456cea5a98f1abe6a38b53cbc96cd493be3f3530c015cd4c58753351d9a98648826633353097574d4f2f243e1a0c911177626a63b121d55046987ffc163a171d0fe987b5c2aee0b4f0f2f87f7c125e1e856d5487a0c61821e67045d827ed0d520d0f5354c54747d9e3b5ec354c755410ca0bed7c9476aa63aaa1fff5c54b22a43c5a092d0b6faf2a41a1e1e696154827b50651c2a9fc94827746b9a2c2cde54c300416aa151d0fb4bc8a564527c832277bf8242d22082704c4876c417a21d3b0b508e63b71531d55043285e941a1e59e30af7722a63aaa90a90634879a4d1fe0d0ec854c75545642171b0f8d8226c11e60af30f7987dcc3f96172b0b4d9261c3c5616ab05e58b0b41a1e151d256c857bc2f4a9b292fe1876bb36531d55040aa9543565317435e949c3db1653161d7994e5e249ef1b32990f39ddfc106593298eaa87ffc150a16850f9760ca72f127f86fe94cef74fe7dbd2985c48334c3e3a0c9d054e93eeb9a531fdd6b24831f416a216670b9dbfc23ca531fdd0fff8568c863e0c7cfc94c75543cd2ebc910e682773d253169b04cd8566c3b3608f30f79827cc3be615cb0b1582aac18560cab0af9a9543bc531fff05969104bdc53a2090b9e6b8a62d36099b0ecd823cc3de61df30b858792c2be67d88e314d878dce12278afd14c572c2f9608f304f98212dc451aa298400824a5cee20888f914d06bd64530a8d1120bb9232453cd813917788a64c96abc97c248222304531fff0e91821641409dc298fff830642b861d78d614c2d543aca5e98c614c5f743ab61ef305e587b6c2e720b390bc982e4c2efa1e031c5f760a70052adc8cc14c2e2c3f160c4b047987bcc3be6169b0eed8756d3791e0298fb9823cc12b6f7c8c014c2005d7921ef30ead85f6d8f92f7c955e48992cc471f7c98fb9857cc11e61df30b6d8766d5a91c7c985c58312c11e61df30b4da6f262bb6ad48f5e4c5bccc825abc986308b0f397930c0105c482f443ea20b510be4875042f3a2d16e1e4c7ffc10b21d231166bafc3bb931e950bcc826e599a1adc98ec48755416920a5d04eea9725ee9217956e64697263aaa08d305eaac40413661ef37ec487b6cc635a9c98468a52c3939315cb0be5823cc13e6169b0eeda4d23c3931f9d04ee687263fba08a505528320c2bb1bec99dbf87d4416a23a7539339c0039d930b550fdd85dec4d021d3504c465b26a1be0b54f364c2d543f0afed0e364e4445601186c98eaa857543baa90c916d666b263fba0b1904c8832e43df20b5929386cb2617120b5519db9e90bc59358d9387b68b262d6a0b5f046faf323f9931723326d6f3263d0652feee64c76243aaa17dd046987ffc14ba09dd0559826cc2d66179305ea85b6c3db61d950454823cc3de61feb0b0d8316c3ab60aad06318ab443ed990c985258792c2a9608f30f79877cc12b616db04cd820ed5a91af498b35825ad7692156afba4c76243aaa17890bca87aa5fb1209dce3a4c5c6c11360c9b5da4c23cc3de609f30b4d8776c3db60b5b56a47cd2619a61f336ba88b7bb269309db56a478d2616aa8a89066970d26c2ce1ffec1a4c20043ffe172310f39936c16420a50d6a4c5f7411a61fff2419892842f26b94904198784c3f66173d0abe8318b729317dd046987ffc3dc60cb30b9e8200c18c5f1498eaa82f542ff21578c8a4c25d4103a5f30d0a4c221c150e1d3b045d854ec2df60c7b77c47b9263fba15f50efa831f5ac92234d05337592618021fdd0eba855d45ca1c6498eaa8234c3ee21f0905c5823cc2e561eab0eed83114106615950e898789324930b5505139e21411761769063d9d4fb789308270f13874ec3d76153b053387a1cea25f44984008762413361d9b0f79877cc3c9615f374247e12610021d890fb98292dd093a2210f406a12618f64f7ee424d1cbc16a9884985aa974fd2a11b04984138789c3a761ebb0a9d8299dff118049c01887553ff131e8719176fe263aaa08c5327383313df133bdd27bf6be26b292090ee7c4c209c3c4e1d3b0f5d854ecca5d978984138589c3a760abb0ff382f9c7ba2b300edc4c234c3ffe2baf0ed18770c4e4e08330b2e95863a7130b550ecb8325c3ed2084522eb88403fb1308d30ece820cc7dbe151af6c4c300416aa1fdd04f4857a43bd20997059b8233c3d1ec2890ac76162618021fdd04f4857a43bd208cf0f478563c3a9e08d142106c6262fba1fff1c578d5dc11e6173d04ad991d3fd131d5505aa879a45b5a1e370f258552c11ca1ef30ef98266c107664231b1d980db8d130c0105aa87f74176a17b504d7825bc2cbe1585478462a263e66089538976ca2610021d890b18878c42e121636e144c22e5051308870643874ec2e76f4d10bc387c54eef9cc89860082e2416aa15e10ef082f842fae1797042b877443f76087b0e9d85cec188e0a670bc38f5846b6e1fd50b1a834143e7208f8d044c20041182174104bc7fc263ffe15a3045385b9caf71ef098bd885e74a6adcf098ba1832331e1308d10f96bfc05fda1d7098b1789e2cc3c5e709a09787ffb4e1316b7040a9bdfb0e130b554184ae424b87ddb098456b9c0461820a670f338559c3a7608bb0f5d87eec13f616bb1dee96cbb06130b550518854dc176e0c770ebb87ddc15ee08e53a807d42617121f170464970fb2a130c970b1b878dc2bee1e0f2dbf7e4262b9e64fcdc84c2da4dc7dd9098eaa9031c3ffde90985aa85f743ffe1f8505c282abc14de) (ReplayFast.packedGroup 6 0xf0b9949babe23617308010eaa85f7419d20ae9054b824dc109e1e01058085a3d36729739043285e9413ee1d8f0a8eb99632e73fb396b1c87a0c16aa1f8523a77ece6171209f70a8eb136336731d550f34825a42baa2dad0525823cc101615cb100778ce610021d550bee85ee5cc720ce9057485ba43dd20a97049b8213c147ad9390b34825a43daa2dad0525823cc1416162b310c764e63aaaae3904fb85475ccb21d8f0bd2820543ffe70c50f41854e47fc21dcb05e182bcc2d5608db04f18e37b5c731d55043285875e6521e836b1cc2fb52c73400d0a9c798e63aaac9995a6c879a5947209570edb87c7c441e212d24c3728e62c3a08015c1c82a0461a6f459472cbcca461820a6704b3874ec15761e070aa38269c13ce09470f538284cfcdab9d90b5682fb417ba169d04ba856b3707308010ec48755416aa1fff63ec8320415c216e10f70827856ab2f7196e1487e5c170a58a70f418c30414ce1e670e9d822ec3f7609fb1deea5b2415ae777f58c471f67f7b287d9f9609ecbbf7b391d90b77bcca461820a670f338259c3a7608bb055d8781c2a8e09a704f38305c128e1ea706698284cfcdab9d90b5682fb412ea15ad0bd685a74173a08b10f998eabc11261f71050f6e76618020b5513c785a4c2e2a16450ae2877143f822a20e8ecc578db21191d98eaa820543fd2a2c905f6bfb663aaa08d30fff96fad75b2171b064d82a6c11e609f30ef98776c16b61d6b0f3182f54178649e2dd6cc755411a61fff200696fac17ba1ddd0a9c93524d7d60c730479820cc2c56166b0a8d8256c3fb60bd50f31827cc3ff2434905158f0b369b3b8597c6c8583dc9b3151d526cc2e2589b344e53862613663d0670c4fc6ce1165e8b2b559446c858dce3d2e659472c62367feb2161d706c8225dccb20c56f06ccb6b5ed32316b672c95c0bfeb31d55040a87fa55ab22dad0b0e87ffddcb295590f4187e0c585a169b0f4d8266c2b3608f3057987bcc13e6166b0fad830ac2fb60cab6c788291471be16e3389e82d5411a61f53045a93cbc541e0ab304f16b56610021d89057087b8412f1b5598b15b51643c55955985aaaa965dcb21e83161685a6c1336159b047987bcc13e6162b0b35830ac2fb60cab6c7882914defe38df045885b8c711e1589065a9b663dcb3316b227eb39664f168848c72cc20043b121d550b18824c54e11e659a56c9b9d461820a670f33874ec1176177b04fd96b6354b308010ec48755418d21ed516d6858c412626f7f0b5b9a564dcea30c105338799c3a7608bb0bbd827edf531f459855585aada8b308f3057985a6c3bb6155b15a9611663c964a2714d66e16610021d890eaa8234c3ffe0ae50b7287b9413ca09570edb87c7c10920c0f0a8ea0e6418d209693b3a8cc3419de15fd0ff4a6e64585a169b04798282c2c560aab0abc825e4defe17c314c866e662fba1fff1ff08570c195a44ef0b9e856242d3608b1047982aacdefd839985aa87ffc441e166b0f35855ac11e60af304f985a6c3c560b5b16169c0cd411216631d20b78a444620cad3e4187da5d2122dd8e4ccc75542baaf1998432876942f4aa6995b4cb7a659d32081f06079bcdc19ddde99a4f48225c2cae7975062b73a6615a2d9f17b4cc7a0d1651b6998b1b85adc136e71e93cba69a662c1e16ef379b8287bf53316370b5b9c7a558519a998400876243aaa0b550fff878b4125a152d0596be46411020c81057085b843dc20949056bae0643d0630c105338799c2ace73850e9d822ec3d761f350fc282e142ef609fb0b5d82e5c3f2ee099043285e9493d2089756148315bc1331d557b8c879a43daa49e9044bab0a4cc8a0c570b2b87fa42f323938fb8cc755411a61fff558c85a6c3d36099b047982bcc3de6162b0e9585f6d6651ab198eaa8234c3ffe2c2d568c85d54172a9d1905e18570c106648c105ed892a504519d1985bc89f85d1d1ad198beeb0f242e7adc290b15878ac11e60af30eed879ac2ab6cae8fc8ce60657031b9198b35825ac11e61ef30b4d8b0b5d79189198b4682a342aeaee48e88cc75542fba0bd51f6c859ac3cd6096b0ab58216411e60af30f79827cc2d361e2b05e582d6ddc5196198469820cc3bb617db047987bcc2b96162b04ad8266d4412c2197474628663ffe1d23042ca04243c09921985aa822d4196a3a60e10cc755411a61f550eca82e54106648c10eed82f6c10b208f305798572c1a161d2b0a9c82ce418f262bf41146e0662c3a978912596606610021d5505aa85f743d06154318608299c2cce1e6704b38559c3a76173b045d82aec3d761fbb0bbd82fec3c0e154704138279c3a2e09fb060b8251c2d763dd142f4833a415d216e904278553ce70a3bdd7e9482e142d1e098f76f4854e4eb0a1da504fb85e3c2a3a6644f6f4c234c3ffe15cb0ee5823cc15e6152b0eed878acf3d2fcc90419617a63b121d5505aa8234d4d52b5a9437482b942dca09e50edb821242d3e0c0f39c2bf4a43cd2086505c282abc441e3ed90537859ac12d60859047987bcc44621f7305e58206458ed86e9860082d5545d21e7714f39ce143c6ab9a8e574c75542fba08d30fff82f5587921e15540468ba616aa84e904879ce1477baa5a8ee74c234c1496164b0f258552c11e60af30f79877cc12b6093b04cd820edd81184e98eaa879a410cae96905f6b23a3d1d31fff56048318b91d31d55046987ffdd7921ef30f058792c2e96092b04b58756c2fb6cd694bb4820543fd2be9105ca820cc1786f149063165da610021d890eaa8234d86d20bd50eca82e541692083305588567554520929042582c4413e615610560b6ac386d31d890eaa8234c142a0c15041982d2412bad100e6b4cef75a0d18d698eaa8265534e1b5698eaa8234c102a1fe91b8782f54f3d20979041990d242ce609dcf4b4cef75fa520bed75e487bcc16161e4b061582cac3f56096b044d8756c2fb6b66904f7822bd2d920c6f7fd4af6a411ddb6698eaa82d5411a60cd37834856bc137296c939c287cbc106aa2690f4a82e54195e08330b0e822cc1426)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e270e9d85cec11760abb0f5d85bec1a0e1fe70483831ec17ce1e871dee8f744759a16b90fa992c64195a42850418876642ea215a90bd485b143fc666a905ec7731616aada8534f487da4191a082705138589c3a7608bb055d85bec18f60cfb04c485624195a2140cc62c2e2419a688c50f8e981eb118b1d8d71647c3163fba0cd30fb18238da509e0c584f38779c3a7608bb0a9d85bed5091df45860082e242c820bc90beb828dc8d0a8b28dba2c5475a711d745d3a2a62e4101afb44d3a2c2034f65ecb457da2c765c2e5e162f0e9787cdc2a5edb04e5a2c2e24881afb0551a282324192e151d2e1f68d17068a87050f0760d161712ed450fa4878dc2a3a469ef6a2e1c14161ed9f0e6a2c2e2416ae1fb7054f82e7c18be0cc968a2830bd24520a0f0a8e9267c585a5fc304cd85abc3de630d3422ca8503a28b0b550fb285d0c2c3a8e44e0a2c75556092777967c4af1242cde0c1f0b5799dfc15dd8e458eaa82d549ef208270b138789d60921d3b055d87aec2cde153b053382f9c3d0e8245057782114eef27805060f85abc3d2a70ff3dbf6091616aa0a1312b6af123b88b0997059b8593c119e0acf4a2285874e65db4458ba185475fe81944585aa82a3d245215f70fb48264d3ba21e830a8ea62e543a1a8458600875543fba1fff064282a142d0a1e8573c2827a42bd21de904cb82cdc2c9eef8584678563c151e1e8f4bc282d543eca08b8cbc2e0a2416a9e785860087f75a70a1db505da8335c2cee0a9f75c2c757c2c5e09af0ba1832b4b90a088ce9c2c2e2416aa0cd34f42a66142bca17e50fdb82e7c18be0c2f0b57859bc3ecaf585860085d0c6bae7e9b174787544110e1d3b0a9d8750416322530ccc2e6a1416aa1f650ba1b7a15a30a08f7287b74617565217af05b78815c77ba0cad11eca8524f51dde858befaf4a33d0b0c0105c482d542bc21de10beb828dc3b2e08570bcbb3224166a17431adb832b42fa1da858b87aaca3350b172f0e9787cdc2a5ea704c542c5f7cef72bd28d942c5b8d7f11d28585aa82395490a172f0a8e85d0c16a64dd56e42c279c2fce1d3b0f5d854ec2df60afb0ac4826241802245f05c4692172e0a1fff4382854743d062c2d0f1c8760c3f060b5326ea85a6c133609e70bf3823cc3de61d3b0f5d85c6c3c96153b0b7d82bed4c12ac29332296e9c3fde87f90b8f65c1712827032f382eaca54e0b080d6382c264db60987058b0ea1c23f60bc7b914b59975bb60b0b557bbc826943a6a0b350b1a82d9411ca09655e0264c1610021d550bee87ffc2d0208e9067482ba43d2e09370e9b8313c3c9e174f066787b3d4a0a1e85488269417a20aa90506478264cb61a0b550472857b5e8f1a9058bec82fb413ee56050ba198d13a20be1054882eaca4191de1058eaa87ffc2fb21e855b02878b4125a1d2d0aa782d541326f9790e9aa60136c0b1d554502827ddb40a09a50ed285e942f1e6f370ec7768163ffe963904218e96c1886f778c502c75543ffe9f010432a58e43d06084305aabe5e43a6a4784de02c75543ffee8050687877dc3fee228f04078303c2c6e160f044b87a15880b0ad150788b0b50ff25a1305fb660162c3a9578f402c76243aaa08d30fffb7fe567f20b1d0b8e87b5c2aee1e5f0fef824bc3d0ac2a8effcc75543ffe09570edb87c7c2f3e082f0f42ae464441d97f98fff878b4125a95790f1761fe62d36099b047987bcc2c56166b061585f6db1e18bf9e1b887a0c8ff1b3f98eaa87ffd8bf21757043b87d7c145e16ef0f4287ffc2c3af5f90f16824b52af20a5efafcc7555799256830f57820543fd2fed8e2fcc2b443aaa1fff487c87a15b1f2c1f9797c858743ffe58a70f41832b52af20ad704969aa3b83f308010ec487ffc3c6215315944858741716178b0fc5823cc15e61ef30b0d85a6c18b61ddb0b558226c3ab62c2d472cafc04116e092d6d84879dbe5f31fff4914824b586e2e2f98fff8760c585a169b0f4d8566c3b3608f30579827cc3be60b8b04758786c143615f355e487bd4155a264b2c7fbd1241111d8f98feb858743ffe58a70656a55e43d0615df049692c5321f315970b9b82cbd1ef2161d4fbc9c8bc3d0658a6cfbcc7ffc125a47f933a7878bb1ef34e0f7d047dde71352f97905178323c2b2e1737041782cbc2c3a9378ddbcc20043b121d550fb98292c3e961e8105a485dc410a2a8d0c9bcc755586f21e695ebc70de71af2dd7928e1be8237af3a4d90efb775e749b21df705f69c8bc3d06f328c6bcc7ffc3c5a092d6f3c878bb2af3924932899ce148905c57984f3963bc17cdf9798eaa85f7411a61fff0f42bd1e42a7a1d3d0eb182d8c2fa61fd7067ba69e43c5a092d0aef85875bcf37c83060082d5412eab8193c818c304d5d23bdd05338559c3c6a1d3b0f5d82fec104e16bb74d4669e62c3aac79258a87a0cee8aa4d90f87b9c042bbe265b0b8d8226c11e61ef30fb987e2c17da604571146b1e63aaa1e69526c87c3be8f31d554d4cb8ce56172c0790f34be1e5c9b20c0efc3cc587530f2a4d9044b661e790f21eaf2fe18583b90f39079683c8b6b4d44e8608e83ce0c242c6d9079b8e190e9cbf8608b6e03cf62e5e972dfb967dc822dbbf73efb967dc82e5bdf738fb90f57b3ee62c3a51c2c7dce1f641712f2b936088587589b2dbb905fb71ee78c52ae2916167eee6526e7d2f4e0476ee618021d8905aa8234c3ffe086d455c87a0c2c8630c128f18299c3cce156713c5874ec11761ebb0fb9833cc2de615f33e97825d4104e1d270b0b8305c2d7608f3057987bcc3be6090f3798b8d2412b60c3b063585f6c3b36172d0efa85ecc2cc61e6361a48750410661e230b6185fdc13221eb30b598bd9c707e1e550fa682d342bba77d10bce82f343b9a1ea90bf4913843f8a1f94c55ce5e25d171f2b985aab32e417eed9f10fc28b0b42d36099b047987bcc2e361e4b0bedb9824ad05ccb98a8ea1365b3e1f4b984ab876dc3e3e0aaf1107859ac11e64987060787874bf85d8b9f8cc875533173894116167a2e7e17251e313c59f4bd5f11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dad0bd6987e4df06169d0b71baf25f2521ef3062e829743c161e4b0ba5829ac12d617db0b1d820cc169209156c8482f552ed29a710fca6be57f5cab818e7cac2e2416aa0cd37d72bdde43e3a089d054e830cc2c661edf3e41a4e543f0a0b8555cad81edf5ca16430aa1b94a41a1acd28c9cac3005f5ca607b0b218550c61820a670b338559c3a76173b0f5d8749c114e16bb7cca87a441922e5290ea083434db5df995fd7285f443a9a0b516b247a65618027f89224272657f5ca1d1d05bba26a3632ba19540ca74657f5ca0a7704afbdde3432b0a970427a4c13032b9a9505c48755419a61fff7d72bdde43e3a09d70ebb8267c1592152f5e0a87a15f529c695840a822c54229fa9585879827c3d06607acd4ac2e25f5ca0a310ee485c5c3a6e17b705bbaf0545e3e2476d14ac2e242fb2bc950ae4b2053792bf71506728555c176e0c4f064f8567da92abc155b8a7525616aa1fff7d72878b4125a1e9f0ba1821148532b22905079dde59f12b0495e2482fb494720c1f4994859bc15dec1450b35825ac11e61ef30fc588abc156216b15dbc7dc57f5caab28db8ac755416aa1fff05ab87edc153e0c5f050782395a02a09ed458a87a0de62a637ec58ac76354629f315864282a142d0a1e85480a830bb462b42990eaa87ffc3d0afe150eaa82d55f5ca637f065687da4bf8644ef1616856242d5e169b04cd8566c1162b5597a2c8585411e61ef304f9859ac185617db0655a845418e20aeed08ac75542f4ad8f17e0a7f8563b121d5505aabeb94c6fe0cad0fb497f0c89de2c2d0ac485abc2d36159b0458bd16508b208f304f982d242cd60cab590a831c42f4a0aeed90ac755418e20a5d05778ca5c142a80497e0ac2914defdbc158eaa87ffc2c12a4150f42ad0542c9e0c9f740a6d0570fb216b504a782fb5e3c9a415fd7282035702a0c9f59b26e057502a164f05f6b4053d02b0bed66a26a05617daf014e40ac2e25f5ca6c4ef80af9f95508adc44e80aea1159a89901585c48334df5ca15e50bf28593c153e16af7ac2859bbdfcb0b550fee8334c11c60a370fb285d0c436d97e5854ba4c13cfcb8be5067085c5c3eae09d7041bbeb9557caab290acb6af962fb2fae5638262f9610021d890eaa87ffd43ca17d90f42af295e3cab9e50f18854c42c6e0865594482e2c3f1608f30f798586c2d360c5b0eed8226c3ab62c2d5f806e797f5ca922904c98325c111e1e370587b6c13e3cbfae5046b829dc12be08df738268797508abca56f728765cc1eedf44ef72e6a142e868a857d72943db9dcb1d550f3487754112e1e0f04fb8303c1a1e15f75bb261b962e9ecf64fd72c7f7419a60bbd0bde874cc166617d70fbb823dc16be0bdf0b1f82e243aaa0b550fffabd94190a0a850b4287a1416de17af0e9787d942e86205754728221c190e0a870e9d85cec11760c470bc3831edbec9a8e5860082e2462da16b90eac8ce1c3a82153b059d874ec2e760b870523b7d97deca20a159647bd9615225ec2d7b2c7635ea01cf658f67a94131ecb1ef322137dd9614260970dbb2c755418d20a690b34879a419aa1ed549b28235c14ee0c9f04af82d7c11be160f69b2acd9756520a2ee9b2c5f65d749936585c482d5419a6f3a50becb459564ca1de50bf282edc5b5a0a4b0f258552d08b208f30f79877cc2d5e095b04cd820ec3f0a2c2d1b1d8ba9d86921e9f0f11859bc11a27422e8b2c2e2416aa0cd30fff87c74153a1d7716d68292c3c96154b422c823cc3de61df305d78256c1336083b0fc28b0b46c761e6361a487b7c2d861d6f0f9687a442e9a531134ec6c997d8ca0a37057b87bdc111e2dad0f2587bcc13362c2d4304a1e93d8cb0c0105c482d543ffefba516d68292c3c96154b422c823cc3de61df304ad8266c10762c2d1b1da18245d4e1e6361a48788c2d86670773d2857843bc20be1042b85b5c2f2e158518ec87eec10f61d3b0b9d8311c2f0e36baf3d2ffa250f4a161d38e161e96123a43a6fdd2c28c43e2e1f770b1bbae9616aa0993047282035f2f1f3a5d1d282edc3aee1f77387b85cdb474b0b5516d68292c2c961e4b0aa5823cc15e61ef30ef98256c1276099b041da469416ae1fb705cf8317c185e0a0f0bb282115934a1e83214c726966c7629ad0f4f85abcac26e6c8c8d2f06942fbeab290a9770696101a82a5060082e2416aa09930472a1a95754a1d310598823dc3e6e0c890ba1821142a3a4344c352c5cbc2e867e18dd52e6a942faeb744cd52f8a950c12db890f4185475254a1d2f64248277b254b70f77bbc78a96ce0e161d559490e9b054b170f387b877db794b0c010eaa82d543fba16b50eda82ed42f6a1fb5066b831dc2cee0a9f0eaf85d7c15be0b810620832f4137aed250634879a43daa15d516d68783c14961e4b0aa5823cc3de61df305558256c1336083b5192858bc2eca69e90ba1b3c24a4b208270b138789c3a760abb0f5d87f9c19f60be70f438f7442b121f531d66822c42dc66fb8d192c7ffd08b22c2d0b31b0d246c761e2363447b4975b8a09ed5c1285f6417da1e0f0ec6aa895f772165f0b96b04943d062c2d1e6b85c342d363fd30413823cc3a76170b0b8d87c9c3da21d912f6c7049617121fff6b8487dcc62d61f0d0479826bc104e0c2704ad874ec2e7616630b7d87c9c2ff61e231f6785f34105a7ff50fd485f23544b1d5505aa832b417da1e0f047287da4bb861f0d4424bd1642c4e1e83161682aec50d658a70acd8b23c17ce08b1045a827cc3dde1f530655820543fd2b284dc12c2d542c5eedc50b0485d9417120b550669b3c242e86082706138289c2c4e1e27392c874ec2e7608bb055d87aec3c8a16fb06838311c3fce09070ee3833ec17ce1e871f678f7441312ef090ba987d4c2f9217e30f78876a42b521f331c16825cc3b3217850b5c82ad417b21f790f827b71617da1e0ed6e2c264c16aad7450bec87d942e860b5542e29ecbc108adcc4c2e2c300416aa1fdd0f41a63143b6a0bb50eaf85d7c15be0b810620832f4137a08450b0e82e24191a082706138289c2c4e) (ReplayFast.packedGroup 6 0xf50d4686c223d76a9f50dea8682bdd76a9d50d8b0e87f7419a6bb550fb18238c10de1f6f58ba825d4b706168d0f41be55556a9f10d8fee9990c19a5d10d8ec4a043411a5e10d8ec48234ddc1a810d858e85c742aee0d0f05f6b0aa3dc1b1fdd0669b5fd5efeabb550fb18238c19c60ae3057b8223c2c3a9a0d0f41b831416a59a0d860082d5412ea5b8375e487bcc3c161e4b0ba5830ac1256096b058d8226c2fb6980d0437a6d543fde65131d30b831524921f0d043d8754c3bea173b0a9a875043a8e1e710ee26603618021d550bdc9944c74c292490f86821ec3beadab50b9d875042b4e0b413108856b4162208b10f3885a7475561feefbfac303c17dadff8ebfaf1fd43f3e0c0f5afab7fe38febdbf5057ba83c43d0654ceedfac587502e99bf584008762416aafae504408320415c216e10f70825242a921fd7041bbdc542b2e85f56afaaed542c6a0b6504b2af0156beb09ed40ba757d616aa1f8505c282e5dee321f96c2fac2d54166abb54dcfac755536aa161555aa82f542b72f0b4c4fac2d542c121f690472a87d412c6bb54d0fafddd43fba0cd35c7a8547576aa1f63047182bdc3d9e1f9f046f98ebd62ea86f50f4185d0d35ea172ec37ac3005f6ea0a8d0eba88bbb35eb0b557d72a73d43f760c7b0e9d822ec2df608fb0ef399914bd321d530b8f87fbc116abdf0ce7af9b25243296c904378754c3ede09e70bf3b1b243a761ebb0b8f85bec15f66644dc7ac20fd76a9d8f58eaa82d5414d216690f34b43d4107e87750687743d741ea1f9f63ba8303b41eb161d73ba8264d5eea09f7044ba0a95e6ea9374d7bac2d5411cab7757bbac20dd76a9b77584baa4dd43d06fb74f3bac258d4eeb1f0f63bac2d550eeb099341ba7edd616aa1fdd06698239576aa168d0fb18238d62e9f3758ec4858dc2c1e6986c9bac2d55faea0af70b1ba0dd611cabb54febac762416920a4b04798572d6aea268f46bae0a950d4abb54dabac20042fba17d942ba833a415d21538c2bac7ffd6eca1d2d4cba765d71432ee28ccbae05d43fba0cd30fb18238c19c6ee40d8bac2d542c4e9249055d822d417ce1d52c0bac2d55f5caf4790e9aa55e33ceb0c010eaa82d543fba1fff0b5a876d4176a17b50fda87d5c18ee1e4f044f8557c19be0adf05c083104197a09bd4fda879a419aa1ed50aea877545b5a1e0f5e528292c3c96094b0f16824b42dba1edd047987bcc13e6165f43648572c2c560aab04ad87d6c187616f304558266c1456151d0f869770d2492084505c2858bc12de2c2d4d94b73a54412d1d8cfdac2d543ffefae5736abb4943c5a092d0a96874b42cbe95b50f0787da4132608e50a8e87c34bb861627492482aec108a0b85067d858bc12de098966dab76d43d06fae56b20776d78d92161f0f78be554f145cdb58eaa876942f4a161f0f789e28b2b6b1d5505aa85825736a086574da858bb736b0b5504c9a26d5d36b17430422a4924111989b5fd72858bdc36a1e830b0eb5903c36b161d05f6baf243de61e4b044d8756df16ab8b56d5a87f25ad6aacb56c5a87c9bad6b86b50e9d879ec3a4e09a7725a61ad6100e1f270ff3b2ad3b56b1d8905a48297416e2e100e55ac2e243ffefae50be487d443f9a082d05d48788de6920c630bf185b0c2b5ae8b50aa66b2d61712169d0bce827742f921f9d0fa887f33c96b1d4d0ad6876b42d22f764fc5acef75716b16fb6c5ac74ec104e6f30f45ac769c11761726e45ac2d5411caae54f85ac76242fba08d30fffbbe054e6a1f9505398317418c609dd0ae1830a48692173d04bc85964103266c0eb9ac572c11e61f737d1469cd62fba08d30fffb74d414b2c6490b9e82b4c3d8608a33f0962cd62fba08d30fffb74d58c921799052c82b4c1146173d05be8318bba6b08010eaaaaac4f10615cb0ee582f2c2f9608f3057987bcc13e61f730fe587aac3bb61e2b04b58212db1e29a7146b4875c417aa0d090b58825143d020c590512604d610021fed75e4a60a51852c9c90f79822243e120b390b9c85f6c2d821f217be487a038c6b0c010fee8550411d209e90af4877a42d2e09970a9b82cdc149e094f04678573d53aa0a8f4bea8264c3ffefae54ee887a0c585a169b04cd8566c11e61ef304f9858ac1556166b061585f6c1956c83504968753c2c3a8520e41ac755416aafae56e22af05413da15f70fb4aff542f4a2c8f05c76ff563aaa0b557d7287da5f2120cad04ba8b23c50d6c69505c765f5616aa09a50e9a82cd43faa16350fffbaf54165a8bd4f5eac2d5411cab4150afb62f563ffe1e2d0496854b43a9e0b556cea87a3d9baa9dd105b282594585a0b8f43fc87e3b9bab0b550fff8210d8baa15f70f3287e3d8d92fb20e2eac7fb52192c74957a4b60a3b3ab0b89776885d2587a1a9d5b07b82e2416aa1fff0422822e4110e0a870e9d822ec2df60c7b1deeadb543c5a092d04188753c3ea2753f0be46db56195abc155a22857dbcdab0c010eaa87f743ffe0c85054285a143d0ad2d504f4857a43bd20997059bbbe13a5ab0c0105c482d55d9aa094104e487bdc3e6e1f654e6ac58754529ecd5e66abdc54105dccd5cbf28300417120b55706a8590419c215e10ef087c5c146e1d97042b85e5cc1eecc890fb48325df5cabc150ba1878b4dd65e0d585aabeb941326ef550fb2918143b9e162f27077bd563fbab7550fde85cbdf6aaefe4dbaac30043fbac7550eda82ed5d709c755ddaaa1d57ee2a152efdaac27b55089bb55fd728203525499b55fcaa856e56ad1ab558ec4875543ffeebc90f798792c1256096b0ead85f6c2c76efa9688c87654172a961905a485674178615b33f09ba3a5e292169b060c823cc3eb615e2fcaac75543ffe08155f48ba4a4172a961905e1ba3a412b6155b0ead823cc15e61ef30fb987f2c2e561e2b0b5582f2d3651ae55860082e243aaa1fff0406b4655932ab1950f16824b42a5a0b2d67ca828c43a620b310f98877242e2e1d370bdb87cdc3d0aaf950eaabeb943d0630c10533874ec2ef609a7123b87a2410ca1d890eaa8234c12ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb550fee8334df5caec6d0672877942fca155705ab82edc3f6e0c4f0b278327c153e159f042f8317c4966161d62bc9f20c104e1d3b0a9d8311c14cee995065a87d4c2ea60a130409b8be415de0c7d75e482a4c19061ef3060fa19843c161e4b0ba5830ac1256096b0bed859bdb1e29768e076c7ffdd8da0ce50aab82edc189e0c9f0acf8217c1086988d58d66ddb616aaec6d050787da5f5caec6d05ab87edc2c9e0a9f062f85474f906e9953b89a2463e6dbec6d05ab8593c153e085f062fa735386db0c0105c48334dd8da1de50bf282d5c3f6e164f054f854ec188e1d410eac985e3cadb1d550fffbeb95d8da0ce50aab82d5c176e1fb706278593c153e159f042f8317c18d20a690f34825a419aa1ed50aea8b6b56eca0a0f05258592c3c961e2d0496823cc15e61ef30f4f854742b96162b04ad8342c3a56099b2fe19f20c2d5e96c90b37a89b4185e1743214c689b62fbaec6d0aab8313c193e085f1616b65d3d8db0c010eaa87f759b5a15410474827a42bd21de905f485a5c132e1537059b8293c129e1f4f04678273c2b9e1d81042082af42b7afa8d631a831a43cd22dad0afb8292c3c96154b047987bcc3be6095b04cd820ec74b6fae555d6878b43dba86c92574ad114151e2c2d64e86aeb616aa83ad054782115275a1e8351d664eb6535ac34976c468eb695d20cad7fa060eb616aa2c2d422cb0d246c761e8f0fc2a16239b5b0c0105c4a8cb42c820ce10af08778417c217e105e487c5c3d2e1d57046b8575c186e0a370bc0bea35a359b1ad9325a04d3a35b0b557756add95782a0c970472a7ab43d06fae5459467ab62a3af508f756c755416aa1fff7d72878b4125a16d743968325c3cd2aaad18608299c3a761fbb05e887cd42fa1aaad8eaaacab43b2e08656c566cab616aa1fdd7d72821143eca17d10fdd821ec18f620810e9d85cec11761f27053382c9c150e16b94256831f42bea1f030416612b63fba1575067e82d33b15b0b557d728765d5f2a1d35059a87f542c6a0b6504b287f4414ae1e570fdd821ec18f61d3b0b9d822ec1a0e0c4705338241c2f0e0a2754e4a9dc410ae91110bcb61cb616aa1fdd7d7287da42a3a0bd10fdd831ecfc861d3b045d857d414ce0a27168268cb63ffeb52d0fab859dc3c9e089f0aaf8757c19befa8d5e5282cb53ce9b52d8bee8234d745a153d0e9e8258c3ac60b6305e985f4c3fae0cf70b7b830fd4c5a0ad10eaab84b43cd2a774f096f04b5b51a15dee096c7ffc125a4b150f4187ffc6e9ef71505978210c16aafae56d82a69e413da1d3523fc698b63aaa1fff0f42bdc54165dba2d8eaa87ffd049a8a2d0f42a2a35f5198a2d8eaa87ffda69a1e2d0496854b43a5a0b2d4216a50b5169aec2d461682c3bd85b1d557a16878dd185b1e6962167d0b63aaac42d0f34a2333285b171704ebbaa3415adc42d84c9ae0b3085b1d370ba7bbe33705b0c0105c4a333414621d31059885cc43e621dc90bdb829dc3dee1e3704bbaff342fb2c814dfe6c75543e6e086566e68992c18c21f73067985bcc2be608f3057987bcc3be60a0b0ea5858ac2cd60d0b04658792c185617db0ecd8b0b42c3a0b55572a82d9412ca1eb70adbb63c534e288710b289be0d2ed1cdcd8b0e9be0c3b12fae504bab8be5d792dccd77c087bcc3c960c2b0495829ac12d60b1b044d8596c3ab617db6d5a85e25ae6a0b390b9c82e65166ab9f50bf4856dc196e86cd18608299c2cce1d3b0b9d8269c118e17ad0fc985a930d9b1fdd7d72a5e24b3f215f56166831f414ce1e670e9d822ec13ce1617060bb3c05c691c2cda4bc9e124174e0abb0bb37733616aa0b6504b287addba6a15b6c666e1335c99aea8d04af828fd8999e4cd8eef8297d899bf7155c6661336133eea8d0b4f6e337d19a1d77786682c3bd19bfae56d8282fb5119bea8d04877c3363aaaf7154ba6854bc3dbe08650b0e82d55f5caae553e4182cd416ca5a054b64b9b243bde1d6f488882ebb2e9b0b557d72a17d5b60abb5504f6826943a6a163505b28259517f297f8c5a6c747416eeea8d0b6f74d379dca080d6326b35343dae15770f2f8ac841a1ef715044da3d94125dcd4d8ec4a55341292089705f6b9f932a9b09936926be53410ee1f1f59267e5363aaad14d0edb8303dee2a082f24c38219411e6166b110774537cfcac14d057baf054111dc14dff2682fb42c6dfe4d85aabeb95782a0b0f4152aed55565285f504d2874d416ca09650ffbb1014101dc64d840085f75f5ca1681067482ba4152e09370e9b8213c169e86e4d926ef0542c1dd24d851885c5c2f6e0b775e0a878db049b0c0105c485825ef1a1d310598877242e2e1d370bdb82ddc3deefa8d05aabeb943ed2c04d0f16823942a3a0c890bbd833ec15f61d3b055d87aec14ce1fe70b1385f9cf13dc04d85aaadd94132608e50a8ea8a559169ef8d8fff824b4165ada8d0aa77de3616aa0cd30fff8264c11ca998d0499820dc15ee1ecf0fcf8237c107efa8d056887da5271a092d6d468777b271bb7657862827b5f31ad9f10f418b0b4d3f209e70bf3874ec3d76153b0b7d82becbd3266450ff785c7cafc287f925d37e6362e5e17436e429a7e3331b0b8905aa8334c3ffefae50fb4aed543a3a1f1d044e82a7413ae174f04cf830cc2c66fa8d43aa85f658d1a1e2d049687b7c2a3a7c834b6497f0d5729c68ddbb2854759169fa8d8eaa87755cda9da8d846687cb5d51b1d8d6c4682695e5198a8dfb8a824bbe51b1d5504c9a8a3410cadb0d5daa68a371aea1d550ed285e951a1a0b550fee8334c3ed2bb550a8e8238c15c6384d0b8f857c57d92cec9041a874ec3e8e0aa4ec46f63d55119988d8b798f6b5c051a88d85aa8264d13ea080d4dfaa7c34196a0b351deea17d42df61d3b04f385875e2199f0d8beea3c343a7a0963458663c3616aa17dd7d72b1c34167a08df5594acc338e1bfb0d05a7a8653f61bc30d4586b6c3616aa172f042285d0d249224b2c586c2d55ee2ab30dddaa874d5f5ca957904f6b6c13861b0b550becb84343a6a1f8505c2bdfd5a21a) (ReplayFast.packedGroup 4 0x164f064f82a7c2b3e085f062f96dfc3d068b14f64efb1b419ca155705db8313c2b3e085f5e0a652763ffeec6d0f16824b42a5a1e9f79b6830bc18021d5505aabeb95d8da0b570fdb8593c153e0c5f5a0e87a0df63a08650ed285e94141e0c1f05778c3043ed2151d2ff287ec42ace44ef0f5d826242d76217efd8ef48742c12161d05f6830043b120b8905aabeb95d8da0ce50aab82d5c176e1fb706278593c193e0a9f0acf8217c18be1ec96076baf243de630c13e4182c2c3c960c2b059585f6c14ce16670ab3874ec2e761ebb0413855ec160e08c70b5d825d522921f0d0efab6ad43a8208090bc483245ae6af61d05c294b63ec3b0b890eaa8334dd8da0ce50ef282f942aae0bb706278593c193e159f042f859bd43920c1f5ed4b7723a43b0b5576368283c3ed21e1d04babeb95d8da0b570fdb8593c153e0c5f18608a944f75db41d85aabb1b55dda1f35045a87e14170a16af0b37a97b4141ea7ed0eaa87f75f5caec6d05ab87edc2c9e0a9f062f876942f4a0c1f0577854758af244ef0fa985d4c15260c1304c4bb92418fa15f13c5f69fb63c3afae5763682d5c3f6e164f054f8317d1232fe0904138589c3a760abb0a9d833ec13120c01763682d5c3f6e0c4f0b278327c153e085f0638821c415de1d414888857c4183da5ed8eaabeb95d8da0ce50aab82d5c176e1fb706278593c193e0a9f0acf8217c18be086505f6b03b42c3ac5790fa98284c15dee2f97caa6bbb63aaab76d043282fb41712)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17ed5c0a6d17617121d55066987ffdf5caec6d0af28593c153e0c5f76ce83214150a16850f42859bc2d5e0c2f0f16824b43d3e08d10f4885f443f76087b063d874ec2e7608bb0533b0db42f0e0a871eb0a6b23cf3b0b890eaa82d5419a61fff7d72bb1b42bca17e505ab87edc2c9e0a9f062fbb674190a0a850b4287a142cde16af06178283c2ecaf584f6cec755416aaec6d534e82694166aa59d0f3482394141da59d85aabb1b5733a1f6506176e67616aa1fff76368239416ca4a05050782bbdd93a1e2d049687a7c2c3afae5763682d5c3f6e0c4f0b278327c153e085f062f9f20dcd9296c90b57a44442cdda69df2b68203415a2949d7636bb274141e151d7636833942aae0b5705db87edc189e) (ReplayFast.packedGroup 1 0x3aaa1fff7636833942aae0bb706278593c193e159f042fbb674190a0a850b4287a143baae79d0b04ad175cf0a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 0 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩, ⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 10 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩, ⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| neg 106 ||| neg 124)) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b100 : f 100 = true) (b102 : f 102 = true) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [84, 87, 97, 106, 128, 136, 145, 201, 205, 213, 249] := by
    by_contra hno
    have : (pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 84 : Nat) ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 201 ||| 2 ^ 205 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h84, h87, h97, h106, h128, h136, h145, h201, h205, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b42 b43 b48 b53 b64 b68 b72 b100 b102 b106 b124
