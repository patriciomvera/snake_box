import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 13087318147) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806)))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47830836371463) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59926403964941) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049777679)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 105015105904783) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702859460773)))) (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 135802505322675)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)) (.fork (leaf 128107132035269) (.fork (leaf 114912455598217) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710733) (leaf 59928820162629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 59929625468997)) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 130305886822541)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 61028331806791) (leaf 61028197556295)))) (.fork (.fork (leaf 61028197556239) (leaf 61029271330887)) (.fork (leaf 61028197523471) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140244250521373594172883088) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319253) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 65427317907539)) (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 135804116164759)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144474900589715786290544798))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890896033)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174052606756504830124) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 17114816755)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4358447) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 4227389)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4227405) (leaf 4243789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4342095)))) (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349)))) (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))))) (.fork (.fork (.fork (leaf 4522461) (leaf 4538845)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 14227767307)))) (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))))) (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 16643981323)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 10201489432) (leaf 136349643374616))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 16643981347)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 12214755382) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 14227767355)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 15033172035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 14362239062)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 39193231434)))) (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 40401535092))))) (.fork (.fork (.fork (leaf 40535769206) (leaf 4964915)) (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 5210739)))) (.fork (.fork (leaf 5292669) (leaf 5374599)) (.fork (leaf 5456529) (.fork (leaf 5538459) (leaf 5620389)))))) (.fork (.fork (.fork (.fork (leaf 5702319) (leaf 5784249)) (.fork (leaf 48189956681) (.fork (leaf 5964495) (leaf 49666531917)))) (.fork (.fork (leaf 6144741) (leaf 50471936591)) (.fork (leaf 6226671) (.fork (leaf 6243057) (leaf 6308601))))) (.fork (.fork (.fork (leaf 6324987) (leaf 6390531)) (.fork (leaf 6406917) (.fork (leaf 53156618839) (leaf 6488847)))) (.fork (.fork (leaf 6570777) (.fork (leaf 53962023513) (leaf 54633194075))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff2ac7a12780e840759078303c5d0f1a0f1fa8ef047847ff95615089c047e073f01d600ed4876c076f5477823c231fd1ffe54eb427f027f813fe0500028081d181d1e076103c201eb81ebc0f6607b3a1ed40f6c0f6f03dc154700f608f764332826f88bd8555a44f7013e413de0eee47a7a1e81093a05aa1f16215e0a07244f024cb840658ea88b62aa5885202aa0214a8093a10574777236e91b7686de42bc0ea551b0c06c4036301670167e0b3e0733037bc0e2806c506f30387c0f62c57c0f6555204294815e0752a859c2a9c03bb9a07354c611be0b3f059f01ec50f64c96224b54da1a4cb88b61825486c6235f8f4faa91154810a5205781ff303bb90b543e2c605db40e6278412747fcc3bbaaa3c52f47c59059c1cda49ae82a8026f81eec85a8033294b0daa240eee44fd937dc7a7c13e4aa1c852a28459057824c953e87c58b9b42641b53fc31e04da803d9216780f62cda14363073b1909eea3215ce441a27ed8ecdd09c03c9e30ac8d5e46670337c0d140d2f0290a18540898b9b42641b1865318084e00221079aaa4ea1670a9ce8741a92b54e543a552d887ff9536d1d8e0ed643b683b7ca9ba85a80ee3076542fcb8d7aa3983ffca9aa87c047c383e3aa3bc3ffca94a54d0461b151dc3ee43ffca9740fb6074f03dfc137c547429aaa1f2930ac8fbb435821694169e0b56033503e9d1f3e8ef7433d013e422cf18a6a8fe54782a3b1529ca956d4b303be5474aa3a231fd17f60bff03ef02e380b9209bea77909be2a2ca1f350b501f8a0b5407e2a8ef0fff05fd01f081f7c0fb76a3a03e5d0b501f82a8fc549845fd01f081f7d1fc2a92c8f16a8e7549343c301e42a32d454c1ffe548307db01f701f740e9f07bf81f00a8e20fff04df94d550bf252c8697e07caa8a0951fca8ee8c36a57907c5a8ef0fff021881cf80e820e9e43a883a9c137d51660f7409bea8a509bea72507d804df545e84df031fd1ffe54652a3311fc117f40bfb05ff81d480edb51920fb1517a0f1d1fc21edc0f8603ef02e380b9253bc1f6d0fff03a701da41f5c87da2a2921d340ed0078a07bf03ebc0fb31fbe0800d440440b81d001d5e0f0703c281e301e3c52f50787351100ee484f9a60305a92961a1e450ccb4cee18fed3ea42e7030dc0c38061d032283a980edc07b903e314fd80f9887e14332950ac1df4849d02d5027ec0aeb32568b6804f91cc382bb8a7f2859c059f82cf80fa487d56a09a125420ae893626ceb5030a07ebf4346dda1b180d880e26039a039ea982518389b22cda1452381b180e6832350f5906404292014a820ae85c026cea36e91b768dbf6817236180d8806c90627818980c784c0e473d01ce607e4e6687c5884958879055003f0a19940b5052c342ba14fb01df489fb266507ac846f813e68324100108f0d3e14204810c810cc075029aaa15d25fec31fda73e85cc05fd82ffc1dae0f6e07c302e380b9253bc03be21274a790855007dfa19940b5409fb02ba817e47c58c5096307128fa09543e590b5252c356a9a1b150d8c07380808015d01f7e89fb279a4ba2846f94e841f2c8fbf4332816a00ae804f9024c94978a746905746dd21b791b7e8d86036301b241ccc0722039c8b3849b6631f729d107d0a7ae4c17a56587d482bc0126622bd4e750ec146fea722855029c92100114be05300202020380b900b9602fcd36682fcd355820034e01102c0ec603b234d55a70a075642d494b0d0ee08665a59704f90c2b23579199c0675981352ff29be83dde3f7d1fbd08008a5f0298014c40a640404040701720172c316a1b3814b0d1f1ed3680777a15d8a6d2852a027cd2fe9ab3b6fb824e827ee312c3ddd0af00aa6469b234dd0d38869e4667019a00cd4066c034001af019fc0d6f03430490db6f54c08a6a0844e039f01d663f7c10011ffe5339449f024fc0e800eaf078381e140f140f1743c683c7ca5ea0f0e699fa16a03c8d4b0d0f22866528c1227ec99941e0aa66c875103b647ef87ff94cc81d3c076a89e9532f43a681da23f7c100108f0d305444f0227c11f60760076303b780ee086652990216700b5052dd0ec9531a03b234c6c9b3451aa0ead0ae7a5ab055002bc14c5197e60756424ed030a5f981d5913f6049d23ad8f8b1453cc5072095304200d8c0de6037c0387c0e2b17de8c4d1fbe8bba465688930742a5b107915a6ed2fe852f47ef82a8016a2964c3ffc1dac07b407dda3bdd13f60b569c0305508ea1059c297821ed471ae1ec2137c52e003b203e581d2c52e16971a15f8a5ca07c942d2503e82c6013e5c5b41f210b4d40fa251d40fa71ae875002bc3ca38200211e1113c089f23abb8ce8218839f81d1f4502a586d2d2446fcff083ab2f2350d8a86c6039c040400ee089fb2665075ea73e52c387ff83edc1f740fae295d87caa95da30d81d4e0ede078f81ee00f8a07de8fe10fff28ac94a5909fc0746074783afc0ec20f0603d703d9d0f6a0f6f294c03dd90cca4d9a07772e6d009f2379d1bcf21ec90d8c4da103d8a16787c58985646af21ac5199c066c033a8335e242c14b48c603dda18fe8fff294321738173c0645075301d500edc0edf03dc81f71137c07e143329366a831431fd1ffe525b42e60173417f605fe05ff01d400ea4076d07b703ed9137c0fbf4332936680ef8c63002ba149786f3c98f01bce81b180fa8871e087833684170e85ad03e822dbc0b3c3e2c42fa82ad9156e8a87029ad25d84fbcff18563a407456fd47b5197e0519051b81478147e05200921a63580d788d7b46bf233380cd4066c0683019a40d600cf7292323a3a8e0c1001a3ded21a290f148fd127c093f0973522f291b061588c4c523903b847f0a421239f837e5364608008a5f0298014c40e90076202ba35a98200214a8093a5226452f814c80e940f8f672e0eefa9102de790d8c503f4218839fa42141d540ee140f2089c073e03ac83b1e81d4295c0a5251fb2909a11380e7c0ec79085040069032297c0a600531029901d200e9407620202020380b900b968c4f18562901210c41cfd13d2a40051969c0b0478447d81dc115de37f89fe10400449f024fc0e800742075781d640f22b5045bfc01854988c1dca1ffe0e9ea3cb51a404df147a108620e7e9cf70fff28da1478c0ed40f17a2ff51e0422701d66790c1578a38251c428eca1e450cca34dd9907040068e3a297c0a600531029901d880808080e02e402e5862d44d91457783e3d13f60eef424cb761a3f7a72d4397136460a5a052a024ed1be83b003c1c1ebf1fbe0800b87343630de78a36c893e049f83abe8c143e3c15df3fc208008fff0204010240e7c0e8e074f346a1093a0e7f427c82bbe835546990cca1d569b22b3610eab040047ff8137014ae052c029494645101e04080204810c40e7c0e8e074f21d555b640e7f42ba013e6830d4635089c07590763c7ef820023ffca2f25181449f024fc0e840f07078ba1e455b644e230ee50fff28bf03dfe3f7d39e88fde8f5f02af02bbe7a34100108f08fff020502058113c0451073f01d800ed4877056d90de746f3c98f003ab23b3d0d8c04f908782b80488bc85ad03b3217d430ac859e055ba35790a6a0cce03528aff857394541089c073e03ac81d841d8e076d076fc7f0a8a3026f81eec07e103c881d541f1e5147476bcd9283b843eea89f210c41cfc0742074781d280ea407548fe15135427f03a380ec00f0707af83db80f7209bf8fdd50584332815e4a24a89ee04fd827dc137c040047a7941bc9fe6880f020481d401d4d418608f08c7f6847a137014ae0a4705271445913fc09ff028083c180f5c07b507b7cfea8200211e118fed10b449f024fc09400740075781e301e3d3e320800d105420481d401d4c4fce82eb510243b101f127a3543fd172e0ed79e690c7f6852a30dc0c3c076e1f07142b0a0c8c78a2827941250d8c06d1037501bb40de20e37038f01ce01cee50b703d3342f00f3084e003cf218400f58cdfa286f074483b2ad03211df0640431b018d00c94d0cc42fa8b3850c780c2f439033f290c020d860653a68c40daa06d90d3988ef823ca1901a186d047432801c818ca48d861e520b7e8200b3f2918fc8736500fa1b240832d0220c0c043a0503012989d68139a6c4cd0ae167092af818fc8e66439b236180d933e7e0e40cead1c8f04f904f783be90f5887a663c51413e77ec100108f0c7ef444f13fc18f14504f2824a1b180de2509944f7d092a5e783ad909c0075a67dba18809d9e075c5b1333bf03af426f8a10a8f6f27a6a1b791b7e86c6036481ce49bf03d3e9b228495024e8415d0dbc8dbf436301b240e441cec5d4621ce49b66062026fc1368042be505c2837941a9172e07509fe30400449f024fc0e800eaf9fed0400423c34191113c089f03b74feba830a3a98a0803bea0800847863f7a10c810cd3fd608008a5f029913940777c3ffc1f6c07dc074f01da81e2e0f6707bf826fe1f741b791b7e86c6036481c889b38f9c21b6c339f7ce12ce0031f21cd90d9206dc0477b40c8477412667b8c14b5c39c1f3922c4e57a0ae837a46a290576884b0eee44fd81274932e460e116c117b1c52c10053b0411e61cfc4ffa7c5905ce075301d500edc0edf03e63407913dc45b42811a1275ccc518387c5887d567fd82cf877d516d00c80d001424a8293c0a54049d02e08415d1df48dba46dda1b791b7e8d86036201b180d920e66039d039e821da8739221e289a4167c3f434325317743eacf8b19ff60efa459f01f55730f183a13f732160eacc5f804fd9183914f538883b9439fd3204702a76a007a807ab8100108f0c7ef444f0227c97e61d5a9fb60f27427001e69766e84450346a1a39199c0668066f81ad81abe1856222e844c83030638d0d148d164667019a01abc0d0706b7061586a0c04bc428e98068c2b23579199c0cdf21b7040067cc22058089c0ed703b70415c9e9acfb703ad213801d6c8610022292f3d0a3a051e051792f0dce64309c12fe0606021d0563109c2cf1f04cf13e749f523e2c5f52218690a34f2b60bea1856463f30fe11ccc87364253036180d92075c436101b71bb4c1464146e051e029006358226c100108f08c7f67bc224f8127e04a003ac81e301e3c10572630330c01dfe84e003bf21818087448355a4e01a291a2c868c4667019a00cd80678035e019c01adc06a008fc483d863fb3d3109324f7042e7019141dbe04f99bd9040067b1a297c0a600531029903b1c0f820404040701720172c10576ce70c7f6317a2fec17fe076d05c713d357c1c44324c222337d0ce08519051b833380cd00d160c7183cbd09c0079d4222918d882bcc83a78813c49093a4f212641b3cd108008a5f0298014c40a6407c10202020380b900b961b39a14800a3011f8665803cd9959a04e00f290c7f63f7b2e2c17fe079d5f070138030888f2f451b810e83206868a468b233380cd00666033c019c1f03c3b1c0edb1fbe080284794557831f91ccc873646c301b240d8406dc16a9a1148114ce41e0ef80eef8fdf0c7f42e7030dc0c3c0645076f83be920ae3e0e26c8a29389e048aaf1863ad53a76513bcd13de07a643d62d8999bf40636031a0dda50db286dc46c301b240e6d37c2080285c5622f217d418fc8e664733a1cd50e6c8d8603620363c0d9206c2037281c200db837690477a23b90f4c8455276781e6109c0097e03cf218400c3086010266a20dc103c895f4215017902ad410e80c0c0a06025313ad1c40428dc0a3c4ea903cf213800f30843a030313acc18fc8e66439b236180d9206c2036e0dda411de87a6422a82739094c11fa1a4d05f51670aca2c0e408e4743d3236180d9206d9036437698200a309c133c04450308025f809c2897f2747831f90bea2ce145fb030bd0e408e474300836180d9204cd436c81b900d9037690477a20dc4afc11e51ccc873646c301b240d8406dc1bb4823bd11dc87a6422a827390f5886914234033380902848287fd4e7943a101d2a3f7c19011ffe4e69465f81994198e0662078b81ed01efe064a439c21b180d8a2d5324208ef7a704b388511be4e262731a3d7e3fb539340800849923fb2297c0a644c71482bae1cd1b7e86c6036481c8839d8ba8c439c8c7bc957c06201b5783de98b6a1e8608008ae7055702abc093247f6452f814c00a6205320202020389080b5a9482bb36740cf086de46dfb11bc1ef68cce036301b241ef4859e033a834f80d4a07220e762ea310e7236751b41811d1957c3662022d10088200224f8127e0576988d0ae7988d04006707224f8127e04a0078381dc99b34849d0573931810972cc30068323bfd199c04e0033c047e0c3c51fbd1ebe05c80777a1276312c3ffc1e2e0f7f27002490d1af6866a03584842a6fb8f569ff8a61590d60866a033d047e1cf4c1b15253b335a0e4534d65aa6ccca4362a14940a50052c0363463982e2a19010e400e6e6ef347f645c7817289b848ae7240b910688864cd9922170337d0ce08cce03340199819bc0cfa0687019f01a2c4d1403cf225ec9a664752427001f850cca4dc342950415d0dbc8dbf436301b240e443a8c4e7621ce49b6631f39af33b509b2307e1433282bbc9b5a07d5656581f499b4286c61da80ea3139d886260627855443d6414a820aeba8c4e76236fd23a2c7be9b54b8736318cd9d9da8063c0825486c6039101cd075189cec5670c84c9c39ae0184fd0ea31957c73b20a5511fe7518c79539d909fb6ad706b6435c233380cd80666033c03399ab343efe3f7c31fd907ccc8342e702e78186e061c030e818780c8a0ea603b702e3c0b940c87264c81f3199fe849902bb0157809f24d2126bb879e83e932b2c3eacf838902e447522192337d0ce086714339233380cd0066a066b0199819bc0cfa068701a581a2c0692067701a6412f64d3303cc335747e20f8b20bea4d484517014649a84847847ff815f80f588510669ea11e8091810e745078b3650f4c85a042732116009704ca29a84cd3e42810283c0f4ccaf38ea707d2656501f55914c1eb20f5885112487014b91bf68dfe46c301b181cdc3a8c56701cec82002181808741806641f81319129c1054451b828b83222040c5d902186108c804b80423215b448fd2b1919be86704673233380cd0066c0333034380d1a067c068b01ae0088a06102687a181899ba30be0800c3fe44bd010e4134cbe4745170146409620619430c210310970045611b42158424243be976ac356b42bc8f83899724cbe42228184088648cdf4338233380cd00d0e0346834580d2407ac6673830bd0c328606028c90ffa66e81e6112f44bbd04d32f91d0f4c8a2e0517812e0273418180874464c428c828dc603684b8131d05c5432021b090d909cf646c301b240c6c063407330391c997e2ebe0c80ad5357e4a1b090d8a9cf646c301b180c680e66039c07ec832541e798f548aaf221932052656c14800a3011f8665801e79959a47aa43cc2d4a96a9c11140c20464c903d079e44bd91ea95aa686c24362a1b216a541cf646c301b180d920798473301ce01c8e18064253031f9957c1e9a0aa00578264683be9932e05f91f1628b698c1c497e12cf08795c33412648b683e2c459f0fd0d0faac60e1fa0ba1fa4cb9183916d4100198c04c18452f0297c0a600531029901d200ec4078603d701f040808080e02e402e58137d31c20aed21020abc0aef1b39ade94093211f84777a19e10cf28cce0334034d80d444c610c728f77a3d53697820021278127c093f025001d001d5e0f0603c281e308f5889bf261883bfd98780aef262301dc99026ad535a95061e10efc91f8641aa47fc33c411e1093204f9025ca34190d088cce0335019e00ce2d5ba0af23b405d0fa63c05a0a06c6167081c1475189cec5d1c07828577811e118fe844503080f91d0d1a868e468f233380cd0066c066f81ad80cf20d7a06a3847e024860897430c210e40c080abe19e608ff84df126b898248749076303e1a3f7d302d0e82075803c747f6861381c981ccc7ae6955e0574980b0400423c22278113ec476080084786564b2fed0864086603a8105d5112c991d19bf0400423c32e89113c089f022803b5c97da84f9188ea19d5199c0d5e0c2b477a83ab2d5ad0af24bb425e783ad99026bc8d455781b090d8a86c84e7b2d4a81b0c06c6036481d691ccc0738072384ec50c0c0c7e4290028d80c404abe03ae2c76d945c11140c204b9509218640808988896428c010e897860619488106b68c2b320b41abe897a033401a384d34c32c20328a0f23c501b188c728e3702890289a3bec190113de075e43ae2e0a1619606c623c501b781bfc0e37039c0d8990c68064a4284814b90a251df6972c84f904f791fb997160b8e02e481e751eae87a543be2c32e40452e2e5bd41af11af68cce033501ad80d6018560617ad5380c0c42e618fec7ee42ff02ffc171c04451f07061110a3209a648c6a1a39199c0668066f8333c0cf2f81e18fec7ee45fd817f817fc0bff05c701724190c064403ceb1d6896ae077c64042d5ad6dba2d53455781b090d8a86c84e7b2d4a81b0c06c6036483cbd1ccc073807238601918fccabe025307a5846f817150c80cad8256e215f895d64af0436301b780dd406f006ff01c280e3c072a039681ce0743e855c07e3b10c97c1c4817223a8337d0ce0c3bf4c22233380cd005f5028c828dc0ccc0cfa068f81a901aec0692035d02bdc188e0f574d0f818c00a22490e029731cf00c948634031f21fa11ccc8ffe06c301ff81c3c0afb03f232bc81f8c87e943f523f591fae87ec43f6a1fb91fbc8fdf43f821fc50fe48fe647f3a1fd10fec8fef43fcb2bfd0ff88ffa07fd83f391f9e8611208d0c2707fb83fd80ff407e643fc030591fdc0a0f03fa81e950fcac645139d0aae243d488c9d46273b10c4c0c4f0aa88f5782c612b990d8c07221670b1e2836f01c788864c464066fa33380d3406ad1b449237c2b941f41959607d464530f579da0215e45a0a3a1f4c780b3840d8c07051d46273b174703d5e0c0c043a8c49059e9581059e890b0e9603b203e5a55e41135089890520437810e4088442aa714639d9890b05c55ce9864082003142930ac8d5e435821ac5199c066a03360337c0cf40cd708fc3c3582a8015d494784a4621e70100108f0ca9f444f0227c0ecccaa003ab32a68453d26be167f1d5e951888df254d017e48a1ef8b208f2c60e24bf10f4d4b3c386642fa8235c08d229650240ab3490a4447ec326d49af6523a17e40b18460e1d0fa1b181c3e0715039a02be88bce077a65330ebb494da04004dbf09c847150b14f435b235bd0a8a05462308a33380cd4040c434001a11e91c1478248686bc466701dd91a6c45e8628510c624df21478145e051a231a8f90d67b0077658a7a1ad91adc8c6e18a1233380cd0063e42f31144d1a1c068d06af035d80d780d7f031902dbc0c2046115cd18d2dd2da461d1fff41d401dae4a3642fc8f8b189eec60e1d0fa1b188d7e3d5e0afc499724e6128a10ea00ed703be217e47c588b3e03ea3183834103a1f4363037980df00e1f038a81cd22b35177893d6075602fc927cc1dec8400423c231fd75da1b7e02a202a9993fe86c623bc11da814dc0a6f05cfa10310c1a0966240c21478145e051a04f78da408ec4061958a591854191e8d6e447fa18100cd00b5f035d035fc865c10018ed40a6e053782e7d081885e604b30705190308c5e028f47cba3070e87d0d8c0de6037c0387c0e2a0734936f0400423c3276d113c089f02280201c080c08f602fc813e47c58c0ee42900490d5b4411c20bf23e2c64e6b1838743e86c606f301be01c3e0715039a0c789936a04f98abb49c17c5949c724e321d4082eac5ef21b7460e932105f91f16327040ef8075687b30b3e03ea03b3e3b1d0059248686bc46bda33380cd40d06736731e243bb2171518dc31425cc9211b0934304560bf2f8b208f08c7f44ff027fc0a00050103a303afc0f080f5e03da9256093361ec20be0062603148680123b08a266377057824beb263d932c88df8eb70eee424c813e492c28b3e24b10ddcdd0fc10010f62c981077721264167e3e2c4c04a35790d628cce03360337c19ae609292fc22d822f63e2ca30744f3a2f60f8b192e407b1516c22cfc8c1c0eee52cf0e19911ae3d3e92c688df024c82cf809f207b264b10e87d341006c606f301be01c3e0715039a457ca1e18eeea30707b29f16260251abc86b14667019b019be0675066bba9782a8123807680057424a183bb98f54079a5d9ba11140d1a868e4667019a019be0d0606678357c08989856028e9860824c910687bd844751d9bb238830ac04f91f16225dd096048e303d9216780f628f4f4288923f0925886c61d46273b10c4d23f60c8086de037501bc01bfc071e039681ce00a5cc73c0325218d00c7c8e664733a36180d8806f206f7038780e2438bb457d8271909d20629050782c590b14ba0a1e4f07204390a1c891b0c06c40363037ec0e380e6606ef81cb00dbc06ea0297231f90c7cc73c062795519670a2fd80e4087214391239191b0c06c403630363c1bf6071c07330377c1bde072c036f01ba81bce052e639e0554418f6b8bb431489c687ffc8aa8683311cc34252376463c2b7d110c2a5a30ac8d5e46afa1ac5199c066803360337c0d140d2f03470335c91960eee424c813e40a428615755b36dd16a9b18656a54ecde7c58c8b656a9ad5ad0d8486c54364273d9155e0d86036301b241ccc07380723831f959c03d3e1ffe0eee424c9216d15ce0579055782ab8883444751d9bb22790b1805a042bf03d3d18dc05110e7621b181bfc071e039c071e1ffd411e50f64859e03d8a3d3d0a22487a2446218d80c6837a2063f2ea318ee886c60240038dc16fcd9ea080285c5431f273d81ccc8e6746c301b100de40dee070f01c800e2409c604f3ae42815f604b488c504014320218a470508c7e4363039991cce8735436f01ba80de00dfe038f01cb40e700d8603620363c0a5c8dee070f01c481b3c473c057d81929162c863404170e4282174e87d31e006c6039101cd075189cec5670921300f64859e03d8a313c0c4c15511e9f05c558fba18d41cdc8baf46c302f1c0e38055842cb0b878c2b44f4824cc62882e437a58282c77b83c8c834844ba18610888056c060f023fd0acc8b5f191f043a7a8309bf07c781d540ee00fbf03f083dda3f7c31fd1a1c8d0f434421a25199c06680335033580d6c068e035801af80c30c64a23910679467b219a019ac068e034490ffa2b00977833c2333819bf10ca22f2337e900685cc02e681d401dae078e07c301f78171c05c907dfb1ea81f2c857504df017e61f6417150c80c7fc42ea81758187c0c3f8ef947f5424f01d040eb0078604df815da3f751fb114bc0749076301e14137e0aef1f38b0664c2b51f806794879102ba03e3c137c185646af21ac10d62875503b84196823cb1ea88f5847b323e002bbc8f9ea59e23070e19959a484690291012053d868dba45979d83a3e303a580ec809bf8f8f060d02f6a186523141ad28f5d13d2137c45de23ad817e47c58a29e87b30400452f814c00e9007620202020380b900b960c7203ddd137e45ed82f9047942400a5954f528ae722ef062162f6c1001102f1dfa08f2b56b58b811e288f4884805011047963c42bd6d8f2808ef447731e49119e0481436f236fd0d8c06c903910ea310e72c7be0db2c632876d0401445f820790d84b52a06c301b64575423ba49422ce187a73ffa436301b141b6c07221f38223bd11dcace1223f1d26a3a80f0e951c30d98324c414843b9903833aace76074c33dd7cae866c06bf1243823ca39990e688d860363036e80dd20dde072b8d131b3d435790d608cce033501ad81af61243715109bf87b306bc46bda33380cd406b6035806024d1bc2d3a1e84148023f09582308908df0de92609a32841b1a095413e1a2fc3cbc0f302e7e08008fff024f024f8127e074003a103abc0eb20f0703c281e281e2e878c03c683c781e3e07914332817e639c411e50c808a170653417f84df11cc50a3c1243435e233381a0cd4128d2234dd2373a29388df2077242d511c110a3a09ef03c121e050aea43d00787a1901184e0976434221a190cd4066c0338835bc0d3c044c430ca1869182e0601235d216740f10c6bf436301c340e700e77073d904a98dd0b3b60325215e916ce5fde6a088d064342215e0199c066a033c019c40d300d6f08fc46ed827c8d4111a0c86844667019a80cf00671034c035bc22ce05780226a11317008077e4270045a477fc15e012ec8d06434221a19199c066a0336019e00d780671034c035bc0d3c11f80226a11310c32861a422011ae40ee485aa21e803c3d0f04c6ba42ce81e2111ae46bf436301b781b8e0dfe038f01ce0732e8511082c0eff86f301be01c3e0715039a451082b70aa7827c8e0100efcc6a723570e2950b380b3e059f81e218d443c3e08f0850205078aecd0a428906024688ff863fa14340a42864d18e38c8f8613814b91bf686fe46ffa1c011b0c06c406c781b241b740e6e073b01c381c7e388b5a05857a82e2a12540a480a4f02950295c093a105743b9236e91b7686de46df236fd0af00d86036201b181b1e06c906eb839981b9e0ddf0391037580e7238a542ce02cf8167e443643c423c3d09f209774342219a80ce2069806b791715089a8619430d21100086a3804060b818040efc84cc4267225f90bc03fe704db22ebd096a691e08f2864042d902d988ea412740b522e1a08008478444f0227dd14c10e80c0d1872183e1012430c22f3c0bb22e7e0800847847ff81168115c04581a2e8168111fe840c42dc8111848fc1b781bfc073821f8b911863fa1aa570d81aaa3816b3862a94b3860a55120689e898564358219a81af612438c51059e31010576883705746dd3057682eb05746f4b0a3608fc219e119ec8cce066b01a280d1268ce088a06101f6d8618823c231fd13fc0501755d0916022310aa516deb0c6173eb49d4c6c06b08200211e18be08816022702278113e08fb023f01d801dae076e03b2226f80bf228b44363037980df00e1f038a81cd22fb50f403ab514403af517d08a2c1d5a09f240ea588eace7433aca2d62e246025227c337e137d17ae0bf21ec20bf20f7707cb43ed82f345d6827c8fdfc8ac01b7e1fcba25dd097892435fc3c5d6a1e70e9682e2a319c676c863e463da17b8177d17260d788d7a46bda33380cd0066a068301a040d6004bc44bba617c88b8259e0b8a8c2705d7a68845fbc26fc89e41b140d9c0db606f301be01c3e0e26038a81c880e6809be22d9a17d40c7c8c6e59b1045a637d05f90f9941750200a11e50b8ac59b42290229808a80761076381db41dbe07655c8383ab909f2459d07672c78983460baf431ac3db859f8e2699f4410018a5636ef22b31149818fec51d1f16316290c8c07cc477d22cfc093207d25fa1aff9c3d6505b18b0c84f907773d7a823c231fd81f6c565451b814800a000eee459f81ec58aba840146370c5097324bfe7063da179808da079a4310018a4103c87a0440f8643171aa0cce05cfae9dc0d6404a9683b0f6e8a7b451d1f16303ed0cc0066187b50d06466701af22a5d15310f528f4f03bb2fdfc167e3f9743d52490d63c4bf3e035e235ed199c066a068301ac1f2c43d3e2a54490d9ab41ea51e4cc0024921a1af11af68cce0335034180d6c06b0025e2d4244bbc17301f2c877c61dfaf8b109f20b3f06b7a1f410cd40f574200ae64908da3fe7040f21e75103e454e8a508f6e22880f5782003146d14be053003d701f100808080e02e402e5882f83dde09fc07b97af5451843dc914403d65145909fcf5ea8a20075e07a7bd7a82e2a18d417be166211aee64a8a12450a61e808b60453cf5ea0ec905b21f2cc3d089ef0c7f62452199489e644f9627f232381f2c8578857f0478627b211f80ec885758571229e227b28b207cb513c00f6005767af5412a61c8913ae271415e087a044e46271b04a911ae06c606f301be01c3e0715039a3992a27108b61ebd410050b8a86404613904a9341006c6036b036d81bcc06f6070f81c540e440e4e072f81cd0138e0afa1c7c91290895eb1cb225ba1c710e3a8d860362039b80dc20e7618fba19290b6a226905fba43b50c6a0bdf2093a92b108ea04160915047942e222e1d0b6a090e023b30e60165e9b7608f2864062488120563ee864a46dd236180e3805c44653449e8200a16f008d2390742cca20b9cc4410050b8a864042e222e1d0ca010ed463da1780165e04ee1c83a20b8463411e51cdc873946c301b240e380dbf23b50fbf03b801f391eec05787af50400424c8b36563b811d26f3c86c670e7105746dd21b791b7e8d86036301b241ccc0722039cb1f78354a1aa9199c066a0333019c5d56c10050938105742e0836e9234c91a046c3018a4105c06d508c506a1620c06a285d7a2079189e082e162d3f327c590520346f0400421102598154c8bba173f43d8427c817e4133c43bf435b235bd0d708cce0335019b00d000684067331608320236e91b768dbf46c301b100d92071c073d01ce40b84b8fe218b864a9d348e7950aa88cce08c181999e65c18f918fcb1f718f798748226a11310872086f70550d5e435821ac5199c066a03360337c0cf40cd76acd0519051b81478248698d606bda35f90cd4066c0334bd4f827cb81f8346a1a39199c0668066f8333dd56c11e50abc07e24332831ed1ccc8e67439a21cd91b0c06c4036301b241b740e2e06ff01c780db808ee4e8690401090077e208f08678068701a3411fe897a78790d5e4358233380cd4068a0344025edea0c11e50934093709033d7a60c39856820030efd0d6c8d6e46b7a1ae1199c06680335019b00cf00680067f01a1019cc11f818af1d6485ef8b3682903d03a0c43d7a863fa2e5c17f605fe0c0b879d92cf092846346c7de0afc43cd42fcc175a1e3213f80ec00f0707b701ee40bf2f5ea8340439f1f1f10ebc873689fb21df31589c1b8c7f82af10984184e08ee4477a1178117e22ad820106d9436e236180d920720073701cd98fac1001127c093f078301e301e3c0c7f42fc825d91a0c86844667019a80d780d6f0921b3a1a171a1630872242ef07df81f841eed069208028db6023b2109011ae41b54417900f83202199413f6434742d890db50b780b7721bfa1b180dbc06e2039c039dc8254b7884325215a209ac100508f2864046db038980e6831e2618b819290e7286c906df8120508bc047642ca01090357706d60c808b86438e21c750e3c8d86036201b181b740dc6073701c480e520e76039a0c78982d638e221ac0192918cf0c2e0802847942e2a1898376090ed463db05cd3462052205df81654090284945a2ca211c117f06d60802847942e2a190186204209436301b141c4c073418f130c90864a064a42d901898170c90ed438e21c75177e0d8603620d1651b740dc6073b01178117e1d261134a1205836a852261670c2784e7047943202309c0b7843170325239b90e728d86036481c301b7e057a714d05c542d90189821da8c7b45df82c9c2c4419010c900c6705bb909800802847942e2a1c540e6831e25c7ca705118f685ee05ef816180b080b3745c3211a40848071c438eb06d51b0c06c4020b036e8341686e10240a1488245410011ffe093e049f81e301e3c05f904bb2e2950d0a85a2466b0d568200231fd8598893e049f83c180f180f1e03c8a199413f6055e2120817e412ecc2c0468321a110ca80cce033501af01ade69da859489fb831b42c861628f76a15f90ae90fc2866502af011e50c808c2785674283852f0c7f45fd817f81dae05f9797742b84332c18d823ca1901184e055e20d23090485064297432410aa50d8c42a6422f0120584a836ea08f286de038f41368200a1b601b6c0e1f071301cd008ec8afb02121082d834641b54aa882898083108220802c1c35b3d211d4084806c620daa1b601c3e0e26020c106cd84168afb1a2c8de890c6c0589610422d988ec4100508f2864046139098d08ea04240248906d5083042721b3d21b181c4c34590325309507374309c84a805c5470f01c801cdc073c057d908250d8c0e26039a0c36d834631ef2d65425f1c83a36d90d8d082608028c27045f81180836a84250423909410a2a049446e3236180e18071c02bd0b8783202d9e90d8c0de6037c01cc80e6809c61e45909090c4c0b0f0325243285c348730d3a4100508f2864046139089916f409270249108250d8c0db606f301be00e640734023b222fc08c041b544e30109413cc1ab5431302c3c0c94c20e1cdd047942e2a1901184e4201432f032dc841286c6036c036d80e681c14431f231ed0be006290d001082c08ec845e0587812051b748d86038601c70872410050848237a184ed1060b8a86d8039a0c36d382888de5915863e8200a190183b241e81c83a1090836a841820d9a18980c948e6e4737a1ce10e728d86036201b180d92071106d78387c1b7e08de457dc190832021b650db48db646c301b100d8c0e1e073701c485c028afb032522dfc0c4c162a08f285c5422f022fc08c0048146dd21b791b7e8d86036301b240daa07010388839981c3e07391bc622bec635a8bbf0a8304794320306e409028dba46dfa36180d92071c039c999085b301178170c9a5f08ed04015c44085e8200a11e50c808416020c0c36d0d8c06de037101ce05c02b67a4240a192916fee2f60ee1066e0b8a8c4f136f8b1685fd01db00f1a07b607df418e9eac260251abc86b04358a33380cd4066c066f819e819aee1da08f28475825b05f97ab1116207bb01dc00fc20fbf7af5180946af21ac1199c066a066f819e823f0417e0899344c170d17d8044337b38553305c91a6c8d37434e21a790cc2db9a0ea00ea66785377a21db0400452f814c00f5c07c11b3f8f7783d83d7a8200a11e582b8416405c3216f0828c120608f2871d438f21b100d8c06e106db104ee095c100508f2882e023a81178090285bc05c321c710e3a8d86036201b081c4e0e76040f21098108e0599609d043410b0c44da827686e04370a1b891b0c06c4036301b080db40e26209c8476822f3c8982854137846b01651c82c2858868447845c3411e50c80864802d90d9e90b780481450bb8f18234047842c4c732c23b41b780e3c0738711705c543202309c1c3e0715072701cd00c7c8bbe05fba2e9817be0b36459ba2be916ee062602c211dc823ca31ed1ccc873446c301b181b740e6e038f01205711685c445b307d1823ca1cd10e6c9ab8436301b240e3c06dc34cb0401423ca1b081b74bc222262192a08008478605da2278113e0450023f03b5c0edc08070203023d80ec88578207501d598039039e623a86754d880cee846f872e40c808c27185686df80ee0c0cd42f3018340a8a0619455321ad9199c06bc1931232580ebc855e029b01d9962b0af1342bd218d0a11c31fd173ebf7a06af21ac109788cce0335019f80d2206b606bd8186964c48c97032681814344a255e08f0bfee203a21ed41ede08f703d823bb98038385c02bc03dd98030409546670337c1a0c0d36035481ad812ee84bc6048a18690c3285ea06afa19a00d02409c1fc7b14f820021510154c84140206220fc0ac4225a1abc40914342219a8d1c419014eea0977425e261800f408f4f4258012940f348511080ca1b180dbc07381835023b90db286da46c301b101bdc06f5027b231b80c6822d8432521181c66431fd80668c37030f017280f988efa600e015d4733607e14613900ec807a866a034101a1012ee84bc60222267880a622da58ac215780af487ac438621c351b0c06c606dd036d9bb5411e5808a8a470527013800f30b28b03d321eb112ceb9b2420f0120009045fd652cb00fa0800879e48a9a42a0088a0411112d3e030f59067a08fc3c38823c219990cd28cce03350337c0cf411f86add0c7f5ffdb005517f60bfe05c70172423d4bf7a035b235b91ade86b84667019a00cd4066c033c01a001a7e0ce6025e215d600cc19947c7e3e3e4d8d3f9c70a7066656eab85b9c3f3e4382ba86df875da3ffc1c5421ad91ade8cce033501a001abc068404bba12f17f0e096745cfa151814dc2a9a18feb9ae19040cce1998c3bd90b3a1dea70fc45a61f2cffc608f286de037501bc01bfc0e2f038f01cb4538412060aec3d151e58bd779fb9811e118febfe044ff027fc7fcc1ec20a22e6160af004990290a34bd0d30be320d3305741fd883e5832043fcd1c2d8fe457faa86844335035bdc54412f112ee8bb7030d21ad9199c067808b3b50d82e30fef00c32b1c30db981ad91adc8d6f5cd40e6b8199c0668033501a001abc0cfe0342355c82f5025dd1a0c86844667019a80cf00d5e06b78459c336cc88618febf9745fd817f817fc0b8e02e4847a97ef406b646b7235bd097889774667019a00cd406800350834fc7f36be460801040044b3a1088107e15c666ac04bc44bbafe1c70b63f8c05cfae6f46af410010844061012cf040045db82ee80954187b6d03040042f5017b012cc1b730d9f82a99082810320ccc9b734c67233380bd447761a0c86844667019a81abc0d6f08f50b9f863fa1918171e05ca03e622cfc167c07e143e921f550cca0578024c8fd0d133c39871d9001e6109c004005fa68f0e10cd40cff034101a100978897758b0212c012ce8cdf433921008199c0cd6034b01a65f9c41999199e8cce03340337c1a0c0681089e225dd110c259e0f3c90a820b106c6039a0fce43d6417150c520a0f0876a17818ccc144591ac255d09c807ac4288831b8340af95618fe85501f6aa30dc0c38061d030f019180edc0b8f02e501f850cca3b4002ba026f808f0be0e030d218650c0c061003cc21e7909c03ef2424c8fc410ccc86694667019a819be067a6add0fff1d56ae76477260cdf4338219c512ee84bc4667019a00cd40680067f01aa87df405a044b3a1001080404211bc6895782002259d0804054a02108255d08e088ae46670efa44fd8a5947dd686a9466701999f7543ffdf5843ffc0cf03e074338219c50cd0066a034901aa872cc8b4745a321b180afc058c68af06b6435c233380cd806780673259f863fafb1517f605fe064703b5c0ae80616435b21ae1199c066c0333019e019cc09be7c0f0478463fa3ffc7d5089fe028083afc1eec86651da0015d0137c3e5614bf03bb91e4e89fb1e6c01e6909c03eaa05a3a2d190afc058c1a2ba1b19f3841aa534761aaa137e3e731f392ed007d36849902ba064087aee8400423c22278113ef8da08008478432023ffc7cec8ae71eac2227808a00406047b01d597150a72104fd81ad91adc8b4745a32c2b4199c066802bf016300d780d7f1f382c9890d8c0c961cdd81b780e70064a43ae2d8990c681d7a673c057403ab3b3e833281dc015def562080285c54362836d81c0c0705070781c8875189cec4477a23b959c23e5e040f210a80ab48bc7150d040142e2a10340838055a45f38a9f93ba8f3f9ea58c7f824cbd85823ca1b781bfc071e039c014b9339605020240a1485122c05bc028821951b3d41115ea14454d082204140acb061a481f830180c08992214acc67214ac1010473721ce10e728d86036301b25a5d411c10cea8cee42ba1b108667019a819ac06660342019c9a8a4f8910cca057403f081dc01f7e09be07bb3d589da9a237c790c05741f0d8f85d0eb0078403c73e18876303d781f0c09bf7ab10c7f5e90af81917f605fe064703b5c137e0c2f435b21ae1199c066c0333019e019cc11f8755b09be1c528f501f0141445cd9411e118febd7a44ff027fc0a00050103d8215e47b82851e029003dd913f63dec1ef6a26780c2038f35d9ba45adaa74f7a03cd4357931808cce044319e89ef2260196a0c894f650d0f2742700d4a85aa629651ee3a1999199c0d0604bba12c0080285c547a7a144472fab15d5cd90f5100d8c0a160d0021c141c1e3a8c481125545081a0bc753233aad4338a19a80d0827751ea207a094bf03c9d7b0a851d1e6c01e6909c03da54667019981abc1a3746b7a19a80d08277503d02e6e41e9e8a0f0288814b91bf68dfe46c301b180d842d5320330400433f034180d2206b604bba12f1346e8619430d2357d0c1a0c06033401a0412ce840204aba3d3d13ec3d8616a98cf2952ca397d4363036d8751888ef4310011544e74d4a87bb4f5f9199c0cdf035b01131346e88863181066606af0eab5232e68de7ac83d151d79010010898888602220decc7ace8cce035b018653598860d06bf22e7d0cd833f0067bbd598200219980cf0f5660800866102900490d408e06bc46bf233380cd80cdf067bbc359cf6040c99f10f5390a401243435e235f9199c066c066f833ddab3431fd761091f8433c233dd632a0cce033601ad81afc69d6141e315d1e9f061009a50606098b0400423c22278113e04500228811f8100e040603b226df86b1038a8435b235bd199c066a06a7835780d081a5e1e562c074173eb11944f781dc10ebcb0cb0eb904aa04b3897684df0f3ad79de3d0d44f7014740a3c3d101c528ec211eecb56a0f610cdf4673233380cd806b8753307705ab50e2943b2411e17a14847e71c13cfe4330019840a403d0347bb2dfe1d4ac31fd320438510647adfadbfbcf3c479f2b56a1c21af3083d843dd8796038511e7821e651e7cad53427039ad84fdbcde99f407ce863fa2fec0bfc0c8e79793cdc44f7027ec13ec0f570200211e179bc889e044f8114008a2047e71b10f761a1e3cb39e60a1ed4752ab39e1eed39a8030d21865180c107f46af2e355199c086f066f83418112c899f12ef04005e08210310d0886864335019b00ce2069e32cb320672090c7f5e550f2d517f605fe076b830bd0d6c86b84667019b00ccce1e279583caf1ac40ec21708247e27082e14a0a3a051e76111a4152fd04005e4884788200211e179463c94428f0f245c89412492cd431fd17f605fe076b830bd0d6c8d6f435c233380cd4066c033c01a7019cc1b920aa90400423c2e419113c089f022801145d9cc3b185aa61d9208d0051213cd087b02da01428245431fd186e061c030e818780c8c076e03c801f18171e05ca0321026fc787489ee028e814780aec064043f0a27bc0f5887a65e2901f317050b0cb1d9001b180f3086de039c039dc141e3626431a01929189c3c59435b21ae1199c066c033303399d56c18650c348610030081e79346204e062bb04005a750ec8078883c384335033fc0d3805544553a29bc08188957021109768333219a5199c066a066f819e8089abc3908990610028709a69ccdbc319ab604788200219c40cf4044c4443010312fb0e7b2778607a65ded015d808008fff1e092148023f08498033c2333819be067e0683034f80d4a0d57035b012f10c34861943030255d104c0414020881604112c85b002b61cca9e04aee4c080084bc44bbad4350ce2866a034e31fe83e62ee4c080084bc44bba129477e4040c441f810840844044c43d62337d199c0d4f02c881f550fc288d706370c32c3a2423ba08008826020a01044129c044d43cc219c1141e06680353016040fa487e143148118009e086f4437aa36180d8806c2036d0b54c477c10010ccc8ccf4334a33380cd0066a066f819f81a0c0681033d012f112ee91f803f0aed58089a844c4208820fc12ae98da12cf0400423c21390651607985dd5219990cd28cce03350337c1a0c0691033d025dd23f007e15dab011350898883f1dd582739120c87b6140e87b608f087e15dab0ee3d146e05201dc82ee511a0c8d074342233380cd0066a0349019c409cc89ce4226a11310950090632233b9145430d065ceb86849dad04009dbc04009dbd228d823f08498033c2333819be0ce7068301a440d4a06b6025e2df44139c861a425402259116c8ac602b10afe82002ed7c0f98b56a42bc8eab519be86714667019a81a9e06841150a25dd211a07ac4210810880f3c85910270014446a5407d556a98235c18dc7656640c3b5c1a7522aa82002d3a812eeb7d102110450422642b9c0af0356a0f993b3b44f70ed3d730e1f86137c0574063faed0d17f605fe076b81df1185e8499035b245c9d54ced0573683dda3970ecfa6f2885797679384108fc38219682ace19d4722b9dd9a4201c080cc1820f3497fe022289a684df0100108f0bb27444f0227c08fc0ed703b701d59602c301559d98cee863faec7c762a8646077d2126409f2e81673a2482a18fe8bfb02ff01df1185e8499035b233380ccc04f975533b0d47af01de109323b08428f0490d22dee79675f6851d027c83bb875daebc618feb3e21d7ea333819be06b61ab32186919eeb1950302116e833c01af1cf44ebdd0f080ee6424cbaa39d7283bb875da3af142900e1388fc431fd6c5a3aad4921b9e68333219a519ae9b734667019a80cd806b6370104991d4c2eb84752aea5208f08c7f5d51a27f813fe050002808eb500f3497fe022281131300e269a7564866646670337c0cea0d060226a113111ce843a02200231c1e4e84e004bbae919096006c6036f0371c0de00dfe039c03d3d08f286404288868f873e09a0444db214280cba049409033aad4338a19a819dceab232083c9e68cc100211ce84745cff3a7d86b7a1ae10cd4066c067703399d4bc11e173ca8cce033c01af024863a99435c247180cd8a06a708a18661eecea5211ceba7d08e935030f6139e54667019980cf006bc0921b9e89ce48ea29d1841c880e68b80a08f08c7f44ff014000a020ebf07af01ed41ede0eee44df8126474f23dda0800844d4226210408e5ce988714a1ec218f69c14431001798173e8bba029c012f10f628d074314819a00f40869209cd0d36434ea1a79199c0cd6033601999c78413e40aec3a46436301b780e3c073808782e87d711605ad03d92e9451abc98c0466701198cf54e9240f3484e00793a4ca9300c8bba194335069cd4018406a9ce3ce0e4407340e762b38418fc862007a7ae0a00c6c063403d02de880f62845a730d040142e2a18d818dc0baf45e381561084c2a7e74508ec6076b81db80eac89bf027cb8e082bc34619d04a14700a3a051e027c83be80ef807781d0b0efb86ff01c7821e08b87423ca19016b549114432f19cc9d05a62b813de077643baa15d0706413b103ba23b9d0a22c18e72241de60a6a625673fa8efa44df8126415de39e54667019980cf039d91ab3261f1aab431fd73ea8bfb02ff01df1137e394502bb0c2f84df815d03204384119f138768288813d90a5c90f31bdd0478447fa15d8828415d9c0fc31fd6accb3af2ffb0400423c2337c0cea044d4226211d111ce89060208020f8122e42aa0cea8cee4667019a80cf006716acd0628062731eb835b21ae1199c066c067337a982bb01114229011320eb0078403c701e401dcc89bf024c813e415de33e21c2086409ab3433380d6ce2a20c0805043bcf39b603bb213e83bac27d809f83cfe13ee3d3e0d60618211ae0c6e0ecaa6f78ede4c82194341b150d8c35aa488a21450ce9c1ad91ade8cce033501999c3d431fd0c0c06040603025e8191e8b9f425919b384fb07ac82d50e60d09f23bea08f2852e4ce5812050b7812520b8a8c6e18a1231ed0c7c8bdf113222cd9138c862915f50426103d09f70f59378e139d0c6e1c80314282d5016980b480efa43eaae32c3e9411e50dbc0dfe07178120572e605120234068110c687656141e2c2a42972a6f03c1c1e21428901454722eb196036cab35d1b0c1cc21b6c08ef422a81eb12032315d43d3214084e7431fd723a8bfb02ff01d401dae0b8e02e4826f8726c3940428f047a90d6c8d6f4667019a80ccc0680034201a700aea11945c520cfd020041ad91ade8cce033501999c55c10010aea0c2f435b235bd199c066a033301a100d38b0a272548519028f015d4185e86b646b7a33380cd41882434201a70ea6c47a90d6c8d6f4667019a80d08069c02ba81551723c8a2f053798828ea6915387ff8e35c1d3c076a07b3826f9c8a411e511dca965714f38ee428f015d5c884ddd829746df8154e85450dd6a15b8713ad01e08028424021284f684fd847684df38ee8d5d881e99aa02e7d0c1a0545223d0c7b425a322a82e2ac78918ce33b642f71c1482e2a2ddc18ce0598431f22f7ce0a425dd3102462608bc122a19de06866aad38d64921a1af11af68cce0335034d80cd206b002ba82a9d67dc6d82217a113821db0400423c22278113e0450022881db01dbc04065d1538817179057567d1040046af21ac5199c066c06830335c8a841dc10b541d5a0a1289820800b8a31c610103108cc0a8f02c8a353d71741aa208b2053902c0ac6f9230a1a96142e122a15dcd2e20a22279e199c0668033a819e5c3a4e2c9713407c85c420f9e82ba0cf88585e86b646b7a33380cd40678067701a11c3ac15d1617c1244240cc6ec240c2bb9a7fc15d4e6b419990cd28cce0335019d40cf4e1d2154e8ad702a29bad8200211e10a401243435e235ed1afc8cce0335019b00cea0669067b811d1710c239e08f2864042d21a14840f2406c366c1164115e45c60aea05440dbf0aa782bab3c285030129827441ad91ade8cce0335035780d0861820cf00ce608fc356688b3b55688b3acea823ca19010dbc071e082ba2d5c0b58170a199c066a06af01af01ade33cf0c3306404477247cd0db28db645bb836180d8c064a46dd30b284fb0f4f83332335d199c066c068301ad80d6218c2097911f862c111f86fbd114808618df24cb7419e10cf48cf74667019a80cd806b60358035f8d66c35780d786b32708211f8703f0678433d233dd199c066a0336034180d6c06b006bf383685fd98a08921818650c3498f331c511480226211e120a404421bd9861582186df0e08880886215505c5439101cd039d8ace1031b061ac63f4dff10cc204005bf5864086f94044d42262dfdc088808861bd9861587016860d0d6622e7d319c0d6f4206219a80d08479e080086194db9835bd0818866a020891aa823c231fd0c32861a426002618098419f70a4337eb0c810df286feedf4a13f6d5aa0d788d7a46bda33380cd0066a033f034180d020669035806159aae4df79248686bc46bda35f9199c066a03360337c0cd20cf70226adf382264cd80089a844c5bec061586410c89a0d6086b14335019b00cf40cd76f9d12436f83040044bba20fd150c100108f084380437190d8226211e120a404421bd98615830cc11bd482808ff8200211e166c0044d422621110110c37b30c2b0811c0818905002088638847fc100108f086b04358a19a80cd8067a066b823fd20a01032089a844c421c021b8c88cde0420041e441f1e615a0b8a8640462781898aa6c383d68bc11e531e02d17436301b780e3c0b8745bb816f18fc415e45a0a36b35bb801b181c1edda26ee211d208b411c20c808c7e431f21898901c11e50c808b7702de019290902862634630a5f0298014c40a640404040702e59b7dc29f82c4419296eec1fb2175f064046638198832541b180d9cdbbe337419da0d8a91b3436301b780e70300a21e109f63b2104fc62db040142e2a2add156c853c053d0b9c05d7cd9cd6ccc09ee0294829180a4c07945ad4adc0d6d56362d033c219e50bea0f364667019a019be0d06069f01ad80d44044d4226210d408800f8f4200a171518fe8c2704fd0dc8c191ea507432a0307816de061845c3a18040e38871d438f236180d8806c606ef0395c0dca06ec070781339094a04b94258026d90c2485d002f90257d105e2ada08028640464b018106cea06184563a3de9182e05ad1700a17110d8c071c43628383c1c3e0e260391036185cf28dde073701cf0136c864a42128ced8103c8afb0417014f82c4cd6a56c5a067846670337c0d6c044d421cb5ad9b762dba523f08678433ca33380cd00d3e03510d9dc0f2884e06d2f040142182103442fcdaa06dd0849902af36738777adb647c7c33380cd0066a033601a0019fc0d6f03430dafc30d4b54d0af206c5436336b39b6aa14800930369623f136735b68a15e43138b54e1eee8aa6469b234dd0d38869e4d9fa33380cd0066a033601a000d780cfe06b781a18248636ba0c3511691b3fa181469e2096712ef0c7f48b483078191e86051a788259cc90c1b780e3c0738199c90f098f78c7cc1ef4859e1ef735694222867a4350c15786ce6849908fc23bbd0cf086794667019a01a7c06a21b3b81e516380ad5347c7ad4a86ad23cda0cf08cf74667019b00d6c0d7e6b5b0c7f4350a1a89199c0668035b035e99d0c11e51ffe0b6f05bb22e19122c4786115e0b5e15ff05f908c998e5863fa17e431ca8d364d181b3f832021c780e7066420c0c043a0acb060402d70ac79b2fa16706cde85a81f1f0f7742a921a711f1e866a02d2016a80ce21aa8307d0606021d01135235015960888044c4ac033c89b1221478145e09ef027c83e3d0f5087a14777ad90c1eee85f90c72ac5b01a6c8d37434e21a79199c06680335019b00cf00680067f019c40d0c356069e30c7f43202c32c203286c6036f01ce06c4c8c5e0637018d01ef6864a464b0d8b4191e8c1e02dc019694a0e86c1466b0d46823c21af11afc8cce03360337c19eed5ba39ec1d1262db35eb0777a3e3d6b528678433ca33dd199c066803360337c0d2a0d2f069f01a940d6c0d2e0351035f80898844d4c000490c08720794463fa11106ad235ad479b217d409c035f00647a941d0ca80c1e032c816e016de06184290a3ded63368ac6050721b180e6831e2063f23de90c40c6fe18fe8641030202b1d0c9c67ae0c808fff046f8d6a50cf08679467ba33380cd0066c066f834d81a7c06a9035b01a880d500d7e02262113531ca1243021d010e41eee879447c7ad5a41e6c84e01a950b54c6b5a85f51add232580c080ac7430c216b815bc0b4707bd2bd6d18bc0b1e07bda967818ce192a18fe8c8f5283a19500b700b6f07bdac66d4b3c24a1036301cd063ec73b218fe861a58be91c898d71114823c2d5b908f08c7f466fa19c10ce48cce0334033580d4206bc069f81a6424863591047fa10e40ac8890705af81485191e86594a0f0478463fa111067908570430202478158e864e0a430478465f81478147e05200921a1af11af48d7b46bf233380cd0066a03360337c0cea067e068301ad80d0206690358033dc6a2cb55e43b101131089a84392621049d0c4e2df88222818402b8c27dc3d44100108f0844c4226a21bc0872643608f0905231cd355b43b435529a9084bc9aaaa39f812ee93b11a9584bc9aa989779aa5a1d81aa94d44825e425dd6a9c04bc49d8b52182590184020522e7e12ee84bc5a848d4f86a80b54444fd9956980b0d4481df689f70eed353d4227352b824eb53c9a9d8c059a95c16a46a6e353643b6352b876f352b8200211e16a56889e044f8114008a2075807630201c080cbf3a30bed4860d8486c54364236180d8c06c9073301ce01c8ed46e0800844d53ba8c581082205c612af2ce10e7b231f963de31f368af076407bb825dd6a1a12f2080088e7423a21084104c10320800b50a0cb9040c9a42840083030253c31e230be0c0c094f36e3315108010fff078301eb869703d9e0800b4ef452f814c00f5c0554469b233380d78124304df031fd23c09b74367f09ef04b3b4bb82002d335127c093f078334dc868321a110d0c8cce0335019b00cf0067106b781a7823f0044d4d88861a84fb87829a6b228fc248686bc4667034184bb431fd137c0976468321a11199c066a035e035bd9d0c3ffc6970076a07b38d30514dc0554469b233380d78124304df2fca9a5f026f867b0cf9e0cc00661051fb47d84ab8976836c836fda30426f9a5ac16b80c42327a080084785a4d21138113c089f023f039f80eb00760076301da00ed80ede04038c06511be049d1a4f232fc0a3c077044fdb42597e51bfe82a29bfd851b84804921cd1910800851e02900d1c4640c0b9f5a42234d90d38869e4667019a80cd80666033881a1812ee84bc44b30103108221136080085544553a29bc0a9005ec0c6d840c8200231fd191eb3e2035e235ed199c066a069b01ac00aa8b43f154f0a6e02002bf290aa88520069b21a71199c066a0333019c4089a9822089933e7469b268ec34e426fd80cc2d399cfc239d08e88400423c222b808b045c60b640626162f0479436f01ba80de00dfe0717838dc0e3c072d1a23ad12809028a2735e70479424001429615c190163368b8643240145063a02dba0e1a057a5c030a6f05cfa152020641001137e33e21a190cf60683885544553a29bc084010320a401243435e235f9199c066c066f834d819ee044d4553a10e410de438e08008478444f0227c08a0045102030d04c3ab430185ddcd03123f08678433d233380cd40d36035b01ac0fc2c1dc10b54301d17e70cd0d371c060464c533ad089904794320216c58f4c1b70477c100167e233eb4667034180d6c061948b481834173e8d5f4358a19a00cd80681066b81551154e854602062259c082825da67dca04743011b8682002155136b02a9e0d420d5e19d18b9f99aa33e0820021551154e8a6e0537b3cd8dc3218119ef4cd30640c2e7e18fe86694c5c26dcd0cd4060c375d0c7f469b21a71367e8cce0335035780d780d6f030d230199d8c15199e4c15c90b74323e52cab29a0a8a40ba18fe86a1035e0323d0b740c1e0ae50400423c210200812043204330219c086808fe040301014137cce6e16ee051406338cbe8335035bd617c2e7d0c1847220c083165191f0cdf4338a33992ffa8cce0335019b01abc069c035c1b878306815142b8c186936e8186662d023be13f6b6ca199c06bc24873373428f027bc671485c6086da337d0ce297fd4667019a8176e0602034001a1012ec9a2b12cf0c7f486da337d0ce08671467325ff5199c06680335019b01abc06bc067f01a100d700b9f430ca18300bd40c8f44bb218144abccd89248686bc46bd235ed199c06680335034181a7c06a20358025dd0978b36319998b9f85dbb35799b010db84fb8745866fa19c519cc8cce0335019b01abc0684035c18f785dd0565868326c403424cd3c0c34919446b7a2ee88d5c2ed8176e11750aa9334942f4817a888341865367e0d6f4553a19a80bd844d20c3491e0435b235bd199c066a06af01a10173e85ec12ef300a170f061a430cac9800c0a0caf32eb05ec02f5057199918ccb11d1c07510753b31d99740cc98650e8c3603dc83ef9984c1d800ed80ede66010c7f43a681da01ecc07d919433317823c231fd661288fe07530cc4c0c348619593001814da5c1ad91ade8cce033501a841abc068405cfa25dd0bd4c73e1ffe32e819800cc100fb8cbea65f4875403c801f1995e43ffc1cfc0758076301da964b4ca12650c061a430ca181465e40c7f47ff83d9d974c31fd65de8e8f65d30c7f59758caf10f08cba618fe8f5e19301b4b8200a11e518fe844e022902298114e0761076f8ca180c34861959300181423220b9f475ba35790d608cce0335034181a5e067a06bd825dd09788c8f42580129809820ebe432c01d7509f405110290a2799092a116706f723ab91b0c06d908ed0c7f592d0ca10650e8c37030e018740c3c064619458ca3412ee84bc44a70100108f08606030d21ad91adc8d6f4667019a00cd40666033c034381a9e0674068b033b80d3806aa08a98103112f60421021101648154eb14f48b3811c1167e08b744830141426341a110cd44826094c0a06025e2aeb0273448290d6cb212227f0400423c211f80edc0406193a235791abe984e0667019a01a0c06b60340825dd64c0259e63f80b9f593021ad91ade8cce0335034380d78068404bd812f1094c075e43ae213e864c4850652fd1044432a3141863fa18690c32860502f501830ad24100108f08495024e814900a54105746dd21b791b0c06c607330c8f9113c089f03b701d5908e086754677233bd199c066a066b035781ade068516e90b9f863fa627c64523226432303be90f58b2350cc0120a82e2a2cfc167c07e143e921f556284b1e24637087310be0062934010d5e466701ad890542e7d6424061a430ca181408f08c7f45cfa18300bd40977468321a11199c066a035e01a60191e89fe04ff8521820021ad91ade8cce0335019980d080977425e22598c22c301c129e446608008d5e4358a33380cd80d06069b0335d61442a9d3a9a61ee20fe0b9f430ca12c8e76cc6b8240c18f963e631fa0c7cb1ef18fd05c543202319c0c6ab3720b8a8640462781898175e8c660c950b8642de02ddc0902864a4ce58189889b417150e440734031f231f90c6a411a08ccb36a30ac84a606af21ac1199c066a034501ad80d101a4c430806188285052e8200211e110cc04340ae5047943202285c09124772137c078258b78144477fc28f822ce95820c3305f91eef045a0b050581423a267983534190116cc05c4438e21c751b0c06c40737039d80c948a170313089a4876c6764320411e50c8084814463236fd0d9207390325218980b6416221ccc873646c301b240d840dba036e1d4a92cf1010986ca289cd02437980dec09c709dd05096325067858a523339830c17150c80a4a112cf077200c9488ee462701b650db486dc46c301b100d9206f2037a81cd8138e0c7e50e6065cc2774100108f08530029881d88183c0619435b233380cf006a1047fa16e856fc15e56d9440fd2314c55262d223be087406063e9106651f1f1d8e08f304794d5701178240c33993148866c030601ae030cc100112ee997212cf051115f3814b911dc91321bfd2e014363036d80e68b83a0800893f025019f5849f024fc25d43ffc154c8aa7429b05a282dc3144833c219e9199c066a035b01ac0d67c183018be775218dc705208008478463fa1028102c089e044f8114008a208fb03ac03b18100e0406047b0c4ad0caa061946b7a19a83a628684605119bb435b235bd199c066a06a78357819dc0684034e02e7d0bcc311c03ab212642384237c6230305e5771077083af2c4140eb8b10843b8231b8382886c6025e225dd096404a6075b21d690a2204e034090ecf42dc015242c94190109c80770587604065612086c6036f01ce01cee306a0325223b90a1206d9436e274fd1b0c06c9063701c800e6c1fb81134a16c914f4c3101d9eb0cb03b228a79151c0460031481649154c8b6f029a8c34808ec8468186ca1b181c3e0e2661990479432021b780e3c07380240a47f05c341b650db48d860362038780e240afb162d2fc956a9a18a017ec06c2463f236187334100508f288d70637074fc3a701c14423b21b1808ba08be036f0371c0902881e4289016f0108e125208f291f34878216f00b6a12060b8c05d804df01dc1611c309203ae212a45e948cce034001af0612c1044584d8273d0d248668613505da22330d0706b706831207e259e2082850406b7266e9831413900ebc85c55842064082e2a1901146e1243435e233380d22306203ae21d792032afdf036301b780e70306a047721b650db88d860364838781c4e0720039b02be8175ea1cc431b031383a24063e432528a7917be0b770b3304794234011a80902a96542840291cbfac1380ce34c17c272c1ad881ec26f982f417704e74c13c0eacb016182c214b05ff67326603a305205cfa3579199c0675602b04f903068479830ccc09c603a2fce1814a27bc0ee0875c43af240650d8c0738181e217985e2a8cce06a78bc9518bc0c6e39370c7f432022e7d1abc86b04667019a80d4a06b606bd818650c348c1e0647a325837ea064a43b3218d0def4bf0c3b842f5c4bbc40411cdc8738439ca36180d8c06c9036c836fc3b201d7a0b8c05d860110610022289a783ab2c0556026851e5b490471428e88e6833aa33b919de8cce0335033581abc0d6f034e9f85823cab3e83204bff915ce2e8a427c81d590ebc877042ba81d915f92b6ca5f9c2ffb57fb877083ab213e411cc9158207b2fcd17e1a28bc13de075c43af2bf680ec89b0b0603018691adc866803530bf7c0ecc8a7617c822bfd18bc0c6e02d703b3d57d041120b8a84600def223bd0c6c8d7a180c0a6e030d235bd0cd4069c02a8a15101d9e8c6e17d086f783b34147978341d795f9207644537119682e2ab54d0d909cf64364818d8c4b4bcac37fa85d817bb81d995f40103d435b235b91ade8cce0334019a80d0006bc035301a1014ec0aff42c0a16b40b5c062002ee041113dd210ed4d0621b180e3c0b8645b787751143c259e0a70155218fe8c5e17c801d910a702f92030ca18692082065502ed0323d0b02a13e0d790d6f43351981823ca744839d89cf60477223bd0d8c1b0b0603029d80dbc0e37038f018693a4c0d6e433401a9815fe85ad02d702e1920888492032a0b7e97510171518feaf564d85830180c3486b646b7233380cd00d4f03490bd6d18bc231f05d7a1c8149420d860767a1b640b2088ef42dc01180191e90d10eb90401423ca744839d89cf65e1d076457a30bd1c37bc075c57a5233380d7811ac030ca4104183c41120d2206b60c1089cf862f2f4086a7a1aa1199c0668035b035e8dfb4bcf10c6a0ecf42a2059182e2a309c175e87205250836181d9e86d9038e01c981ccc05904477a2fdc16de0c7e45878b8682f3017185e2a8cce06a78bb9408f29c144e9c074fc0d8c08ee4477a1b780e3c1d260767a1524163e875e45b7811a0eadc1ad8381218663a700401423ca70513a7e06c60477223bd0dbc045e045f81205119e207a0cc00661051b8490d5b488770435e235e91af688df0667019a00cd4067e068301a441a6c06a5035b01ae40d0206a8035a81ac05d780b9f42f30bb885dc6857e06238a03137bc8c5e16e21c9b976c876684bba17b017ae0aa702c881d911d9ead5356e21cf6823ca6dc00ec8860d0617a18180eb4aebe0d06242e412ae875e475b213900a2204e014b28bb001d9e9c89462f073b13b2a86c60234113396e20235cede417b017ae6f7e0b8c05d8175901d9914ec0c0602c0a30bd0bb8061034392e981751013940eb884600def223bd0db286dc46c301b240ebc8720039b055453f70586a094a04a904a781d710eb4846003148283c11de928f09e104bc425282ee80952094f02aa01d710eb487644230018a4141e2d5348ff04f096f801d995c6a2e471700a1b180d8a2e7a4921ab6910ee08d7b44fd819a80d602e5c173f1cb85cdf05c556708b9d44a122ade080299535670814f8156c854d103d0770572a2b7e00ec88575172e02e7d1abc8d5f4667019a01a0c06b60340825dd0c3486194302046444b3c176021da8620031481d71095209cf55d604bc83ab223990cea8cef4667033581abc068505cfa12f10bb004a9086390ed824a812740a54105743ab268d10dbc867543630333834328d5e05cfa17600952075c43b8218a4876c17985c3e8495024e814a820ae9a34436f219d519de86c60667033580ee09c1446a781a1418bc2dc404bba3b3d0bd816460b8aadf71700a1b180d8a0722039a02ebd39702e0b43b82b7e00ec8add14667034180d6cb83211de845e358f05755ba507565702a23990cea8cce16e8877083b221dc1189e2ce118fd0479432021b780e3c0738087822e1d0b640b6659f12d535b65124356d221dc11af489fb033401aa16f0cb5d45b1a2da556eea490d0ee08d7a46bda27ec0cd0066a035401ac0173e85e616ef8b3b4767c11e55b9819025b729cb916e1217985b7a857503b82b745199c0d06035b0633c4bbc11e50c808d4f16e183b3d5b881c14436301b780e3c07380878268485c3c31b83af42a396dac2e7d1abc8cce069b0b6e80ec8ad534c4e077082baac2496da0b6cc0ec8857537fd2ceb0b2309fb0ee10770423ca646c31e02d174477a23b90d8c06de038f043c1170e890e0249048196d0875682900b5ac921c45ec35e423990cea86764677233bd199c06680335033581abc06bc0353035bc0d0a0b9f4921825dd0bd40c2e4d0d8619824a812740a5410574d1a21b790cea8cef43630333819ac0d4f06af01a14173e897742f302f5c0ebc85ec03b82164438288c6e1d9f05d816a903b3d5a3e1a08053b0b5a50a401243567b81af122f668d20ee0ad26047301d5913f62cf14353219a01a0e0d6e025e212a4176e075c430d22bb80ec8991b16a9823bd11dc845d3b912d3d08032d1f053b010055a4c08e603ab2b3dc0ee089fb169dab3c50d4c86680683835b809788bb7030d22bb80ec8989c0216010b440f427ec59e286a643340341c1adc04bc425482edc0eb8861a5697015e03b24646c31e008ef568aa11740d8c1ab803912ce9833b233bd0cd00cd6035301a1422f81606092a049d03ab268d13432867645dd017710e741c880e68b3a60e3c10f045c3a16b416de0aff4352a1a99199c066806a7835b8180c0b1f461722b5830d411e50c8087204391236180d8c071c036f01ce021e08b8742da02d9c21e2120624868770435e227ec199c06a5057fa16050b5a062021fd05490e44a3178e10c48ecc2cc171559c21cec463f22ad9156e8be705e38baf8c3685c582e2a19010c6c063405d7a18943254116420641264473c17e43d4c19013d7c8b6e43240194165a411e535701114436301b140dac0db60399023bd11dc9ac716522100508f286404f3d2b2c908d219a0023401248118c8b87420c81c750d8806fa1659a19200ca221cc18ef1a9e0a1904794320212051b748dbb46c301b100e380e3605c3a2cbc196e2dfa581605765945052e4cb099fb823ca1dc01eec07e107df81e440eaa0f8f03e72b239587c2c910240a36e91b0c06d9128408ee8234823b958461b660facac8a1363026f8ec34100508f2ac4f162c812051b748dbb436f236f91b7e8d86036201b181b1e06c9036c837ec0e18071c06d78377c0d8a0dd6039c823bd11dc852e445f84088103c9dd6020f02138137c2c61079f246f514de0544030806cfc55341901337289af425f228580c949b05032e8b878d5721b180dd406f0038681c780e5a111444df86bd88b0c11e5333804794240a36e91b768dbf46c301b100d92071c071b01ce458802bab22c304dd15d58f3e823ca7354585886d946db236180d8c0dba038681c782228848142de1af7830681514573418690c3286043dd3103c08032a380a5d1ec242849e2f8ea6825dd08188422154f05360aa90d86023ca36e81b8c04814200a171508d205bc0477276f10db28d860703838781c4e0730057d0166517ce2c0d42140a9e824a242b14e2c1dc00fc22bf4088a21b180d8a06d806db01c141c1e08ef44772aed10802840d020e0654c0ab28a9f42348235c3a4c9a0d32810ae702bc8a8d811de88ee422a89420567eabaa55dd8af9057ce1eb63dd2874a08f2846802889178828101488141e0a1604df011e50b8a86404caa0aecc1eec07ad4234075a9090286c606dd236ed0e440d8603620aef51c6c0b7e465b86801096004b405d7a17601f7e0f8f15df873b90c1a0b9f48ef0d5e8921a477835e41c580e38a6fe117e2bb8423407ad823ca12050dbc86c6081107ad8200224f8127e04a103c0a683109ca99ba1a0f2b990c81047943202ae5d566629bc0240a36e91b768dbf46c301b100d920dfb038e038d80e72052e428a0a8e0cc8411e50b8a864046138adcd0924049102480adf1566e0b86438e21c751b0c06c4036101ba41bbc0e57037d06680097c09af42862136917cc06480c2505c543202309c0a5c9e2146fda19201b0c06e9348b0401423ca17150c808c270240a36e91b7686de46df236fd1b0c06c403630363c0d9206d5037201bd01bf60716038e0369c1b5e0ddf06fd038d80e580de606eb01ce4097c2b440297214440a282a38046f21929170c840d042707aa90ca0112e4309217404af419010a4429991382248d85c3426fc1f1e0791152d21488563e0f7603aaa65995302a6653340901b0e2d064042300acad355cab224363032981bec143208f2848146dd236ed1b0c06c4037c81c701c6ca99608f284920de89aae823ca283c142c2ac4445f8abec562a04814d5721b18f61410050b8a8dba436f236f91b0c06c606c78367c0dc80dd7038301c440e50072e03628387c1bac081e457d825f80854297d02ad21621177c18b208028479432022dfc161c2ade0240a36e91b7686de46dfa36180d8806c6036481c180e580731073d01b1420440739040f2192908542ac902ad232f9226231da080285c542340233c355c881e436301b091b0e872d073d868111b0c06c4038301cc455920cbe463b22f9c2262156a0b8a8c270613244c40be4156a0802847942e2a309c554ea999438b238b91c5e871846c301b100d8c0d8f06dd01ba41c0e0e0e036b01b480ddc0e560240a25f8118c9a730467820dc0838aa3a0802847942e2a309c55148492046787b09170c86c6038e21c750d8a07050707836180d88081e437481bb00e520419041b8107012fc09974304217400bbca63a0802847942e2a1901184e04814efe236e91b7686de46df236180d8806c606c781b541bae071c0394036bc1b9e0def06f303758118c8b8644e3025f8081a0419041b832dc11bc899744f3a18210ba025ba0c8084600286219200b64550a0c808ca614cca14310e3286c91bef04794d378a92c0a5c8dfb437f236180d880dba037481b400e52048144bf0a8e8f17c11e50922048146dd236ed1b7c8d8603620363c1b3e071c0394038d81bac097e151c02e191eec0755546f1d140c810fbf52d30479436ca1b691b6c8db746c301b100d8c0d8f0361036981b740dc606e701ba41bbc06f206f70381c1c3c0e2703900395c0e600e6e039e036580da006e5037601bd40df40712071701c900e520e5e06ff01c780e100481550501e440eaaa712080286404234816f0170ca9ce54de216c83336064a4e6caa78d32da081e445f814f853e21b35443fa283c131e29f214f7aa794ed9418e0ecac44c4152e156a0b8a864045d7a6cd5095a098f0264817950aaa0b3744b7832d826c410050b8a897e0224a10343aaa854c021f031bc0c70059945d7a271c0b0805850583815690bc005de04ef8265c2864190115f41dbc54cc82db90b32852e432402a5c0a2418ea15f609bf537d0a270d79814b953322e1a1f1e0fbf53751e2142d91e2f8200a17150c80a977429103dd8533a8ca605bf8a6650c94a9a04467865b40928897e132c210a0141e297d02ad227182262298d05d7a2ef858b41005103c88bf53310b864f6126bcc142c99623a0419020a7c0b1654c8818b1141e09d7043f841d82e2a1740177c0a9f0ab50401461382858340899e54f6122de8111e0428042782c380ab489e60898831d8ec4410e8fca4309c0a7c0a7b021f0182012be265e0c809e214297278bd0a240a270329025f852da0f4f4cb104014fc5a2659083410fa52ce99504cb1043e0fc5a658823c211e518fe8480024109dc10cc00661028c828dc0a3c0a3f0290015d04f50a94903b803dd80fc20fbf03aa8323d0d788d7e4667019b019be0cf7503327a954040a060504e28db14738a4f0527c293a47530a2e43e641d0051723c3a0e9028b91eef0478423ca171518fea90303d121ec01d2c0c8f435e235ed1afc8cce0335019b01a0c0691033481a400d600cf7047faa4690c4028c50477a117008bc048603e4283c0188ca43608f285c5548581f254b3c265014222115408b804860274283c009520baf42f30b9f8200216e422d8a90502062209825e42338088ca13608008478463fa3ffc517284320433010d011fc08fa0647a1af11af48d7b4667019a00cd40d3e035101ab80d6028ea02b9215c50a882dda0c1a0614086e0b9f820021028102c076e082221d710d788d7b4667019a80d2206b051a5045d0477a1b651b6ca8c546c301b181cdc070d5167047942e2a6845344a862002ee02e7d0bcc0baf5462823bd08b8048641e106d9436d236d90db88d86036201b180d920e6e073b01c780e6ca2c250c228a70477a36d90d8c070d4db90640428403139418417150c80a1cc063da2ebd4fba10bd121e068c4325411e108f285c5463fa115408b8045d048701178090c20f005d7a179850da288b428003c180f5c07a043d8a1ec945b0288f4623196b84e721a490cd00d37303f0c7f43202a1b4191e86bc46bda33380cd40691034801ac050f0a8714310043b5439886c60ea9a1920efc41e040f420f4747a328d74173e853834a10400427422739127c687e18fe8c37030e818780f4c87d2516d027390d28866c06a7014d82c0c11e50b8a864052cf099405088845c022e8243808bc04861078092f8175e863510e627969193e06481196a361823c231fd191e8d7a46bf219a00cd80cfb067b9b368320223bd0db286da46db21b711b0c06c4036301b240d8406e1073b01c340e3c07360ce5814b9505e85b5113e064a8200a1901170c9d53432f089a44c861c7546c30478463fa2fec0bfc0c8e03a803b5c185e86b6435c233380cd80678067305f6047fc11e50c8087204390a92841b0c06c4036c837ec0e380e360e8c08ef876b81d71344a99ee2089057913faa1c810e4287224723a36180d8806c6036481b641bf60716038e038d80dbc06c80477a748847749f410db286da46db236dd0db89d1246c301b100d8c0d8f036481c681cdc06e10381037f80e3c0708039b09f740a5ca795422e27d8823ca190109120a1709018b86823ca1901121c048605c32754d196e24a53b0b047942e2a23bd11dc845c048701178090c20f005d7a17e84f7c8d86038081c181ccc0a860fd8063e8200a19010d840dba038d07498103c8429021509ec0170c8b7e432e832dcffcc1c750e3c86c4036301c081c1e0a860ab51e6e45310fff07db01f701d3c076a078b83d9c1efe0fbb4921a1af11af68cce0335034180cd206b013c309dd43d2410050b8a86404291019700c949fb205d7a873117ce05fa0313019400ab49fb30915045d0284023bd0db286da46db21b711b0c06c4036301b240de40e6e037a837f80e6c1faf0a5d22a144bba2598097884a9173f0479432029b690a440486024481428142e090f0f65023bd0db286da46db236dd0db88d86036201b181b1e06c906d3037780e120e1e038d01c801cdc073c070b81c480e1a071e038401cd80c94a71444df815d80c808fff13a089ced1ece8f7645c3232dce89419011ffe07dc45c3232dc3a241f8618fe8640539222e1916de0cb7032e89c103a242645139501e444e568bfb05ff040e03cec1dc132c4100108f08434074323a1d0c0c40e21ffe055d138f8fbb8354a6c4035541715184e1d12463302ebd217a0bf6063f22f1c0ad40af6156f0fff1381a672c1d3c076a07b383cb90f9484de057703ffc49ec847853822305c3f08186635d610061ffe0afb136f03ed80fb80f6707d3a3cb90f9484de0577017151ffe26ec42ce83eed1f3e858a462782ebd18cc063e45bd913187ff83eed0b8a8b7b02a209b850b148c4f05d7a44c418cc18fa1ffe1a5a1f3f0bbf18fd26dc3cdd1a7d0b8b0c2702af057a914da93b04ca8253e536189b1908bc0b660477a65090db286da46c301b101c3c06e1038101c481cbc0afb35b707d643e7216747d341dc01f7e075507bb01f840f220f8f02bb026fc08f2a6b04487023bd0db28db646c301b181cdc0dfe4cfd047942e2a1901184e268442bc89a284cfa052e46fda1bf91bfc870046c301b100d8c06c906d7036e80dd20dde038d01bb00e520db6071f8764011de88ee45c322379090a0b7e432e819203372265844bf19458320239b93bf48d8606fd81c70e89c7a040b88852e438e236181cdc99f60a5ca6720477a11700f5a86404811228980d8c064a471b81c78ec2c11e50c8086d9436d236d93d4c8d86036201b180af206e9038d01bb00e52071e0ec2819293aa6851402d68122012fc1f8b113a01dc01f7e0f3e43cca11142186992e0b1824a112cf09421320c37f949f286c6022e036d8477c47e00c0c043a4c890c7f4647a4644cf8c46ec79b45ff444bc7a990b6a512a0c808c27047721b650db48db646dba36180d8806c606c781b080d980da606e701ba41bbc06f206f701bf01c3c0e27072b81cc00dc206e5037a81c080e240e5e073b037f80e1a071e0384014b90a1a253e4f5322b9c4bc626100325295bd0b6a045c0245221e84c1415ea0c808648032f0754d0b348b6615f5040142e2a19010c94a56f42da8103408b804480245220d80878041a025f097c0166ca4ff02ad22be9175e8b1742f8017b818ae04d904e3206f82e2a309c152e0baf4309097940a2c896e027aa271918ac13c20a22096f09b3040142e2a1901184e0c5e032e01929192c05b505c322dbc164e059612e7211700914887a041b015e90ab4a4ff33df0401440f297290aa0966618fea5a007bb03efc0fc225b3422e896ec0c5a0ca74300826f84b68861a4d1806b682e2a17400c748511079f213740c201eec18ff05c542452942c4b5485d0031d2144409e4044a10af05c5461382ebd0c7209c704af013b40af4862d02b40ca7822f1adb88fc08978737273a51b0c08d6036c88ee82da895f44b2608ee436d268c92c84100511ac0b2f4397040142e2a1b650db48db74f53236180d880d8f02bc81b080e040708040f2153049fe0baf454302f782ad43ffc0afc045e02d0a23bd328486aa436d22b9c0cd406c4037081229086a94ee0802864047ff8942011dc86d9436d236d91b6e8d86036201b181b1e06c2036601ba41bbc06f206f701bf00e120725072b839b80dc206f503810385c0e240e5e073b01c340e3c0e4f040f219294a7c85b5129ba15400a9824ac42bf011780b42848a4355210d40cd494f61ffe3eee3d4c8ae703b803dd80eaa09bf409505c54613816d43d4c8b8652950122908bc24ac42a702ebd22c824fa0af50401423ca1715184e04851285812f84a2a24ac42a7010a010ac0baf4309013640a2c9d8a44e323158194e8bc609e11adb45930943435d08c57058ba329d0ad2150622c8062a162f0c27043d857a853d8baf846b87ad8200231fd0a60053103d701f040f881a2e15bf05c548b201569177c05de34630c0e2fed040146fda40a06ff43ed80fb80e9e03b503c5c1ece0f7f03ce21f2909ba453e080285c5432023ffc47520fb603ee03a780ed40f1707b383dfc137c23f8121909261494224be1262a192018ce063e463da2ef8175e9dab05ef814b90cbc24cc040f22358deb4361d1b1c9cd503620363c0e280710289705c55159a92940c7c8c7b45df092dc5d7c10051ccc873646c301b240d8406dc204905c547ff887310c7ca23705ef892b11b0c06d904772235c7ab410050d840e1e07138207915f408d6166d05c5431a8807c49062ebe0e4087224723a36180d8c06c9036c81b780d90752a08028fff07d3a91944566a489502a83ffc4398a23707cfa16740f9485fa1025863e8200a17151ffe24811241881f05d7c189441d031ee080285c547ff839991cce8735500f836180d880d8f0e9f874e00e400e760384023bd11dc881e45d7a459008bc042a031283e7d194e859d02ef015683e5410050c808fff032408154486e040142e2a19011ffe243c0477a23b908ba045e07cfa16740f94a44645fb018f918fc865c031a02f1c0a5ca14146ff210a80d8c0e0f0ab505c5432022ebd0e408d8606fd81cb80a5c862e032e0c7b8320236d93a7e86c6032e110782e2a174018cc1dab0fc6852e8200a11e51ffe090e0244023bd0db286da46db21b711b0c06c4036301b240d8406f2070f0389c0e400730073701bb00dea0dfe039b020790a5c841e120983e9d3f1a8ed60b8a864047ff8235847fe064a432801948422e1faa063f22ebd0f489fb202f0027bc0f9484ce057708b18797417150c80865c032f074fd0c7c8bdf166f05c543202207c08b808ef436ca1b691b6c86dc46c301b100d8c06c9070f0389c0e4007300737036580dc20dfe039b014b94796a3d0024528f510ca0064a432e019783a7e863e45ef816610b082bea0b8a8c7e50e608ea85d7c3ffc086a043c079722bbd1e1c3ffc1f4ea3bd0245210d408780f2e42ba018180c3497fd035b233383222225a0c808fff11daa19700a281d1203ce2453c3e5419011ffe064a42db019401f3e8c7b50e60167418ee9fb80f9505e024bd05c5432028a6115ce2391422e023bd0db286da46db21b711b0c06c4036301b240e340720073701b841cec070d038f01cd844f889b60c80a0f011b62192041b28c660ed5879690a5c845d028a0197811de86d9436d236d90db88d86036201b180d9206e90379039b80dca06ec037a81ca41cbc071e0ea9a1cd812fc1faa42da07d3c22707ae245668c9602da826f91adc10550cda866e4667019a00cf006703e8b05c54477284b038181b661e8e859d1e8d21034200211e118fe864042f3084b144701df8046388731446e0c9f062708cb4465c8530029901d200ec407ae03e081f1045488f7b42fd018f918bc2333466701ad80c328c1e0647a35e91afc8668033601aa019ee8cc208f0867806a7823fd0b72164a45dc8c9a08028635046b018f9103c85fa116da2d69191a1f310bf487be463ca29e42fd018f90c6c1d7a462e231843d8217e80c7c86361e9f22f64613040143a8047a90f4a86b646b7a27bc199c066a1165019980d08081e420f22a18200211e118fea2f74219021981d2c874c42fd06c2c3148063e4647a225d3dd205b8062f01460eea48aad16b410050af222db074b03e580f44881e44f7a0628200a154045aca2db040f2107808d408d610af88a78459022d8116d08b750b3a074c10220f47874b881107a348af823cc1f490b3a1f560f62859d0f6504014613815e90e18870e46c30363c0d84071a071f0207935722e1a0d849daf1b0f07d442ce87d08303010010c349b8606b7a10310cd4094e235506c24362a36180d8c06d90380838580e1408ef42a101214bfb419010c94a1c7439c285790d8c408a1b0c070c0af505fa428b0400420628a8423ce07a603d28b9f87bba3de90b3a3dee0800840c425404bc83b221d990b3a3b3e3f50a09944df22938f40883290a5c845c0f5308ef912fa117011de86d9436d236d90db88d86036201b180d92071a0390039b80dc20e7606ff01c340e3c0736029727a9944de864043240836518cc1d534e89016d0184e15ea080084784219010d03f223a1a0b8a86404325216d444d22267175f0625085e8ca78ec2a18d43a24512a0b8a8636031f217c027ac3138278411e50c80a0ca4573883c0447a8648106ca31983b561e5a429721174144c05140477a1b650db48db646c301b100d8c06e9037901b940dd806f503948754d12fc09c70244016d03f16623e420685e610962231c446a8f1e422306260314a1c78200211e118fea1f74204810c810cc0867047f01d401d4c2218074b217e83bf0063e4d858629018bc0636031a8225d42bc074c428c0871d192c1ee910e90c8f8200a11e50c80a1ff446b0235c39d2081e50af019290d84874446c301b640dc80dd70733023bd12be21cc42428327c099c0e86450321d083a6277e0439885440d2d03a5d16cc06263bf90c7f50efa18700c3a21e703e6217e83bf0063e431b07ac866f83418097884a80855224b8bec487900faa88d70f59054402c8a353d199c0d36154f064050eba408911ae06c6071b81c780e705f2642bc21c7464b03d5c0ebc87460b7077521e9e873e094c67ca0f5087220cd006a60b0310e90b8b081e45c3243243614857d0e0c19013fe8864a422f039b937a623be08028479432028675083c081e50a0a1b0939aa063506c307fd139ec06d903720375c1ccc08ef44af831ed08aa048503100327c099c219e03e421e890f2c84a60503018183e029d87453b1f2f8f749bad8200a11e50c80a151431a823583cb4881e43612735439ec0d86036c81b901bae0e660477a257c18f68485064f8133842fca180509a831fd375a84bc460f15a387a325f743c941e89426a04004200a11e50c808635046b018f918f69e5a440f217e8193e06c243d123618408e06d903720375c081888ef44af81214099c07964f74821d8140c0606239d09ef1e7f0640422e823bd0db286da46c301b100de40e6e037a8271c0c948c4e13bd2149109e823bd08ba0f47509a884c8428e1f26428807a942fd077e03f6818fa08009a50502392448200a207922fc237a199c1a960c8086d946db236180d8c071a073701c78be4c1001095204a8205d04004c67063880978840c48821eab8200a190111dc86d946db21b711b0c06c6036481b081c3c0e27038d039b80e3c0736040f219290b6a0b8645bf218d442268c7b43130afa831a8153859b41001127e04a003a003abc1e0c078c03c1240890d8c0dfe02972144433ae3bfe0b8a8baf4ff521c810e4287224723a16d41b0c06c4036301b240db2071c071b01b780d9008ef4ef488ee82e2a174041b21fea4312816d441d01df818f7201f085e8329d2a40073a473b239dd1b0c06c40363036e80e6006da0ec808084477c11e50c8086480f01a1970196e052e46ff21c010d8c06c906db038fc11de890e170d0401423ca17150c809a640f408653c0a5c881e4f53023bd11dc845d048701178109c046a046b043c10b8886c6038e21c750dcc0722072f81cc81b0c06c40374837780df806ec1052a17403828865c18ef05c5432022ebd21da895f0cb12327c099c0648025f07aa90be27a7a1ffe0fb603ee03a780ed40f1707b383dfc137c20870297237ed1bfc8d860363036e81b6c1d901ead0401423ca3ffc3fb4845c022e8243808bc07a447cfa81d90e408e4746c301b240db206c8409f064042bb07fed0c90203342f3081310374762828b410050b8a8fff102c217e817be07ca44f7880dc1f4ea061040f210790224361d1b1c86c406c781c501c6c0710057d016f82cc410051ffe063e473321cd91b0c06c9036101b70103c88ee42350f5687ff818d87ab411e10ce2067a3c650c7f4334a6d24db9c100108f098ce0206212a0097898e20342223fd23f0066a0222019c4226465a8173e980d48821a2d82e2a2ebd0c4a2013500f842f4194e9520039d239d91cee8d86036201b181b740730036d0408811dc9d2618ef0401473321cd91b0c06c9036101cc00db8081e44772235808d431de080285c547ff870513a7e1d38063da1b1811dc881e439aa39dc11ac042a06c784590194e8fa74384018040bbc055a030d265c43e543ffc3f187fd20bf4063e42fa239991b0c1c960b8a8640432527fa91cdc873842e8036180d8c072e32c504014320219291cdc8e6f439c236180d8806c6036c81cc40d8a10220e0a223b938ea31de0b8a864047ff823bd0db28db7436e236181b1e06c90390039b80e1007360fe0a2b9c15dc07ca4e89219700c949fb205d7a2f9c17bc2ada0c809f8d032523ffc3f6a851103ce27ee0229a1f2a0b8a9d124fd9185a87ff8f56862f1f01841b0a86831282fd863f42f9c2ad419011ffe1faa462707e3032542779247a271e3e7a08ef436ca1b691b6c8d86036201b180d8406e9070f0389c0e340e6e037081bb00e520dfe038f07e38297418180c3491cc098d0606030d27d182b341e44fbe43ffc144c3d5a0b8a86404613813310994865232871b870c3506b6435c233380cd806780673023fd23f05f6208008401432023ffc0ee00f7603f083efc1f76875507c787a9915ce09bf0ec3215783c769ee80fa781229170c9d534f7b210d40878065e05bf2325818bc1d87440f223583dd20c06020f015300c329b73020622cd91adc8a77057d219a00afc479208f285c54613816d409101f444ca184ca830d21595232435ba23f0113608f2864042da812200c9484cc428a097e822a8117408bc077007bb01f841f7e079103aa83e3c1e9c8fa642bb026f8f95c2eed09d08d67466b0d278200211e13e108c460603029d83e1a9b86030d21ad91adc8cce0334019e00d4206a403530359811fe8b0642c0a2eed0b5c057c42c68163812ac1ee9057321118206430183e02861a428207c08ef3c761c3e02850403020779d0c3490311aff0478463fa7ba40c3286b64667019e00d7806c0047fa77f4647c31fd1bfc071e0ea9a14b9170c8c96028682dbc3dd206194eea046b435b46ce063fc10050c8088ef436ca1b691b6c8d86036201b180d8406cc037481c681cdc06e106ff01c7812fc852e428a0135809aa064a42da876150914843c040f2153011ac215e08f284860285023bd097c86d946c306e98cb09e6b832021c780e7010f1170d06404f07078bd3c42865018f70bf70c7d0479432022e190912090e05b3016d40a5c9ddf03172192912bc0a26323911f8364104014235010a409b2145a0c8086d946db241351b0c06c6032f039b8cec4100508f285c54320223bd11dc845c022e8243808bc081e42e2243c108d4071c4363036180db00e5f039a070511b740dde037e018f93c0e85ee0ef30192028b411e51bfc8700436301b241b6c0e3f34cb04014f3704451357006c6036b036d83c9088ef4ee881034358e231a08f2848602449942823ca1901090291144d5c036e9225406c6063da36181b6c0716038e023bd0b88865005878b6e823ca79350d8c1d53448702d9811de86da436e21b100d920e5e039b1a3f86db0397c0e6808ef4ecb0c7b8200a17150c8086c506db0397c0e681c14440f223bd18f685d003289d48823c21e650c0c17fd030d210e80d6c8cce033c023fd23f00444112f04794f1321b181b6c08ee4248812480a5c9958170d047946ff01c780a5c8927170d0479487d078450d8c0db60d57023b90922052e437f21c010d8806c90717038fc16dc2e1a0c808dfe039c19fd823ca1cd10e6c86c60364837f80db8699a0b8a9e03463da1740317411e538289d3f0363023bd121c754e143e77a20c80864a4737276bc737c11e51ccc8734439b236180d8c06c90361036e80e34071e036e023bd11dc890e0e93154282dd065a83111a2c8200a23bd11dc9d260ea327758109c136608f286da46db21b100d8c06ec038f0133109102e1a0802842911bd0619432d2490435b411e511de84ec063da39991b0c06c206dd06680240c100508f28469046b012051b7486de46c301b180db206c50c35081e823ca23b90db28d8606dd038781c4e0481457d016f02cd416f00b348584170d0d86036201c701c6c550a0802847946fda1bf91bfc8d86036201b180d840dba072f036d80e6808ef4477231ed3a90081e44678120508ba045e0c5d08ee436ca36180de40dee236908ef4ec608ee8cd001174240c11e53a4e408a11dc91f509eb0c2634171d803a631baf0f9d0640432417c888648b878234011a8e91c17a017ac0bd7030ca1ad91adc8d6f435c233380cd0066a0336019e00d420cfe0342033983aca8400423c22198086815c60c8086de06ff01ce03ab4192a23f0040044bba27bc089a89764226210443222843812af188e170d0479423402898090284860a5d0b7702a60b378320237f80e3c07380297243ec5c3410010aa88414097908ef4e9308ee845f822f83174100508f28481446f211701b5e9a42103d05c5436ca1b711b0c06c9039001cd8e08c17150d8486c846c301b241ccc0e4738230c7f45cfa35791abe8cce033401ad81aee0619432a863082341cda8200a11e511ac737239b4207a080284794320273e10af21d0d040f2233c11ac0481448701218170c852e432f0b7e887e0b86836e274050d9205fa039b063e823ca190111de88ee445f81170090284910249014b9170c8ca616dd05c5436ca1b711b0c06c9039001cd8175e8bf60c7d04794c8d9c7482e2a1b090d908d860364839981c8e186d0c7d0619489a8d6f839a070510bf418fa08028479473721ce10e728d86036301b240db206c506df823bd11dc881e423481170240c11e51b7411d921a10546154f0479436121b151b0c06c6036c81b7811de88ee422f011a4240c21bc2b24100108f08fff044f8114411f6075803b401da90ed80ede023e06ff80ec89cb70e5c1cb684fb075e8df9077082d407708e5a219943b8470240c3286b646b7235bd199c06680335034380d1a06a106a781ab41abc06b406bb01af00d800d1606bf833b8173e85e60e3887268e1147224767c31fd39120ecf4e450323d192c077043af2190118dc1bcf4e0a22a1c0d8c1bd8439c12358e44077082a48591823ca6f7d150e1c77032d214340ebc8c6e0dec270510b7806c6036f037f80e3c0738384919cb0a5d0b6f0dec075e846b081e8477a43c1121c445218fe8c5e05eb0708938d01c1c0e108323d192c70ee18fe85790e2aa195818be075e457321dc1088a1c14475b225ec0d8c05110df1037f80a5c875a42811904823ca31fd0c808c8f464b0181038768b1f43b821d7916de1c144363037f81c5e071e039c02e190c9485ad0513014b90a040489064f26fc45b743ffc1d9e8b76057321100088a0eb64e17a1b181b6c08ee446b875e823ca19010dbc0dc706ff01c780e70064a428a02ddc2158052e4ce584818e070756858fa1dc116de1c1448790b878320219500ee09c14436301ce021e091fc222905c5439101cd0175e863e45df0c7b824c813e4d1a42ebd1b0c1c820932225e3808061a435b233381abc6242183c1bff46bda19a80d606242239031fe37a00b9f46af21ac1199c066a035b035ec36ec186a18fe864c064b858084fb875e8df78188063dc11e51ccc8734439b236180d8c06c906dd01c780db80b86447722d988fdc1d790c62865437771bcf0ebd06290230031ed11de8736436486dc86370235c166e88ee4713a361836cc1264238c43c85c341834da0c17150bda8591025803b3d18dc08d7047721b650db88d86036481bc81bdc0720039b013d5175e8c7b431409c6863fa2f5c18be0cae026883b3d1d6c88d70288823b9226468120b64329e0eaa6e861af6323e08009b3f0db9818650aa88aa7435b21518199c040c46af014e85cfc100118fe9b6f45fd817f8185e86b646b7a33380cd40666034e01551154e85462489040048fc06601082411360d788d7b4667019a81a6c06b6035806c8830cc19990cd28cce033501ad831ae186a1af606b135990d36434e26cfd199c066a06af01af01ade6b320c328c7f43021a2e833326d40334c6240617c151490146d5c36be1b6709218186923c086b642a2913f835e235ed199c066a069b01ac0154e8545173f1b594921a1af1199c0d360537055485371194829d12378da381810180c0b9f4da6035790d608cce033501ad81af66ce618fe8b9f4358219a81af668ba18fe9b414306017a4154e91ca1a6d1b3f02a28aa7869b21a71199c066a035e035bc248618660c1a0c1e3647091f11ff040142e2a23bd0db286da46db236180d8806c6036101c801b2c06fa06ff02079175e852e48ab041d8d858c8f82aa26064553c10010aa89b1b4209051906af410010aa88aa7481901048173e844d42f483399233018660ac41552199c066a06af01af01ade6b360d788d7b4667019a80d6c06b02235040142e2a1901184e081e4cdca10a4109c060004d7a12f9142c064a432e9af486139af4861386bcc35d82e1a08f285c5461382de8124c1a04025f19fa82d8857a826d21361109e1122080285c5461382079175e89c602fe06b780a2c84b609eb04b5042ba26b82fa410050b8a858a42c4a2f1c35a4048a441b02b3c2a0c19010ca205080c590b9f43060619830ca31fd183c060d0647a41045cfc11e5355c048146dd236fd1b0c06c9038e01ce40b888b874d2a064082d8829fc2c4c23585bf411e51ccc9aa7222b05c54320231f918f68bde061f832dc63bc10050d8a0db60477223bd119e40e60872113608f28734439b21b180d92071e036e02e1d092423ba0802847942e2a1901222886c6036b036d80dd00e5f039a0658c11dc88ef44678124808d00490046322e1d106e071c438ea36180d8806e906ef039b80dd8064a44cba25f934f40c7b431f22ef83174190118cc0cb604b789b68921866d8647c31dc63dc1005083208c642d8843e823ca375d0dd88d860362036e80db406fe0240a6554477440a8477c11e5090a04880477a171121e436da34b819561df709f704fd8776829b069410aa28661034e24458d27416c8161e064a465b8c7b82a206934ce2c66d8ce2c5f682a8c100108f0898e4262210c84bdc17150be025be097c0dde072b99fa83620d8784bda45e435b418b863dc19010a22063434030cce0335035781ade061a430ca3018c48468603ab425ec26341b1073b4285cd03433380d780c1e191f04a9097905ae193d0c7f434681af0191e8c1f050f09a68200211e1113c0450139d072046c30726823c231fd0a00138a12ce68320ac00abf15ff187a09790400423c22278113e11ca170e85c442de18848200211e1113c045009cb10c91b7509be09750640473701cf0cf3c64ad0b7846ce0b6a329e0d8c68020c808dfe039c06768297437980df009c613cf064a428a852e888a8dfb826d226bd17cc184a091a0658331d0c7f434681af0cda41818cf6c1af12314186617bc2ebe336a1af20c3491cc098905100a43067511cf0cce066f844c865f064a83340676832021b651b6c8d860363037181cdc0dfe024a214b916f40a160c95073808fe10f0823c21434336419a911ff0479436121b151b0c06c606fd843c1091214ba08f2864042448285c246a2e1a141e14ba18fe854402a8a34d90d388cce033501af01ade0c8f460f0619833406928200a10a4109c26da0c08186a199c1a46191e8c1f21750c7f4443813410d1a868e4667019a00d6c0d7a33450c7f433c233dd199c066c035b035f80c34903f239104014477223bd119e404e124e04794320212440a2a08ee436ca36d91b0c06c6073701c780c9485b2170d0478463fa1814191e86bc46bf233380cd8068a067b823fd08700505130f069c0aa90400435b235bd0d708cce0335019b00ccc0678034e03398cb3c323d21a62e7e0bc02ebe107e11321ade866a034e181f88fc044c84678223c24a42e7d1abc8cce069b181f8206247e0154e8420089910bd031710ed823ca44510d8c0db604772124809220b874297238fd0d921c0213ec1eb6092214ba13de3d3a0b8a855945ef8ab78c9c0401823ca1b090d8a8d86036301b640e3806de0477a62382e24132909988bc60c1108ef489910f08200a16a411de88ee45c3a107011bc8b2e0ab30419041b84ca8320236e91b768d860362037ec0e380dfa029722e1d0cbc145a08f286404362a46cd0d8c0b77036f01ce021e091fc09030400452f814c031263dde227c615a138e13b60db28db6436e236180d8c06c90390039b80e3c073630e50400423c219980cf01801081904004333035780818985602210454d2272113208740606098d0cdf4338a3399199c066a0336035780d780684035c0490c30ac04bc4bfea186512ee8bb702f50b9f83832383d0e108d8603630363c0e400e6e038f01cd4c3944350226c17e4553415e07bbc10e8263419e10cf48cce0335034180d601856097911de0ccd044d421c18128335035ec921c337d0ce48cce066b01af00d3212430a4305ea0c3306664334a335d199c066a0336034180d6c0d7b0358812f124860b9f45db861a8200235790d628cce03360337c19ae1820089b06664334a335d199c066a033601ad81af606b10921911a86fda37f90e008d86036301b240e400e6e039a038fcc394337d2ffa8cce0603114e82ff0c2f84a7021b82e9412f20b8a86c84c46a1b2417ec05fa07238baf82d682bbc985c17e40af01105154d060d173f095e09db090e090306c24362a46cd1b0c06c6073301ce0240e43c20bf21d9209028b7723f918680801116a1a0d0d5e4c2aa3338115e477e22721a120844103208e8923a0d0b0400449f01280300c1dfa167c0b3f1f3d05c542d401711170e920742fd02fd85d7c18a05d7c16a8117c23be0ccc11f208190678433d233380cd40d060334825dd080084b2084682e7d23ce10320c6c2ebe11ce84744232923985f713a3823c235790d608cce0335019d40cf4610618fe8d5e4358233380cd406b606bd840fc239e435e129c103218fe8bfb02ff0618847fa459c08ca239e08008478452f814c00a64074803b101eb81dde8f7747bda12640aa48d36434e233380cd4067806a7819c411fe844c42328123858fc19d5227c6026089a913c4443182082ed061a8437840c820021551154e980d429c82a3c816c2ed80bd22e7e0bf210c30863030bd232e41f60898844d48290110810dc42aa0aa88aa7429c02a385cfc2fbc0bec2e7e2b001a360c0c043a0226a13152b6019c2088223fe08740499089b06100f350cdf4673233380cd806bc035c12df86270ca782ae856a8a08a2b9c137c040142e2a5b5d14bc0a660533814d0175c0749076301e141ebc0f8603e3010380ba20ba70b9f01de12fae158a0f2b05360920215512486916f1a6d04440899064044bf85ec50c680c6e0be3814b91bf6870046c301b240e340e6e071f819290b6a550a09c00f374bc705eec229a07bc42ad21c191c1e8d86036301c68aa1c1901184e05b402da819291cdc8d86038301c300ab415ea08f2978d42da012200b6a0b7f0bcc8309c0a5c8dfb437f237f91b0c06c403630389c0dd80729039a016600c100c7b493ea13a8267413802f1c063e4733236181b5c0dce06f70389c12dc059824f505f52e9106404bb5a39991cce873446c301b100d8c0dae06e7037b81cdc06f5073b037f80e3c052e45c3213801e6e896e027c8126409ec88c7023722ddc0c9484450b812113108aa0671489e8470863da18f9189c05f50320213e42e90052e46fda1bf91bfc870046c301b100d8c06c906d7037b81cdc06e1071f81929170c8b770237049f5093204f644eb012c009148977421a81a112272113608f084e0079ba430c11fe888e0287041490c20110219bf047843202309c08ba08ef436ca1b691b6c8db7436e236180d8806c606c781b241b9c06e906f7039b80e7806d0037081bb00dea0729073b037f81c9e0736029725bf909c00f3744bf025b82e04064a431a031ed0c7c89e7427b217d417ee84ea04638235c2186057903df223fd23f006080447014380b7204cd448fa10d42b0233ea189c05b50653a132027841901184e07954b79a18d00c948c4e02da8329d091485680c1506404613831ed0c7c86200627017d40c9486540b730122910fc857917ef0c7f42d682dfc197c8606060b830bd0d6c8d6e4667019a00d780d7f092184374647c11e50b8a86404613855042d0c85b40244016d416cc090e05bf85a382aa212de436301ba80dda06f106ff01c340e540738073d814b90c10064a465f25a642d6088ef436ca1b711b0c06c9039001cd8175e91310c7d05c54613813850c2204d402bd22ebd0e4087214723236180d880d8f0733036bc1bde07140388018f909ec8afa02aa81660237410050b8a84e004bf053b8099a8baf42560391d103c86c90d91040142e2a25180948129349312237c29801bd2080285c54b3721278128c0947025201d040eb0078403c301e380f2005d40949a237c284086c60378837f80a5c94cd06138506c270c10050b8a86404b26239991cce87344a8c836180d8806c60361036980dd20dde0390039b80dc206f50378837f80e3c081e45d7a14b9170c846102452106809e08c4e03252197408904d3e080295f34b20a1174203288ef436301b650dc40d860a53108a8200a1901184e162a42bc8586818f6863e4627018a42ad686c6037101c340e3c07380a5302e190c94881e45bb81b092afc584a2c4895514b0d2313818fc85552c230c27063da18f9189c06290ab5a1b180e1a161142aa857a82e2a309c0c6c155145d7a31380e408c7e46c3160582e2a309c2bf69604431b05545175e8c4e0390231f91b0c055603930bf78613831ed0c7c8c4e0314815582ad6857a4363070d86138510d296094d00363018f90e1a05fa0af5040142e2a19012a928c4e0314855440c7c85f50ab5a1b180dc4070d038f01ce0170c864a45b78195016ee157e05d7a1c810e428e4746c301b100d9206d906d7837bc0e0806c8054f82079103e04610ab6a122911de0556021a811b809ec84b00add011e118fe95af44ff014041ddc8f27427c8181812ee95b1098d0400449f012800ee4877e427c81818097484c54683a19a068b4100118fe95a1452f81f040f880eef47bd24c7909f205ae04bba323d22de341a18fe95960ac822fec0bfc0750076b81df10fa88c2f48c51328875301db81df487d5499421264a32456302b128e7f4ac50e8683ab21d6909324ec62afe0ee7430304ec50a4011f8430d2462833c4225d199c337e0932544a080285c542fd017c02ada081e43612361d1b0c06c4036c836bc1bde09e7427b2275811de11ba184e04612893040142e2a19010d8a06d8037c0387c0e2a0722080c8207915f40baf4230817e80be00bdf027b211b90b308b770325239b91b0c06e00386144a82e2a19010c680636032522ebd0e7086c60e4510ed463da1b180c680c6e071b81c7816fc2e1a0b8a85d002e9018a02a720c7b431a04adca98410051ccc8e6746c301b100d8406f5040f211849c4c10050b8a8640463f242f40bc01520040f2118409e086f4437b236180d8c0e6e073b91c7832021b090d8a8d86036301ce80e70471e08028e664733a36180d8806c2037094a78200a17150c8094a44a668510d0d8c06e2037501bb41bfc071e039501ce01cf6052e4270025f829a014df4a7702e19294c081e43612361d1b0c06c40733036bc1bde0c7b431f231380be012c90c950401423ca1901184e05b40244016d416fe064a4304044c4099a863e42560422c7334100508f285c5461382ebd29608e4742da012200b6a06c9030401b20099a84ac103d0634031b04adca58410050b8a84a204a301290284086c606ff014b909c007804a5e239991b0c0dee0932a31b84f3c19010e7014b2431a031b80c9492654627036180de813ba0c7c85f52297040142e2a510d175e86c60723a1b880d9206c8040f211840878122a080285c543202309c28421443436301b500dc406ea037801bc41bfc070d039c039ec097c052e4270a5188175e87204390a391d1b0c06c4036481b280de80e6606f781b20103c881f0230851e00914841a0278231380c948634031f217d4a37411e509100b7f095ba10750c680cbe463da135009d4279e080286404245210d4083404f04627019290ca812fa46670337c226c10050c6c04b40a23a39990e6a8d8606c781b081b5c0dee070f0389c0e10081e427b2118408dc944d0a25217e82ad42d9816fe0afa0b310c270245221e82bd417150c7c85ee0224134c8200a17150c808c2703628365c0db006f8070f81c540e4407340876a2079175e8c4e0314811840c6c0afa031f217c00bf409e7427b213a808dc841d42cc221e816ee057a43252474038644ec477f41b600df009e644f3a31b823741901184e06d4037801c780e5a044805c3226dd0cba184a0802847942e2a501d128c04a4092a24a4d0b1808df24d5040142e2a4e8114bc0a66053381d241d8c078507af03e180f8c05d105d3826fc27440778424c82bbc27e413b10f2b13e6439a21cd50d8c0d8f06ff01c200a5c8559027001ef1229a3cde0c8093bc09dfa36181b5c0dce06f7039b82790064a431a018f9279e85594707a1b181bfc071e029722e1d09c00b7704b7127a861382fdd22960e4e479ba1b1809c0441e184e0c4e02da831f921e086c60707839380ab22fde1bf6052e427013a18320217d40bf2063e463f21ef10c680c4e02ac2192923a01c1a0c0c043a0226a337d19cc8cce0336035780d7806b80921818610c348bce02fc0b9f890b123488a58f378200a11e50c8092c7432a019200c6812db42d6816d009100b66048704e210c500c7b492ea399d1b0c06c4036101bd4103c84ae09e1040142e2a1901184e12de436301b500dd406ed037801bc41bfc071e0395014b9170e8608026e02dbc16ee065d0224015d0269693614477a1b650db486dc46c301b100d9206c206f7036580e040736040f24a0c63dc10050b8a934f4270025f8099a84ac040f21b091b0e8d860362039981b5e0def031f211b80be013da184e04be0270a12d04dbc10050b8a8baf439021c851c8e8d86036201b240d9406d90733036bc1b9e0def0364023bc18f6863e440f211b80bea081f027b213d1096004ea04b72107509c005350976a4c791e4e849926170400423c2199819bc06780206223fd08c8054a022308468200211e10932130f098224c39199c0530029881d200ec406780350815c1088823fe26161dfa26088cce0984a181808744c221e5e4c1e23522b3a0f300e8603ad12fa833f034180d6c12fe030d214784bbc1818180c0957027c84bc8200211e118fe8666033c01af0081888ff49218323d0882060408cc844c877701df01df40ee74577810e80c0c0ace469f234fd199c0668035e035b82486186a0b8a872209460baf82e2a43c10b8886c6038e21b600df00722039a040641b0c0c7b431f21cf00c500baf42f8044c509ec8b7708dd0640495504adc21e085c4494e21b180e38871d431401cd01b0c06c4085e839b81cec471e0b8a864042da819291cdc873846c301b180de80e66039102ebd0c5049e608f285c54320217400c6c129c42da012200b6a0b66048701929251886c60e7106404878217110d8c071c4876a3618189c0e6e0c950ee6422e823bd24c4908c0db505aa02d407798200a17150d8a0d97037c038180e6810ed440f218f90be005fa04f3a150009d410760db006f8023704f4823704f68200a11e50b8a864042da8243809e084ae02f00207918f486c5431a01b180e70192a24ca8d86037a01c702054498a1b5c0dee023709e68200a1715094404a409db0bbf083b047942e2a1bd00e380e6602e2231f9121c05e009e10401423ca171509440946025201e2518dc09e746f721be11b0c06c6037a043c1121c13b614de103218fe866021010cce0d810aee0303014d88ca431ed09e2277a115e11d219ac33be08cc0459215505460819065d16fd0b770c95047942d504888241a8c27036ca36d91b6e86dc4826a36180d8c0d8f0364839b821e08e4f039b12178613836e91b7e8d86036481c700e4c0e66039c82e1d0b888bf7240f047942d4815650e0c870846c30363c1b740db70477a23b908ba47ee0c0c186a0c0c0d6f0c350640463f218f90ca00cb70c9505360aa306bc44c72333834541b091b0c1bd20b6a192a08d01206131c866a1a2f0478424c024b847fc1b651b0c37ba209a23ba08008c7f434683578173e907f05ff845e84d3431fd17f605fe185d04aa09790d6f489e88e6869f81ab00b602b3a16cc1206223a186a0cea11d2199c0d0612ef05c44865064a85c3a16f0240c11e50c8085120513012050c948dbf4364873986c30e6e83028c8f84c7230b92062345a107c1032199c06bc03020c8f8653864a823c235bd0d70866a0336033b819cc04744483044d820024318206410010a6005310308011140c3290340ae309c609e906c24362a36180d8c071c039c104788b78c8f86b7a19a80d0812f2089a8d3f4334067086dd21b791b0c06c603888387c8a6436e90dbc8d86036301c441c3e0afb0b1311970c35066c0d7111540d710aee0603015512238186a0cd034fe18fe8c1f083fa434c647c1a341abc107f134d0cce0d6d0478463fa27fc0a021346199c067822cf040044138104808e8913a089b0d8743620daf82ee04bc86670675841f84d186670d0e8240a14b921e636ea0d3c866c034304bc8667066682062119047fc333835e4323d0cd835fa09c4273a0d6c8cce0d1b061002ba8619823c224bc092c23fe0b8a85e222af05f90f9d0f8f03aa81f840f220f7607df81dc00f9c914f1e7d113d1adf0bc7194f04ae0256850c83360ce68200219a40d08108d0819057822970d5e173f05f922970afb0b111068083a841f519be8ce64667019b01abc06bc035c10af8338a446c553c2e7d199c357a0cd433ba0932057808990cee4335067183202309c8644303c653c19a80d0825de0dbc12060d8c36da0b8a8bde02f70cbe8811023bd138e04ee118d064046dd236fd1b0c06c906fd81c700e72052e42e222e1d16ce43ee0c328aa746b7a19a834e440f45cfc12f10c34868443350d6f88178481823ca19010dbc0dfe038f01ce021e0848145c3a249c16f4052e4653064a86ff052e8553a25dd0d3c866c0d0d0cce068701a3412f4269a21da86c621e1065e0a5d065e0c950479432022de8124e064a4297239b91b0c37ee0d8c1c7a16f4192a0e3c0738080805c482e2a1c880e680baf463da2f7863f411e10a42848c08e1057a0b890400423c2103111fe84200497044c82830c9e853705658200211e108640866112d0c7f481f8420030d410e447fc1ac10cd435ee0a08139608f2864046dd037181cdc42ba0c48327a1cdc8d860e390c9f0c1306290eb90c7f43332430083ac31fd0cf09068466702fec0bfc406a0b8a85de02f08c7e850f04d1881f818652108851906bd21af90cd00cd6034701a24818440fc844c12050c948469028a849482002401423c431fd19be8ce64667019b01a1c068d06af01af00d70103f084804245173c0645084ba1464827442490c0c097a0222818404d341840617c18408424100108100ea6211304b112ef06c40deb0d860361081e863fa42110bfc107f48208c8f863fa30bd0c328bfb03308c8f863fa17f882cc100108f0906b02062110808989052024c08ff863fa19990cd28cd74667019a80cd806b606bd81ac482f411e120a0105211ff0c7f433c219e919ee8cce0335019b00d6c06b006bf040fc191e86610820818650c1c2e7e088a113208f28936024e0481823c2411463fc24b8110e113209300436089b06100c3306d946db236180d8c0e6e038f040405c3c313c5d7c191847fc11e118fe847e191f06610301061a83300307c30cc301830d423b911de88d6045f881e830801114185e8572435b23338350c14e82aa419a06b7425e8268c36186dd42e7d081886b143360cd7848705c486030c2f86c301b180d840db6040f22358477410050d8a0db6040f211a847741a85199c34fa1b0c1b0a0d6c30be080286c506db023b911de846a045f081e850f0307c4d3c4004320410050d8a0de6037b02079138e08be09db0400423c21e84081888ff4334a19a833d433180cc8192a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17817 21912 == pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17817 21912 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩, ⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩, ⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 9 0 (by decide)), (sz.scPropC 10 0 (by decide))⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scPropC 12 1 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 2 (by decide)), (sz.scIncC 14 3 (by decide))⟩, ⟨(sz.scPropC 15 2 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 2 (by decide))⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 19 4 (by decide)), (sz.scIncC 20 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 54, 65, 77, 79, 90, 99, 113, 120, 144, 168, 193, 206] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b32 b38 b39 b45 b49 b56 b60 b72 b84 b96 b103
