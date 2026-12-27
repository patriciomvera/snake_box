import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9866141827)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603766799)))) (.fork (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 113809185431687)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 120900256527653245146988680)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 48929945346057)) (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 1384489) (leaf 31338833174565)))) (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 31338833174537) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))))) (.fork (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384938639) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 134702322573461) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768226848834)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127008023044231) (.fork (leaf 1646665) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 112713566560397)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 64327672078421)) (.fork (leaf 51133264076821) (.fork (leaf 64327403610181) (leaf 64327403610133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332555800657) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15369789603) (.fork (leaf 15504007331) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147497805479605312215908520) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 149311710749391465442230446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599003)) (.fork (leaf 17114816731) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4276537)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4325727)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4309359) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4440469)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4555191)) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (leaf 942091)) (.fork (leaf 1138803) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 942099) (leaf 1204339)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201489432) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 942115)) (.fork (leaf 1335411) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275231272) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543666732) (.fork (leaf 98967723868206) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 942139))) (.fork (leaf 1532019) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 942147)) (.fork (leaf 1597555) (.fork (leaf 112163608428616) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 13422714952)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691150412)))) (.fork (.fork (leaf 942171) (leaf 1794163)) (.fork (leaf 37716295688) (.fork (leaf 37984780302) (leaf 38119047188)))))) (.fork (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39864483934)))) (.fork (.fork (leaf 39998783592) (leaf 40401535092)) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879))))) (.fork (.fork (.fork (leaf 42149421623) (leaf 5227125)) (.fork (leaf 42954826297) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5390985) (leaf 5407371)) (.fork (leaf 5472915) (.fork (leaf 5489301) (leaf 5554845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5571231) (leaf 5636775)) (.fork (leaf 5653161) (.fork (leaf 5702213) (leaf 5718705)))) (.fork (.fork (leaf 46981849669) (leaf 5735091)) (.fork (leaf 47116083781) (.fork (leaf 47518786119) (leaf 47653020231))))) (.fork (.fork (.fork (leaf 47787254343) (leaf 47921488455)) (.fork (leaf 5882565) (.fork (leaf 5898951) (leaf 5915337)))) (.fork (.fork (leaf 5931723) (leaf 48995361355)) (.fork (leaf 49129595467) (.fork (leaf 49263829579) (leaf 5939787)))))) (.fork (.fork (.fork (.fork (leaf 6062811) (leaf 49935000141)) (.fork (leaf 6095583) (.fork (leaf 6144741) (leaf 6177513)))) (.fork (.fork (leaf 6226671) (leaf 6259443)) (.fork (leaf 6308601) (.fork (leaf 51814277715) (leaf 6341373))))) (.fork (.fork (.fork (leaf 52485448277) (leaf 6406917)) (.fork (leaf 6423303) (.fork (leaf 6488847) (leaf 6505233)))) (.fork (.fork (leaf 6570777) (.fork (leaf 6587163) (leaf 54633194075))) (.fork (leaf 6595163) (.fork (leaf 6677085) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x15211ffeda7e6d7aa27fcf74c1521b4fcdadf429016bb912f6052d0ee15a7e6d75814b078f569f914ae270f43d4369f91dfc0f6f03df01410140c079860bd07a0ad3f214b80e82075c077f01e001ede0f7a03df16a88ace0845d2d3f36ac43dd2da7e6d5e01dc10b7c0fff6d3f214b80e820e8603ae01d781dfc078007b781ee01ef407be201c21810182d52d21ffeda7e429701d040eb80efe07b783de80f7c3cae460b549d87ffb69f90b2a059607bbb6aa1b4fc878003dc553182ac169f90f0007b809a7216f2910c1521b4fc852e03a081d701ef404bc025f02a580a98054e0972234191a0e868443350335c0cda06900697036980cec0d360365014100f308a0603d027ba5176eda7e43a083bf81ede07be0939d7198200a15210bb8da5a44c302638131e04c8073701ce00ea20ea6077f81e081e1e078803c5027ecad7c897b097221a110cda06ca07ffb6971165c0bae0783b305c3d6e05050777a49ce153cdae59e729c76080284966d192104408240877043f8110009500e67073781d080e8a0e9703a7027ec0c845a3e29af952740e6a84c20296968fd0b7c059a2a990461ab3656a287ffa16540b2c0b2e03a4a3a3da846902e438ea1b981bbc0aaf08c30fff6d1321d100ec2078107b703e1c0f8807c604fd94b39165f5c5e176e864c6cf2a2f18178e0c4e031401948194c074d03b401da40f9a09fb022e81521b3e6897704bd025ec0a98054e097221dd91a0c86844335019b419ee0690069f019b008008fff4321014b4a6c607c9459715e610b6205b22cfa2181050ca439a03ca21eb9379a16ff13ad05b12fe90fff6c5b83e5d0b2c2b274302167acb3ce1dda0a0a40ff03e4a16ea072414b416f73dd2b2dc09fb02a423ffdb362859502cb02cb8165e59d12cecb67583bac1521b3aa8e9f44bdd9d282a43674912f7670a0c85673e0ea40f0eb28759ca4763214140b740556aa7959c16ce3361d51f0d67160f8059c36cdf8775acdf961d4773c1f20b0ea3e3a0a90850528eba3c9d0a4c05ba2a9e2295c4e208a06028201eb50f4ac17a0f3b53cd2c0a965fcb34a874a03b281f0820968774428281b19a7083c9a080084956cca220580878043e024f039981d2c07344747350050a0a05b6039cb4d8d14af59520c8459732cc7a3af80f6d65d20a90d985475b83b7d0a0a078e5cdc214980cd406a82a83598243b31501c3b1552741dcc8775a80f040045dba1034130e04c4026301cd80ea0075203bf01e1a9cfd52743b8c11881ccc075d07671527474fc1005092c890f2c9fa1198119c094e073301d480eba0ece04fd83ffd0984594d42ca81658165c07644763214b40b7c0490437921bd10dea86e603750375c0e3a072c03868395dfad54d7c0c84052d2ca287595138c566742d8d54f82df01416b5fc3ffd0b2c0b2f2c5b87848321014b40a908fff422e81308b2228b7e074b01d981e1c07bc07c3027ec4de489c62c8a22cb80f9085be05030eefdad7e87a5454b0153825c88d06434221a150cd4066d033701a401a5c0d3e033601a740d94069609399323c84d6c62ea6be566c42df56bf87ffb4d8cb20a24a94597027ec47180505039c81e381e4c535fb0f5054845dba3ffd138c09ff2c5b212f012f40a9602a6015383ee858f242f203a1c0f6c07c2299622cba9afc1001176ed8bf2c73a261c0988073603a801df809d09c7a25c90400424aa3ffdb1b8843c021f012781d1c8b2e24c8a16c6b2b43ffdb1ae8b2e03dc95e5ebc9c12550c988fff6995a14c00a620eb7064f81ee59322d55402d890e681e9ec96b426504b0d2128886f030b02759381e0daf0317188883a501d940f0c0f8f6c5b81f290a08496c0f390599b0eb054847ffb62ad0e94078603e103e3dafae8b2e02a502a5e4cac15211ffed7df2c4f21488148e589f699621ea50f608b2e216fd3adac2cd66c820021255b1328816024f566cac4b01ee41efd59b21ffe8b2e060b94eb50b62587c61cd01ea5302886f2437301c081c1e0a0f02a43314d0994055105030af400f4287b0453f026b8808accfe09d1566c475bb5e99254b2618afbe49762037d69f82a423ffdb042852002a7161850e94076503c301f080f98064229b183e3d165c104b4362219a80cd23621930d05486c27a1ed81ef606422c2c83b7d0a4d25da0a908fff426114d8c92ec87b9452382cb8a756d8401e9f054847ffb60fd0f8a0505078fa1498148e0a4e03b8a1ea50984532c4597147e10b630e6a0800d833420501d340c840fff69b183a39165c4b426b33a16c658e41521b058582a6befa14141ddc8a4ea6c70fff4321580082a421908b048890f02931605696956088aeb55f6aa6c759b2af9606422c029501cb01a581507c783b991d1c07b9078301d8ac09c3ffd165d4f3a1ffed49d459703df849528556acd90bb745e301d340ed0077643e4b03d50a0b03fe1ffe84c2029695ff10e9a5363207aa1f25182e5aea080084956bf9a1028102c049e049f14d8cacd92d0aafae575e024aa3ffdafb889c62bef95f911d6e07b6024c812700f729f74059735e987ffb59b11efc8b2e2bd553ad87ffa3c19165d548247184976028281e451e3f5a7e092a864c47ffa2dfc0b80076503c301f08a6c60f8f45971261c2ecc15211ffe8977025e025e812f60a9602a615ee10f0c07c203e601dd10c84052d29b183e3d165c57ab930d57a943bf01ed81ef60edf47ffa19080a5a5363028281ee50f1c8b2e2915216c661542edd1ffed79342d895e5d178c0bc703a681da00eec90394342219b40cd805be03e4a2cb86c245aea16ee0fff69e6a2cb8f37d5de40c84578c03b501cd08788d75daea5052d2bc312d08aea486042baf57598200212551ffed77b4205020580878043e29b183a39165d5956aea4d75e3ee90bb7432622f18178e074d03b4017800ca00776481ca341d0d088cd7033681b440cd80fff4321014b4a6c607c9459705ae93ee81bcd0c4110e683d7414b69b1c12551d3c0771737354daa6c71f742ba988e301ffed35f459724a99cee8734820023ffdae928817074f34d7d0a5a0b2e29b18762820021255176e8fff4250234191a0e868443350335c0cda06900697036980cec0d36036515cb90bc80405020401dc50a0a535f429684045165d4cb21ffed7282a6d08e30a6be8b2ea5a5040045dba2718ae448987026204e887ffb4d7d165c571805dba1410140c0f3647a33397e636c155a884410050a9085dc42ad015700aba055e055f01d101d7e078107b703e1c0f8c570744bdc50987ffa27eca582d63f42ca816580f82c50942a435bf10a4d12b20c84050503c835bbd0c08127342de0cbfdadce052a03d521ec5a290cdaa0b74059c2b7381ea90a08079a6ac2828183d1419350c6c56d8437b237b90df086e606e78375c0e2a0719072f02d39879e0b96195f06362b6822e5c113e5360458f238b90dd21c4a092c864d5396a12a90dcc05d2022d01c540b248b4e4713a1c51172c0dcf037481cb40e350f420a5b54f2130c0e6e039c01d441d4c0eff03c101e200a0a0eef42ab15a990c840fff616421810ad54859603c2a16f1b49d4861a93a05b1209c8ed687ffa3c1d97ea0c178591563f2b38092a51ffe8b2e2a6db4e790b623704137901521098456821dcba141473ba981461cd018100de4878c5e3181b980a6a0702070782a7d141e053e15e801e3514fd1f0e0a90854a1dcba12590a0a39dd61cd06051a6dc8481030201e310de484a11e31901140dcc4c380f1b0fff43dd356f9165d4e320a908fff44e3027fc0b71598ea75a0e8f074701d8a90d41001092a8fff6b29a21dc0878043e03a081d101d2c0e8e459714f110984439a28a68e7b8200212551ffed63f2b1e2231808c80e6703ae01d98125e093603b127dd0165c53c442611590087623b1e0b0d4b661ffe8f7f459752ce82a423ffdab8ac0f8029303a3c0f9007ba03211527508ba059502cb03e394c1e849642a423ffdac0a86040939a18240c4406c84365236591b2e866a0336819b819be0cff069f01aa01b5c06e0034201b780d3c0cde0a0b902682c36409402a88281881a08f4643943391d0dcc0535037b100b4abe83d5aac06c261859504966ae303d590c6c55e12af9104042b98161b2068215440e5086e6037b100b409548b97670d04966af101ec9abc6055802a88ab540c800649439421b980dca402d025522e5d9c9c19019bb535f2165417711ffe862002ac8155025f8cf5a437b237bd0df086e603748375c0e0a072403940397c1c0e0e5e0324a2ff8184c85f402f9094dd6054863e0a11558585950fff6adf156e90e9807c845970305e034c3ffd0f748b2e25fad4d887ffa1174aae0d5b245970d87da75a8af783210e8f0773213080c8405486ac63565d0c0812734faa81b210d948d9647ab219a80cda066e0523814d409944e83069f01aa00d0806de034f0283a864c28181e8cc2ed261a81ec9ab1a8548429a9081c9cb62a7e85c03d5a9ee88604050303d1985da4c352194a15211ffe853520da331f00a844e6c4617937051b4c8da7436a219a819ae066d033481a500d380d2f069f81a4a647c15211ffea60f45970d87da75a8af70de6b4a4885a4d3c44334a19b119bc8a470291019a80cda0cdf180f836980dbc0d9725f9955541e8e85011e6f0599aaa50fff4597538585578141098541db20a908fff4231039980ea4075d03b001d511d8c89ff05970d87da71853ad457b90640a52430ec4523c2d2824b23ffd15ec551e42ca81658aa60894e03b2354c671b42b9d9725304c817412590c9ad14042e081708170e0655032b03e590a080a061c62a1834183e4c84457fcc8a839b01dfa8e3c12590c9a8fff44fd81560a9de514045bf01704170c0b87074b01d981e1c07bc07c301290094a06550793b5274a50c8775422e8fd510c081273430481410140c06c8436521e750f4a866a033681ab01adc0da6037001ad4a9e00f96430c01610a71618920b0c93aa092c85dc4326a1188129c0e6603a901d741d9c549d0a81a1bc90dea86e606eb81c740e580e57081707c79629427ee5f7c14b00a5a3b5e0a908fff474301d780f7007704296950090b6254b443021532913fe54b61e3d54c74309152a43dd43c796ba6d4a9201924e250cd2866c466f24f200cd4066d066f81e611b4c06de06cb92fcd9b5c56090985015aa95c858604fd952bc79961eeaa5247ba61eeed4a603dd227eca95049cd4a670fff460b9ee9857b1528ca7063c7a0a908fff44ff948ed08ba15528065049542a423ffd121e541044e3027fc0a4c546c474301d780f000f6f03dc148ed81f039d25cdc2f2b924e685b105b381ee90cda066a03020365d0d0806aa035a81ae00d8c06de067b833fc6e7e0cdf025023378272e045d2a1103ddd166c236d6894838590dcc071d81a1049547ffb4f38a82c502d5ce92e6e1795c927342d882d9c0cda066a0302030380c1206c946cba33b80d080d16034c01a980d5406b5035c01b000d8c06d4036f01b9019ee0cff03480dcfc19ae0cdf0250234780db40cde09cb81174a84439e46a1b21e201e0e87855b49a295c0a54077c5ced8efb824b21935a59c543042e081d31c62c3ffda8500504050303cd91e8ccff00617b9c5aa13350903a4d475d0ec88b3602ab4e36824aa1521807e0a9f5cd301765173e04b5114a2245d14dc4bab08e5055a03a281d800f040f8628a70f7eaa0307ba40a0a0eef039d01d501e4e079003c8a155a9b1d4f390b6a53ba07b7827ee91dd4fe510ee0e6603a203a581d1ccb4244e351e9824aa15211ffed3da44e3027fca59c53de29f1a24d81d3c8526227fa33fd0d02866a033681b040d9006c6036a049ce081540b40c840735074f81dd68f3c1d141d7c076007c35200a037827eca59c53d05b8214f450a580612137927058753d205874781d8a90442bda9e24152112f60a9e039a01dc80ed40edf03ba03b5a9afd4e44a73c53b7028283b5d1e3e0eee075381ce40f1d481e130c0eff03c1538d82a423ffd13fe53ad44c3039b80ea20eff03c1140b476b54ead0f6d47e208008bb769152261c098804c6039b039bc0ea0075203bf01e041e1d4d8a0a908fff42da81cd01d3c076a03b883b7c0a0a0ed744ff8305c8320cd860f0c07c20fd614e183ba427ee8eb503e25f944bbd975a8b8f02c5254eca66416d6903416ca915419b5ce947b3d0b300e16470ba1c350e1c86e606e781ba81bae071d06fd839580e02522205578156086b88c96464ba18d25df412590a90878c429081e350c800907156a8c64c0954847469050af6a5a3040405dfd1b4823c2acb820021521176e8977025e025e812f60a9602a601538a6568ab6055b81d141d7c076007b783e18080a040805df01dc525c890054342219a80cda0cf7069f01ac41b4c0dae034e901bd138c0fff4321014b4a658c07102be218990b6205b2023890e6898a687a94617813280c5d2e96a24e3dfaa5b089c6299214c850eb812e4679ca53383b304b919e72eefe1ffed3070972234190d088686679c819a80cda0cdf0348036980cd806ca06df849cc0c4ccbf31cf4a6f34a6148e7a42808e7797ec8cd853cc8e7fa08008495423102318118e0464073383a790c84052d297da2bda893c1d893ee8522a42d9016c48734075847ffa60510de486e6039614b69a5c88cd703510369c0c4a86264a2c830b825de48798753064d469f836bc142e850d4266818a40c5c9519432c14e08763b2f7661550ec83dd226f221e2275946e094b4249528505a28139fe42df4bf18200a15210bb8855a02ae015740e8c0ebf03b081ee00f8852c144bdcb56a944216c4a51e89c6295d14ad0a5721f060b6b14261efe8b362284a1521a55c3ffe0a908fff694903dfd0b34450944878f2b973a485261cdc2181024e686091b9f819b40cd405804364a365d4bc686840355033fc19ae0cdf052b814a8970086a2066f01ea90f62939741ad0fff460b90f0db10d4a35121f2d5a0ee4bcae5cc2018106d3e3dfe0c84050507ffb49690c08525b6816948a824e68c0e030481b210d949ee24335019b4173c0d2e035401b100d080695036f02ed93cc8435002e2149ac784d49820802849642a42209c129c0e9f57eca14b43db8ca864523c2dd8200a1771a4b8855c8f9738c5a40151d6a4af52061e571494c0e74079003aa03c9e8f3c12595cfad1d92925a25181d1e873542df3f99a923a1d840ee4d23f1eff049669043490509440e9f42df3f6fa91f81dd616f412590b7c51df42523f87824b212a41d0c075e03dc0251c0a0a0f1e681681dc10a5a522a03dd216f8a45286042911bf00a9010fff82df148990b0cf32e1eeea36d42ac5221a8ecae7d831b12f882ee238590e1a86e6037501c741cad03361d8c0f7fa4070738075301e000f10050507ffa3bbda05a0ed64321014b485908604060b83c1d0b7c97921d8d480e73080af6968307540793d1f683e45200857b0305e5a0c15211ffe850528fb23c7d13fe51f828f48f7e8326347547ffc3ffda3dc8af625a0a181073080c1714318ed782a423ffda3d089ff03c8a190a8ebc1908a3ae0791681683b990a5a51df4302079927ba4b9f5a3b21e6425d38ef050b0d0e4aa1e213c977e70556a2810af697df40711bd521ac50d64866a033681b700d8c06d402ed22ed90c4c8625466313f7820021521176e8fff420682618130e04c40263039bc0ea00752077f01e041e1c040405df946d113fe8e32a2de85b1028283bb90a90864228cb81da916ce05b5029303c19a1a6d14043020295c0a54373f077ba3be99820866a0348034f81b5c36ca448b014392a5818ba121e052d28c994420783412550a90864c47ffa16c8182e04c221cd03bdd148e04e8434821a450d24866a066b819b41a0c06dc033e034fc1afe0daf036301b500c4c862568b9224b80a6c2e9902862196662941255094084715db1238c42a423ffd138c09ff28b322cb81e0c8642a29d054868aa81da9a2b6852002910291c1df48ef7426102ddcb3f43ffda0e88c1602968305ca2803c1a0a908fff607c014981e0cd074460b0155a893d148d0a908535026513d4c27941b210d94866a0336834b80d500695036f42dda6789449c1e3e0eee039c83a9c0f1c079402dd01521a268897ba263512d2898214121a6d3dd876bd3dd81daecf5b795d0fff42ca81658a23a1e4a0e50bf091cad054847ffa27fca210874d2887216540b2c0f9742dd0cb5008028acf271b2ca10205c92fc038ea1c81154e06e606eb81be41c2c0dd69a0305ba288593d6d593c152112f64f760eed05486774942e0a1d850fa44bd944019eee3b7e3cde50fd67bb0734a6298cd85349ee7fa92d61a4f22919314ca1ded02d5e57216c40c08927698b6cc6424e7336142df13dd616f410010a908bb742068261c098804c6039b01d400efc0404040782efca18250d842930291c0ed48ef742df4f49a84f2243ca1a6860402de40e4824aa3ffd6ba884e8683a224580d208691434922d9e846c12550a90864c454fa1431142e862c046f434982a4225ec097c054e0972234190cd4067103481527820021521176e84ee281ca1034130e04c40262813180e6c075003bf01010177e05e2284fa25e8097c054c0972234190cd40ce606971ecea84e93ddc3b5412550a908fff4487814980b74507f2072218106ba884e8683a224580d2086914349219a819ae066d1e06034180db80d3f06bf836bc0d8c06d40250218995db0189616ce4c0d23ef141d10c08045d282681e11a0d68b3603355073973a84e882a4233981a5c06c4099a87b390a6a4e861def0548432623ffd1a0c06b9036c81b701b8c13b74362a1b1919ae066d0673834bc0d5a06bc06d781a486fb2056504e7a1951a07e37e70f67330406c1c8c7602a49fff832623ffd0c3015e2431221b110d8a866a066b81b701a5e37d9032a218767424152114de0b8e046b8553580da317a0a90cf0327bd2243c12f6502e43a003adc0f6c1541493cb9b882dd502ca0843cae82003409d08184f4027f3cf4e820021255a0408816021e010f4087d3ac2092a854847ffb3fac26244f3927a98e6e173a4bcae4335019b40c08410846070182424e68ce6067b833fc0d2006a40354035f81b4c0cee068b01a540dbc06e405b381b251b2eb73f066b8337c09408d1e036d033789eb0139727f802a7d807e05411cf2213b6738c15210a7020e60d5b22e7c2ecc2edd177c4fd303d4b0391205c871d471fa1b980dd40dfa038281ca00e0806361813a10052b028640029e014200a248a26441f903282a4214d409944f5b2072240b90e3a86e606ef016709f6e0548432623ffd72c6cf924362236391b1e866a03370337c0db806d506ab81899153e8c2f6bbf054847ffb3e6d0cd40d06034a01a700db84f9e46d3a1b510daa8cd70336819b81a5e0d3f06d781a481aac09d6454fa245825ae8c2f4239102b03e022cda68243ffd0d200d3e06d3036b813ac8626448b030be270c15210c988fff573a8e58d176c85da4274275486f408cc60335019511a5c06a806bf036981b7c8a9f4313219b809f01d56034b1274a79b93dc90ee285be0dfac07c8302407c8e6505740bfa53ce49e804f5327b5a3a793d704f499e9d4f620f3213d990e68cf491cf712e427ad84f209e9ecb1e0a908535026513d5c25c81e6427a8a1812072415646bc24bf227124cc208008495421e010f8279434b99e7c34be279031f649c4cba78200212550a9088c60232439c8faaab49c205c871d471f21b980dd206f206f79f62869f234fd0cd40cd7036401b701b4e4c2e0d08b9e525c10400424aa15210c988fff452f0297c0a60053103a001ed809320edf42df13c2112ee04be1692849491e9e8bee026513c5924e686c84335033981a5c0d3e04f3213c980da8618212b0bb747ffb2ff821288f76430b02cd87e1605e5424a21b2108d2066a069f406d8aa0a1aa10cd406c80939c36782a4215380a4c0522052393bb09de04ef72779a3d791dbebbd91e9f1eb9039a239f95a6239ee85bc86040f3240e4874f21d610eb49eb85a63077143d4aef643d841001092a854847ffa16540b2c0b2f2743a1028102c043c021e810f8093c0748675ba1810205c871d471f21c810dcc06e906eb82abc0a080a060379037bc1bac0e76439e33b0d0a4c0a470f5c81cd1989039ee0a90ceaf44bd815303d72073466240a16c1cf68e7e4265026b88894152199820504039a239d912f605260cd5a15210c988fff675121b210d9286ca43350335c0cda0d2e069b01b7a646c15210c988fff493993a490a920542274a230bc0c2c06544d5b21b7521db313a09e890919b830bb7661e0179598968d2e4697a19a819ae06dc03548369e6ed538d2730416e86ea08dba140c1dea0a90ce7f054fa49e216ac15211ffe8540273aa30380c1212734d5b21b212ca92e8a840e4c7c02a4333f432643ffd185e1ebb427a22658225419310ca886dc436f219a80cda06900697036980d94433e272d4dc182de4c8b87ffa187009b0435d09f905429ba105484326215280a820542032a26ad90db886dd426c019a819ae0690033b034d809d084ea44ef9008a627415210c988a9f453f015040a840654424aa4e5c141c04a05060019752c94091e603682d9c318416f097404d3a0800854845dba1810183e102e438ea1c791c7c8e3f439021b981b9e06e903750375c1bbc06f2037c837e80e0a0e16039401cc81bde072e038203758217c4dfb44c381310098a077e097e01410140c077843bd3381809d0a7bf029101da91df485be50b7064c47ffa1a410d22866a066b81a680db80d2f0f5d9303832a412550a90864c666c934209bbc8a5e052f814c41d6e0499076fa141012f60526050303cbd2a829100479fa1aa10d5484d80335019b4219a8669034902658a82410059ba68ec74a35cd2f82a422edd0c988fff454fb30f00a710c469b8c0ee74f324d04832623ffd09944c7c210c01951185e05c603160552e6e0c152112f6052626c0b35fa6dfc3ffd8650311e0a90864c47ffb31150cda0674034201a200d2a0698069b81a980d5406d4036f136099b4cc261029a8132883688542032a230bc9786311e0800849542a42193109d84d92054fa15040a8404a0432a223580b924c59425821a09112c866e021b020da166412550a90864c4537014d80ca884a04a34a2e7c12ce408d6117011b8856ecc4761659397897e4d31897e014109ae085b10573c0b8824aa152181e08a7e04d7014e014de431f2179212810cd4047c841f4c454336833b80d080695069b81a980d5406c6036a01b789abe0796450303cf99a5a4d111e9d05484326219359a6604ec050301e550aa24d4e453f015081e5c86546164819600c6c11f3604f049542a422a7d9a884d3847973022d0a7209ae0a1f900882a4219310c9a8fff454fb34e10cb00cb72045a32bd188e8b9e85c504954326219510a74892e97b94d1766968e7b108028aa702de4d0282a4309849a500a9f429f4d20824aa15210c98853805378195109408b9f81b5049542a4219310a8205420250219510b924c2b85d10508268a134487b35344473d88aa79a0f049542a42193184c240f0453f014e014de138a811d4d050f814c446681a53782dd02b9e0654113826a42b3c98888581422716ab895b86aa82a0133d50cd40694036e0195185bacbac974506710348034f898dccb32092a8548432623ffd16fe05c0065381d280eca078603e101f301e4c89ff2668240b90e3a8e3e437301ba41c2c0def266c01dd10b7ca8260a90897b26698e6e121dc412e1ffe859625e007ca82a423ffd99644cad42ca816580f94ccc103ba225ec998885b199174c8042ec249b4939c10050b7c04c2262b3315565a83f0b21ae2227c1c2c89274473011850dcc08562ae5054842930291c0ee8b5e00f5905486653a25dc12f6077442df407382a42412d0d8886c54363219a819ae066d033481a500d3806c81cdc034bc1a7e0692093981dd10b7c1f5503d62291c991e05040f390548429ac1d38a34901b032a52e81ce74177197628bcf422c81c791b9f13c60bb88fff43100fd145e7c152112f64c45493485d8836421b291b2c8d974335019b40cdc0cdf0348034b81a7c0695034f0337a0e9d31b027450cf82f2c1001176e84e402120136810ec85e54417cb99836421b291b2e866a03368337c19de0684066f1cd19ae9b0f0c9c4c10010960c2cd123d3e920583240a25dbc14103ccc19310ca88cc706631c9b87ffa187009b027da1ffe8997030b09e7852b1f0d82a4225ec246c19b1af5c1005092c8461422d011640954841545cb947287ffa13600c38126585e50496437b0433a618c28180a080f46660c0f36824b21bd81bee04aa42e9011684bb42e782ec412590aa20aa702ab12ff0302886f246f32379d0dcc0dcf037481bd80df40ddf2016812a9113e72d282f50c360a90854e054f1302097241c750dcc0e1697810d060350963e830eb7df869f234fd0cd40cd7036293b7868321a110d0c866a03368337c1b4c0db60365036fe5eb43ffd0c3042520dca86e8437301ba40de40def0ae8181487ffa2cba5cc4e8d07ffc16d65f7c16c43cc88fff65a0a18100c0c06080b2821b210d9286ca43350335c0cda06a806bf01b101b4c06c203424b9582cc8ec7820023ffd0c3a14695befa213822ac2edd0c988fff5b502413c0c8acbca032a231bc0cc005e542f60c4785dba19311ffe862a032c817950bf4311e0a908a9f44f709e6856782dbce52c10050bb88bcf43010275d140e083f09ab05dc42ba015d4179ecbb10931871d8200a17710ad20568215f0b8f86db13f60d330fff45c7830b80b0854ee8708c37c7ea90548450f2eb8450fc17180c590db61c2c870d437301ba80e580e56085f40db83168a1f87ffa16d00c152d06092a854865bfa12f012f4097b25c012e1809408462073381d440eb8076620370e9e843b839981cdc0741074b101b839a52ddc24ac2ed90bb4cb7245c701718356c8b9f0282cb7583a203afc250412550e720ea709414b4f25a1012550a90864c65b1a24bc12be05c91cc206ad90b700664054fa14825acc19310b94864e024aa1741126c39841bf1a14800b701ee925ab0dae65aac1d86543c9bc86e084b504f6e27668a81ce7761e2412551ffe85c805c7873c8356c862445cf81860968404a043aaa281c753c141439cc1001092a854864c8a14800a9a054e02a502a5c95948409021e010f4087c087e024f024f8100c0406024c024dc176e8fff65812177491b64b112590236399610866e02f681b5431341931176c85da656b4b1682a421498148e0734473da130a1cd43ffd0c4c8625430a06e491b6419311ffe8ac62584017698fb406254e9923318f3e41b110d8cab4d4335019b41abd15360a90864c47ffb2b4495c086c44362a1b191b1cc7cc49ac819a819ae066d033701ae40d9006dc033e01af00d6406d5059b8b3158e8e86264312aef8c66dc065902d13257109140a4708e10bb642ed32b6d0b8c47d433570fff656b8189995a018960c988da7466b835fc0b94864e424510f28a47064c655c232d8176c86c6484ec74782a432a9d08c40e6703a881d701d7e0766255f83a790a4d0eca0a90cab942910291c0eb4c3380eb14ab71d4f456e8aed0548603722dec2b04959b038ea38f90dcc06e90379037bc2ba01677142d81d610a421d6a1ffec9f7254ca412d6bf486c446c7219a80cdc0669036a8d8840c4ac9851e4d049547ffb29759520849c24bb2d8850cd2a85119ad4a6460c804f2026b2285a05db2176994fe12f78f8749620ee50401424b211a01d3e8b77075b2130a02241255176e8da646d3a1b513a5e066a066b819b40cea0694034d01b206ee60d2f035681ac80bcaa85d24b0215f117f644f445fb013b509f8896e804547c14e7f2e8cc1b4c945642ed219aa4cfd291894ae47c15d1982ed993a0176a092a8bb7432623ffd0932049c064f81944947c06264312b28cd9456a36c433501ac40d885ab2092a864c65122126409380c9f0328928e11b4c86d54335019b80d820d8e21a30bb747ffa189520564a2b02ed21b110d8c866a033681b200d641d720bcb16a7433501ac41afc06c405db2b4182e5419311ffe93c80e9284d64176c85da650c0189959668cb615f0b5da820022edd0c988da646d3a1b513a5e066a066b819b40cea0694034d01b206ee60d2f035681ac80bcac96042bf22bf917ec0bfb02b801078106e04f54279232d809dab894022a84fc824aa2edd0c988fff42ee92730569a104b05db2176993b8861624baa18990a620da646d3a1b513a2e066a066b819b46ee60ce7069781ac8935e2bfa092a8bb7432623ffd93a0849c0328884880c4c85ed057f25aa0358ce8dc933e866a5ccb41903dd30fff64d5a18580c4c8da646d3a1b510daa866a066b819b40cdc066906af0339c1a5e06b206c70d88450b4104b05db2176992ec049545dbaddcc50be057c42f802b1c09ea895e0895499c46d321b550cd4066e0334836386c42104b05db21769933c37738f830f2f4503878e82a42516492d647c164c9a293881f005220523c337a4c3125da3e0c12550c98864224c1a2dfc0b80074a03b282ebd13f61bb202828f26830e014083d2412550a90864c47ffb259d14bc0a5f029881d001d6e496b44ff125b40a0a1e3a176e8fff430b01899212886d442f8019b509ad25aa1b3c73a4815c1410797c365d89f28cdf6bd5054847ffb256913fc09ff772f074603e244ec820021039159c05700af9073c428107398200212550a908bb7432623ffd8fbe8c6e246c2102410ee043c021e810f810fc0e66073701d040e880e96040301018093009372486124a490f2062546d321b550cd4066e034d01b200db80d8e02f2a19510cc21469031c017690e788e7e44bb825ec0a54073445bb982685dba19311ffe864e235b9247c0c4a85fa02f2b23ac364c2edd1b4c8da7436a21b550cd40cd70336819b80d8206c8035681ac81b1c05e542fe015f1159c85c637af054845dba19311ffe85dd246d923c90c9c061403132369d0daa8cd7033701b841b1c478123ee11ad912ee097b025f01cd10a5a0b7b235e46e1832623ffd91d406254330019510dba8cd72ca3064c46d32369d0daa866a066b819b80db80d7f06c7019510cc20baf42e522b1a3ed43ffd0c2a056139a90400424aa15210c988fff640221188118c08c70232011941cce075103ae03afc0ecc08070407024bc126c483544bb825ec097c0a9602a603a790a5a486b2444b227d74661459430a815841b4c8da7436a219a819ae066d036e034fc0d980daf033901ac80ca88afe4330810e9175e85c521d7b01b4132e0c5f0be34896032623ffd0c4c8625430b019808b169c10748f064c46d32369d0daa866a066b819b80db80d7f06c7019510cc21900175f0bb747ffb1f0090f2062546d32369d90ee066a066b81b200d5a05e542fe015f10b382b3a176ec50b0c990bb746d32369d0cd40cd70364034fc1b5e05e542fe113e80b711662176e864c47ffa19388eb4472746d32369d0da8866a066b819b40d4206b4036401b6419ce0d2f06b7819c890828b8f06170552d8ec2062905bd8e7750bca951902fe02fe80afc8a2f021d21d690928892744e309ffc223004747e1b0fff4225120e50c281a4f45dba13d5132f1a42176e85e545fd028bc31d42edd0c988fff640f818990c4a9cfe0330017e8904e86140617817952136efc60c988fff432a26ad90db8861603350e91e2a6419311b4c8da7436a21b550cd40cd70336819b80db80d3f0340836388a0844ff42ed214b40cc2065463c08143416f607584477018d82a322be5092947f023fda36990daa94564335019b83aa41d7f24cd0bb747ffa18990c4a9cfe02fd11f0526b2061606178fa082ed41521176e864c47ffa12f025c89448434221a190cc005fa03368337c28ec06ca06df84e44313416723da436998f8474be1ffe85c63d690da6436a219a80cda0d5e035944ed87ffa4bbc0c4a8da6433501a680d8214690ba113593801040142ee215740abc0abe03a301f1089be1dca0a0ae7ae2cb64b92795d1506176e864c47ffa1ac50d64866a033681b200db806d402f2accf032a41001092a8548432623ffd8d1a864e032c11c9108c408c60463811901cce075103ae03afc0ecc0807049b11d688eba062646d32369d0da886d543350335c0cda066e035081b041a7e068106c711d7d0bd0478123b6219680a1a0758452b91e080bb4897704bd816e087343a7a173d1df60a90864c42a6019705db419318ed8865a02ea8143489fe8758429682dec0c6c1f5542ee25604179e8c7e02ff07b161cd41521176c954b44bd82a5818ae0e9e428c81d610a5a43380eb50b8f02b0c4e0a3a7a2e3cdebc3ffd0c280c2e8e9f064c47ffa1ac50d64866a033681b180da80626635c032d85d7c19311ffec73c23a381769176c8cb61091062687ffa1b110d8a8d8e43350335c0cdc06c8035681b548a1018960a90864c47ffa25dc12f6054c074f214b416f64728237d219311b4e86d5466b819b81a7e0d8e05d7a196a2cbc84881ffe862646179a4f82a4219311ffec6b644bb812f012f4097b025f02a580a981be14200212550c988fff443b810f0087c087e0733039b80e820744074b02018080c0734429682dec8d6e46bc237091bf50d64866d036301b5037762ebe0c988fff6378018990c4a8cb605d7a1b110d8a866a066b81b200d5b1422176e8da646d3a19a819ae0cfb035081b200d5a05e54567042940af8873c45fdc5d885dba19311ffe861403132369d0da886d5466b819b40cdc067c0697834fc0ce4069203590363808e204f405d7a39d90cb446c3057f217c0143e09d6073da59dc39cc10e98d1c0e7b4477018d80928c33880fb0fff509101899185f148e0d82e92286fc3ffe8d68ba3325cd46af1e57075488a829359176d0400424aa3ffd100c0937234c817690d8886c54363236390cd40cd70336819b80d9006ad035901b540c4c8625430a4508a34ba5aa0362415210c988fff45db232d80cb8437b0c4d05f0021d0afe82668a1f824aa19318b728da646d3a1b510daa86d643350335c0cda066e066f833ec1a0c069a0350835780d6806c8036e037180cf8068c0697834fc1ade0d7f06d7819c80d0206b206ab0363819ec0654465f919208cb6466102ed22ed90b9484983aff0400424aa4b91087a043e0a3499ab8200212550a908bb742310231808c80e6703a881d701d7e0766049781728176c854c22e0a18b92b12317e0800849542a422edd1ffec5dd230921188118c08c70232012741cce075103ae03afc0ecc080e231422a588c5c0665461b8179515cc05610af90bb742ea917050b08058a45ef062e8326219350bb4c4ff45cf019900a5a0b7b028c81d69120e06400c3f0d20908ec3061431a031980b4c3d520657acb942d7517450800849542a422edd0c988fff421e010f4087c087e0733039b80e820e96040301018093009370a9c22c5d28d20561039e21795186e45e002ed30dac0cc80a9f42dc117a98a46854844f3a14d4133e8472021c891e839a223ec0a5a04c222f20609873f42edd146c84da05fdc06a82a422a580baa19961ffe8615030c018b88a47174a0e6888fb029681308304c0a361cfd45ce0972051593afe176a0800849542310231808c80e6703a881d701d7e076622e0913fd16f70f0a0a90897704bd815301d3c850d029682dee2cb41001092a854847ffa18990c4ac54022b3225dc0978097a04bd815308b16c34e5d198516408c408c602320399c0ea2075c075f81d981d3c852d05bd916550d90866a069f036b80c5c050d21cd075885dbae8e90bca86dc436ea2fd80cd40cd7035881b0a293c2edd0c98c56e22bc84b911a0c8d0749700e02c0cd40cd721b9a35f80d8806d102ee8172837a8187a0800880722b810dcd259a86dc433501ab00d6314221ffe8616349f064c436421b290cd4066d06bf01b100dbc6f5a39fc455d436421b290cd4066d035401b100dbc7242176e864c47ffb15300ca892cd066383318186e3bdd4e4da17690bda066d169aa1ac00d64deea092a86dc436ea19a819ae0d7e036201b080bb48bb661ba05ca82823c0f8200212550c988806020301260126e4522032a21b710dba86de43350335c0cda06ac035881b100d8406ca05dbb1494356cc50845fb015f1161ee7aa1ffe861602820e76832623ffd198c0c37030e81cf18a2086c84364a19a819ae06b106bf01b101abe0baf42e522c3e276c2edd1ffe85e5430b0140473b419800bf46ada89d81dca176e85e5456702fd82be41931176c85da432d0198432a41001092a88c604638123474f415802be41b211b2e866a066f83379af8410010830082e09e50fff43100389c1c9e850a15cc15f2080285dc42ad015700aba055e055f01d101d7e078104fdc4df83170a1f82c2058a8321014b416ee04c20326a3ffd898c859502cb02cb80f828f7f42c0afe251c2c8e17444f81b981b9e0718039601c44879e0caf42e68b1ea255a18108962064d537a83dfd2ca086c8433501b1087b486f646f721be10dcc0dcf06eb81ca00e320e5e21e7951c897221a110cda06ca0939814143c8510ac0f82c4a6497224b819b551208892c064d61ed21bd91bdc86f843730373c1bae0715038c83978879e0caf4633415987ffa1b110d8c8d8e49ac819a80cda066e1deba19a40d9006dc06bd81b5416dc86264312ad88466dc14010f21448049acb36a8326b11c10cb005c605db217650b640b9e07bfa16600b028e16437301c600e5814e00b5b064c47ffb11440ca886dc436f219a80cda0da60336018990c4a8c27061b11164176c85d942d902e781efe859802c8a4d682c0c171088860f7f5b10816c874488790497b954e832623ffd8880866a06d3018990c4a8c270663017690bb285b202e203dfd0b30058149c3058e836401b70887844391eff05b21d12274bc966c16600b02bf89470ba1c3512ac0dcf037504e380e2206f402eca4f880b882c7a0b0c3a3321a7015210c98864d47ffb0f690dec8dee437c21b981b9e0dd7037901c541c6e0719072f0249d0928b42c047b023b808e807b143d52148487ce43fe465f81500195e8c6605a7217100bb28cc60312a36990daa866a033704e391aac59d20a908bb7432623ffd0ca898a0036e21b750cd40cd706d301a880d8406264312a18540bca8bf702fd028d937c40a7f09ff85d982a4219311ffe8ba7032701960185c0b8f0537017380c4c954b43148b4e8326b0f150de48de643730373c0e30072c038b10f34195e85d1031e85ad824b23198169c85c402e60176509548b9e7da31047092d05051daf3c9a1fff0400424aa1188118c08c702320399c0ea2075c075f81d9887620e9e42da81231087205051d4f04c221d31a4f87ffa18997a488da74224a335c673c3ab90a3218260eb505484815a369d19ae0d3f0296814141d4ec39721cd01d610a6b01b611dc063615d5349582a421488148e075a4b3f0758824b30e2108c4075103ae03afc0ecc0762429681309f824fe65128e04a402603faa877321cd41d3c0e9f076b01dca01c430b8171e735a0981001a1b4c86d54335019b80d820d560df10a9f8497210787ffa186560469cb346cfa30ddf80c152173a03ffe08008495421e010f422f42edd1ffe8504050303cbd1e7e91f902f2a1858132e4252804413aa0802849449dda1bc90de88569037301ba80dca070d020aa15d458342ed96bea176a868e4b920a908fff44ff027fc78b41951150c12821a0c86844343219a80cda0cdf06d301b281b7f0a1e1ffe8997030b013a1188e84f613cd0b7b5755054843a501d94209686c443632363d0cd4066d066f819a41a8e0d571b109ed38f37ab5b85dba3ffd0c3804f804f701795132e09e6488804e885dba19311ffe8d06434221a190cd4066d066f8369885e486ca06df813600ca885e5430e81858623c12550a90864c47ffa29f8135c426b2179219a80cd2069a034e01a840db8420f4283108350d24866d035502a7d14de053802502195112ce061d09f90548434801aa01b4c427609d105484523814881eacc2e00f65064d47ffa1960185e0caf4623a18f8186c333a3cc859fa0b6259fa3cc900be0a90864c4265105e8808a84ed02a00df6432a415210a6a4207808b0fff4597107ec6c429bb27951082e112d0d2613ad14420cd30a061e8d05bc1e6d040142ee22638131e04c803a883bfc0f040f0f03c510a9d16f60548476b225ec81f005ba1e0f040042a42193109d489d64247233fd0cd40669034481b700ca88a86054fa12e12b3e5cd61ffec1eb214da25dc155c04c2076b2f2b981f005960783ada4c3c2c15218514852002930291c0a440ed643be23bed83d841f820fba1b980de407280493a7cc613a509a81dac852d85090fff42cb10424a24414100ef2854847ffb09e40f0a85960815af37d39d204bc7b1d427020c81054c783c2a7d0a71089e092c864d607901200b2443ffd25c892e045970da4c783c26ba111c15211ffe897b1e57303e00b2c0f0743c2a1559b49c2d9c6c10422e21208100184ae13970a82213a9132c5d060a908bb7432623ffd0cd2866c466f219a80cda0cdf035401b800dbc0d97054fa15080ca885c606178311d0cba861c2a85054845dba19311ffe85382113813a12a0884d80336233790cda0cdf036f0365c0ca885e5430e81859b0041a411a4c866a0337019a41a0c06826c030fff44cb813c425de311e1a0c8d074342219a819ae066d034801a880cd8069d0283420d820021b710dbca3354335019b411be069003361cd7834e01a85b104100109d496820517a6f34108efa560d5086a94355219a819ae066d033481a500d380d2f069f81a4a0e9c3ffd165c4190744b055083e70496437b0383c7f1612aa092c8545184ea12a918ce06f64e9385128473be2e82ce01521838e897704bd815300a9c12e4476b234190d0886854296819a80cda066e0348034b81a7c066c034e81a584e3ac1c042002132809d0965c04eb21039105e082e2036a13c9141c89ae09db054860bc83b590984052d20df2291c0ef886368379271d4553c1b98477012512ab2289e8332853e20da01df10c6d064a08008548432623ffd09940535054fa1aa10d5286aa43350335c0cda06690697834fc1b5e069204eb25970081c882f04170287d09ea8659030b062ea0cb10634832a3bee831505528324077c60bd41548289223b8aad43ffd165c13c86c430640028eab0d8707c12590c6c064603be305e81df6851d4707a1c210dcc0dcf0379037b8124e849442401044a09d854882a423ffd795c8526207c016540b2c0f0743c2a2b3c0aac055802a8828180a080ef643bcb057c1df6c1624323014754f5c383e0c80051d4ac50649a078305610e0c8dcf05738385c2c0c2e585a7415210a680535129b877c85030ef6824b215210984052d0ab4074990ef88e164386a291c0dcc06ea037b01bd0124e849445030141008e80ef643bca12a909000efb453f026b8943c15211ffe84c20296855a00ef885050777a27fc24e68a47036421b290cd4066d0697034f80d500da6034a904480f0a9d26470b21c350dcc06ea039601bd01cac10be024a2325d0a080469031481de509940535143f054847ffa14100ef28618029a818912aba92e5153f3a3a0c4d05484939a14986d5a8d9748ea93979d2405da86ef2429a076c3ffd165c0c1703c701e501ddc0f2673090fff4597010e5b30c3ffd0f928b2e564f0ccf031f0c9682a4226b814fc44020bb88dde46efa1bc10dcc06e906eb81cb00e545eaa79988e164386a1b980dd4072c072b042f80aac4080192f049542a4302710a840541025021a1150f0866d0336139782ee215600aac0c96464ba31f8a45412590e3a871e471f3003d0dcc0dcf037481164155e0e160713837bc08c28581444f816344bbc12aa80fe840147ffa18800c1a102e438ea1c791c7c872043730373c0dd20dd7070b0389c1c9e0e1f06eb01605159e0ad603a4810550b0a045905932f7ec2c9502156bdd023a1bbc8ddf437301ba40e58072a3ab70559097e21bd929f886e6031a14e2a04581b000d8cd83e0a90864c435501b18153e865c0bb10548432621aa01afc06c43fc50c66739f36f542ab20ec853b349ba039a15642ba086f6437c21b981bae0728072f3e8482ee27ca4326c3ffd182e05051e3f0b7b50c904ca142f0c2f029c04f4821d057e824b219350b840b8603baa1f210984052d202201ed1777e93c81e318d8841e4e85486026229f80a041e960802871d439021b981bae06f206eb01251124e84762cab404403da301140f5a9eff44770422cac1456742a441900120e092745af252f4379412550a90864c44b782a180bb28b8f0ca90496457b100c8805e84a41fc38775824b2251c7f0e1dc2800e0556804d0401424b2128408b405d2109a29b90230c190866c29359188b40219c4a840082a421414140c0ed743b6a4bdd1b4c866a02ce02db8176c85da42e20de81173c0a471647a18d83b7410050e3a872043730375c1c2c0dd6097c858182613ea189e40fea00a5a0fff5fd8afefd0b0c06180815a36991b4e866a066b81ad01ade05841ff0211d0092886f246f3a1bd10dcc06e9037501b941c3c0e26038e8377c0e1a3fce1ec7241e478a68548452381489881cf63908e804944379237991bce86f443730373c0dd206ea037281c740dd80ddf03868ff3820f2ff2a080285dc42ae015759114f14d080084015aea2d890081cbe7c421101324082a844c24d53fb603e0811d07402049451b72166815ce3dad7c1d089f023a02e5c09288aa728dd0474024a237991b9e06fa1fd4a16187d30f63a7f383e3a080285dc44c7013200a5a0474024a237991b9e06fa1f1981e15113e0b97055384b29fc3a1ce01d4c078003c403c1d09843f8d03c2ae8cc0b383e757d070b360567bf8a8240051c829682b9c7d401606080284965fb7a104810fe0440022083a3d0984059a0230a37791bbe86e60374838980e3a070c11b72177115ce0581459322f9c846c1005092cbf54441381198119c04a604a703b1909840491437921bd10dcc06ea038e81c34541007645d198f871e6a4177155ee10be0583240a0396a325a092c864d5f80217040b840b8605c381f100caa07c842610fcb81f2c8b360296bf41838ea1b980e200725738d05dc47ffa1880159e3bb3423b014107e6486e6070b01c400e4a0b0742c7217c830d410050dca071809b404159d19816700800854847ffa19080a0a0504050303c9d0f3a87a55aea2c4582790102b430c0f37d0a820da646d3a19a819ae0689035a035bc0b083624020722118108e04b85bb9927682410120196f41bc90de886e6037501b940e3a070d659b32d64dc12e80ce5b44240312cfb6d0f7007ba4261014b40b343ef00493a1bc90de886e6037501b940e3a070d081736ed82a42241c1ebe85050282028181e3c879843d02148861fa09ae053f04a4c25ee84e8454fa3699132e09de033535e58200a177109843ed042ae015741efe859a02c0a1559f50412042d7472d97d423e9807c7216641f1c852d1f5a0fab5092c84160227011850a0a050403c8a3cd96ba8845a025521bd90dcc06f20493a7cd4120e0f564dc63dd9824b237791bbe86e6037481bd81bce4f5a080284965e928249d0de486e6037281bd8082a84aa422c0154585442b9df4cc12591c2c870d437301ba80dec06f427ad052d65f305861d1981671f3a41001081c909a10ed0496470b21c310e1a93d3437301ba40dd413be037b0377c0de8046149a884aa9436864d82c33d4e85dba19311ffe85e54d5b2aca4364410011b4c86d44335019b40cd2069239af0aaf1f2201001092a854845dba3ffd0a0a0504050303b5d0ed8876d5aea2c458205686181e6fa36991b4e86d44497015040cd40cd7033681a240d3406b40364035bc0ce405841b12021d9108e08460212012e109f8b77305cf84e390c380bb6429c0179516dc862a2a97040142ee2f8b47c38898e026403a981e0e859a05738f8cc7b2a86e60379014b4092888ee7c6304741f1701df16d72bd436ba90a5663a1040142ee215700aba055e03b083dfd0b340581470b21c350dcc06ea1396a1bd008e8052d09290401424b2f85508cc08ce076324980248cf6a56ba8bddd1efd2166815ce1c8e4200a17711ffe8620037921b980dca06ed070f038981c9c041542c28241808b2042e4983a164917fe05d14c1d040142ee2f78c0a5a180c0c0a21bc90dcc06e5037681cb0082a8906022c810b917fe0bcf5ec3a2f9808e83d764c150d254dc6410050af204154372a1b980de4723a082c04761ed6814b5eeb410012790286079ad180c0c0a21bc91bcc86e606e781bd80e5806fa0200212590a908bb742ee23ffd0ab00551055381410140c0f3647a324f202056bcdf42072369912cc05410423010900cd404aa434d01b20089804b2427e2f4b00c381052179f059a057382b580a5a6e6a7b2624a942cd02b9c0a5a040142ee2605130181b9a4379215a80dcc06e5070f03898082a8585022c84234983c38780b0a9cb64952859a057382b580aac6e6a7a9c0ec607bf83c1c1d1e07ba1cee8ee68200a12591ffe8620037281bd81bee0e1e071303938082a84aa42c2815e408b205d2140417fc8200a11d07ac23d64020aa1088120c0579022c812450de486e61bfe213584c1e8400587e84f2088641b950dcc06f27ab5041602b7011307ab286ec46e7837980aac60520800bce00210a3cd9099230fd09e41cd78200a17710af20578215f05051e9b23b591dde84c21aea2f50c0ef88a5604770a1f024a410010a908fff452389c7561fa13c8030c013282cb8040e420c820b9e9241005092cbd2d443f811000e6a84c202cd0d894230cf32de90419350b8805cc02eca32bd173c06417019090673b90fff4313273512836369a0800849542a422edd1ffebcf5076bad7510a080a0603b621db52790102b430c0f37d0a820da646d3a24b80cd40cd7034481a680d6806c806b781b840b08362402072211c108c0424025c213f16ee6138e430e016290a7005e545ef065d8200a12590bb884c21e6a0f33d0ab8055d02c1238590e1a86e6037501bd80de805560282012510f3484740a66bcdf8226b2e6824aa3ffd25c0102b430c012811b4c85c802242778987e8132827441005092c846604670a1f0248c1558795e3a0102cd39ce8200a12590ebc07b804a381dc10984059a1ce7238591c2e870c4386a1b981b9e06e9037501b940ddc0ddf037a015580a080494423b0105508a2045908c3287c2a07090f1e22a16c40b6a0b670282bc9b8334a33590cd8866a066b819b40d500da6036101a100dbc06264e4986259e473c8f8334a19b119bc866a03368337c1b4c06de06cb81899747418967818f1ea0a908fff5cdc2149873a4b9824335019b419bc86a80362036980d080d86036f0337c0c4c862546cb8e8e8e49c12550a908f1e079381ce80f200754077781e45155e277e49700128178c225e442900295c0a54078c43c6a14d414fe0a9f435424d5c6ab440b90e3a872043730375c1bbc0e1606eb028181e2e92f746d3219a80d68040147ffa16100b340ae702c0a2afc159e0ad603c9210550c3004591b059cd4832623ffd785cba330f4082ed90bb485c81d54018990c4a902b030a8331825de0654436f219b40cd805051cc103c5d0a023c5a7822935905db2176927903c151e1001415e12ce6d4747cf0381e3c0f271cc1a3bbde0fc4e04e92c15210aac0a06078bae5e90cb01d52429202dbc4254e38e50901f6b1659aefe9df741414781c9dfa77b01db27304939c781104954497025585014dcfe0a908fff5cdc2149873a4866a033681aa00d880da6036f02ed90c4ab9ac39212b4d173182ed90bb4acb35aef24d6c36a43ffd777cef560d880da61df18bb68200236990da8943e4335019b40804086e036401ac820ecde6e0c988fff431321895196c1cb3432621938198c1c000bb505be5a6305b91dea09d21de0ceeec24ac1005092c8826041381198119c04a604a701d590a5a0926437921b980e3a0a0703aa2b9f577621cac1d8d25331dda214103cec74bc0c4aba3e75ad3b705dca224b812bc05c91dbc0ee09dcb4cda9dd84125157ce2d3e744aeeaa4e3a059c028289df95cfabb9b432623ffd6c42866943362df590cd4066d0362036980dbc0bb6508801899196ce36e0a080f36479ba1309d02c14153bf44e257302ec96092a864c47ffae36d0c9c0cb603132369d0daa86d64a3b2335c0cdc0cdf06738363819ec286175ef0fff4677a19e919ec866a03370337c0db80d8e036b2bb287ffa19d50cec866a066b81b101b4c06dd57650bb7432623ffd176c9456036221b150d8c8d8e46c7a18990c4a866a066b819b40cdc0cdf0334819d41a0c068e034e01a841a9c06c8036801b7019ce067c068781a301a7e06a503490351c1b6e067a06ab8cdb875c03b424f5286ff50ca885ec03300c868200212550a908bb743262ec4837fa865442ee817b80bd80cc603300331c3d543b2144970ec95095c0886054fa103975c605285d7281418146e884e021208be820021179117e8846115f049542a42128175ee9eb6045301370762c0a9f451b0d7d829d41521152e3ae65d708a1e8200212550a908bb7432623ffd0c9c0614032c832dc0c3c8bf702fd07abc75ec04a05d7ba2298096c0967020722a7d75cc852105070287908307aae751210020800849542a4224b80960888602072267875ca3ae9054fa287c27a82a1e0a90854a1d7181418aa1c1001108e84160a909faf42908a0e82002125575b4040e4238a255c9ebc10010804041a1d43845e9d55a12550c9885c605c70eaf03a64865443622363970080cc60663819a80cdc24b30334819d41a0c0689033d0e9ad09409eb6025c22299d43c1001092a86dc46dfa19a819be0ce6067781b100d0c05da4ea72ea580940ba6b44b7020bc93aceaa47530e9ae7530ea921b4c86d54335019b8e9443ffd176c9456036221b150c4c866a066b81b700d783a820f181bfd9d45892cc1ffe8bb642ed22e38271c8b37433501ae91b4c066d0f5a862582e3092cc5db411796bf622fa0800840e422b220bc083422fe0800864c47ffa1718176c9456036221b150d8c86264312a19a819ae066d030a019640d9006ad035e01ac83ca085a144178565832623ffd74a0866a036e0e9790b8c0bb64a2b01b150c4c8cd7032c96529d2d21b5528ac866e3a530bb747ffa18990c4a9d324362a700119ae05ed02f62d05832623ffd1aee0da61d23a18990b8c06590b4527b41fff0bb747ffa35dc1b3c0da60313218650bd805ed168d05b21d1bae8912deea16a176e864c4e758fff82d90e89c3a78e8927408189a176e864c47ffa1b111b1c866a033701b200db806d50313273ac312c171428ac73fa138ce83a176e8fff42ed22ed90b8c0b8e1aed24e390cd406b106cf036980c4c8625430ca74c90bba05ed036ea15f119ae0d5f50bf35d342d90d8850cd2866c5beb219a80cda06c43d6b0b367405336e0c4b08ff24110acf73ff070d49dc39e682ab1ca687ffa25dc25c88d06434221a190cd4066d066f836980d940dbf0e5b218100c4a862649668cdb8dca428187a3c281878bc841c5d7c2edd13ac9c5b266d1ec809291ab424e705484326219516fce1c9b4a40a2a1943cc1308e5b4120596f412550a90864c4250229fc153e8a6e032a2df9ca40c19b00d94e6da0a707b1a0c6852ce080285dc4583a2c1915ac056a02ba015d4857c18682c7412550a908fff44e3014987370866a035403698153e862642a084e58939c19a40d90127373050401424b221fc08820749459b02b3c269c9386163d054842930dab53aa4939748eb1273824aa15211ffe85260939a1824181c06c84364a1b291b2e866a066b819b419be0cf7067f81a401a5c06a40354035f81b4c06760345034780db40dc7034201b7819bc0a9f425024e5d073416d5bfcc1e45272ed74e0c9886694336219a80cda0da6036f37fd824aa15210c988fff5cb10e5510c0812f746d3279e80cd406dc032a218740a84396342db0175072cc35fc28ff0fff42e401861c32cdee5bcdc16d46ff23804097004bdd0bb48da6436a279e80cd4066d033481a045090d77a0a908fff5c3c0e3547030373f1c8b2171472868a4f0f4c23058181e38104977815247178de6e0800849542a422edd0c988fff5c8d24e390cd405b806b7036980c4892f750930509c0c3a12ef49ffa195117ac060902a0812d40dba86de458ba9bc819ae066d044781a880db4066c0207218e4723238c71254a14141e3c9792703ce1960a908a4604db8a36824aa2edd0c988fff5c6da79e80c4892f750930187425de8654460782f580c1205ea05eb81b710dba86de46dfa19a819ae066d066f833981a5c0d77036201a880db406ba036501a180bb48639059b81281168c84b50236811b8089409e7427aa13d827f638c7137907ba46e06850503c621e491dde0790059b02b9c0b7491a671ac05ca42ed235fd19ae1b1637244e3a092a8548432623ffd0c2c12ef1bcdae2f10a820542032a236fd19be06866e05052a0296078d824b21935170c0b870767812940caa07c842de24ea85dbae250716405da4f7101b1126b285e54335092d1c5043ffd715a12e00312adf9ca3b41001176eb8a05bf3a341d0d088cd70336819d81a6c06ca02f2a17e5c4b41001176e864c432a26ad90dba85f9066b819d81a6c04fc44230455824aa2edd0c98892e1c41219a80d880da602ed24bdd12dc0b9f032a26ad90dba85f9066b834d827e42edd0c9886c8036e03718271c05e5432a217693daa4d66176e864c47ffa16d816ce05d41b9f8e07870ca8616030c0520566e0866a036401b701b8c05e54f6a86548200212550a90864c47ffae0e10cd40669068301a240d3406b4036c81b701b8c04a0432a218740c48866546d3a1b5128fe8cd70336834bc1ade068102c20e0f512ce045402072223c6c480b17420f0107409ea8a97122f0bb7425c213f108f80bfa18ed040045dba19311ffe8d6e06d3052050c4886264a138187425de93ff432a22f580dba86de458ba335c0cda088f0345019b0081c88f7022a04b882a4215040a8413ff09ee219a8a40c19311ffe86a846ab219a80cdc06dc036a941d824aa15216c14b7f825c10c3e3955064c468321a190cd40cdf06d3036fdbfec19310d888d8e4335019b80db806d51bee86548200a1b940dda597e6fcad8ba0a908fff468321a110cd4066d069701aa00d880da6036502a7d421806245093027b83da453ca092a8b9f6e05165048eb2848824aa15210c9885c93983054842a104fa82a423ffd09fc061d0c4b054847ffa27f8f5dc1255176e864c47ffa19a519ac866c43350335c0cda06b10362036781b4c0d5f034201b78176c85da4623232d80ca88b9f0250217200c3285dd02f68a17c2be415211ffe862546d321b5528ac866a0337019a41b1c05da5bb98de810a4c05056f4d040045dba2ad8156e15f21ddc0790078f8a1200b70379f0f231d523aff1397077781e490b349ec60a908fff5b80a14800a9a054a054b81498149e052405230dcc0176c85da42e202e786ed686040312a36990da8866a0336835780d64377210ac016e00a0a0f1e077781e400f18878d43c8a40b90c6c0640038ea500d5fcc2e3ca27c1001176e857e5b288dd3d101e05e215cd0505078f03bbc1ddc079003aa01ce81e3e0f2703c621e35080284965ba781e450c8005ba0a6f8439c633c063612f1875840c948728437301c6163cc4988fb04dcf46e98362e3c5b0fff4f3d04edd2bc413350312a19a819cc0d2e0358853256ca21ece6c5d049544972892820022edd6e661d4e1032078b5101e0bbf02f108151037c3ffd0c0c06086cbb0bb747ffa1b110d8c8d8e4335019b40cdc069a036401ac80d9c06d50312a18910c0805e91b8e217846ca2183208008bb75b8aa1310098a0eee427d365e85dba179517dc37035b5c814141e3c0790079381e310f1a85ba032008db9427e070d4a02abf98282873a82829f76944904a09b0e0da486d8436fc07bf36af9b7ca26180f04daee1ffeb6f44302027ec312c2dbd1b74dbc51dfc0f6f6d7705051b650dba41e3edaee08028b064583a2bb8b0bc15211ffe89ff1b56a18910ab40f8602cd03ffd0ab005560503014100f428799430c01f010b74236e470b21c350dcc06ea0fb0039580f528c96426501900139e89ae0f61040042a422edd1ffe8987026203bb913fe273e0d2086924693219a80cda066e068336279b568dae10a0a3bbe3dd20fff44fd815580c4a86041379014140f209c161e0c24a95b4c27b890a908fff44ff8da6126be06c84365219a80cda0cff034235d5882786448200a17710ab8055d03dc01e410a589bd60a908fff44e3027fc24e6d74e15cecbfe0800b66546832341d0d08866a066b819b419fe06ac035881b1051b8067e03510357c0cd8091e42472d944176c85da5b3b0d8b815fc857e420e810a020741001176e864c4262013180808080f05df8178815cc0afa42d002b3927fe866403308146047f4d8ac6ca2365a51c6215211ffe89ff6c3b05020ef5054847ffa1401052c2edd1ffeb64d1b170176915fc857e4623217b5b1e41001176e8ab6055b8afa82a422edd0c988fff5b1702bf90afc86254623227f80bda363c05db2d755161e0cb60dfc0680820021b110d8a86c6542c019a819ae066d033481ab40d02091e54238107456743ffd0c1006063fbf06b246b3219b40cdc06c6034136138818236e8200220b808322c5e379ad87e0a0c28be1ffe8b2e060bb5d486d321b510daa866a0336819b81a0c068106c70d7542ed43ffd182e1bcd523705ca0bb109ce021b011284f3c1108230c12810a822a7e1b4c86d44335019b40cd20d06034084e5cea843ffd188e8da65af706d48497298b8417089785dba1f082096926d0bcb0a0e0a1d049545c781720356c8b9f094106900358a9198335019b40cd2139751c90cde379b15415ae9a1aa12dec6f36176e86c8086e842382f2c7cd837b416f8faac331c32a415216baa8a4602921e2d85dba3ffd3a7805da4f1c138e8fb5049584e3012550c98ae7d42d88d709127e052e03a101d740efc0eff03de0327c0ca22e55569121481685c15215e6435b245bf03a5c1d9c0f0f07bd0412d58d8935f42968291c0a4407ac55d50f67824b21935634e353742e081708170c0b87065703b3c0f1007c41a9f81dd50a5a049542a423ffd6ac607ad45238c7d826be31f402502cd4c1f2cb57342d901f216b0407b4453f8c78845288b9f19ab81895186c05980573816451c4c8e2743730373c1c2c071e372b0907032002d790e308719471b21b981b9e0dd70379038180e120a0f15e821548493c1001092ab32602eca25bc173e3289114a2275909d49c564c6e21330136c066d0336040e82848d5640f688907031b023b80b50871646e783798493412550a90852209af8cb1c63e804a0453f8cd4c6a969c5658f101368651213aa08008bb747ffa5a2c13ac84ea426d01364381885ee02670c4d4313412550a90852609d904d7c63e804a059a9b33b82a42c88466b4852002a502a5c149c0526052381488684685861a5d83a7c0ee40770039a83b790edc8640031b01255092cb4dd1a720d3f46a1686e6037281bd80e3a072c0255242f812cc0649425021ca525c00dcf03b621c1814ec30a70a29040145d381c140e2a0e370394019250aaa055903340145169b285ce021005aa853b8b0d80802864d437281c600e5810be0324a1ca51b9e0706038501c580a2884c91a5c01db109a204d2020aa2b780af2090e1a5d05aa95fca1ca11cac86e6037501c740e1acad208f204781a620cd80080284965619a1b980e500649432522a98217caad50396a1cb909548dcf0374812180ba406fc0374025d9116e105608028496569382b9c633c04154255224380ba4adb2684ad29a0b9827ce0b61040047ffac3f420568618084a213a51b4c8da743350335c0cd206940697813b509ea89af0447840e9a4686e311d6c0e7f03d88af8811dc06361a4aaaf9518fcc2520de48de643730373c0e0407062a5304944379237990dcc0dcf03810c4290e0c54aa603e345d1a2f0aeb468e6090703200c64c69048474182fb0958326a59e509248c66037921bd52fce86e606eb832380e040e0f03960395c50b261c22cfc855902a9057410dec8dee43730373c0e4807280384017711ffe8620048381900147eabe5464b22ffc0c6a309a56b21d66080284965a29a209c08cc08ce0261012490de4925f2fcf040142ee2d0b5686c2be242ae82af8092c890703200d0b10e308719471b21b981b9e0dd7037901ca01bdc072d038481249217c08e70324a12a90a20054557a1055902a9057410dec8dee43730373c0e500708685507aa66d3090703200b5f84838190057a0ae6842880649824b2af6c326c1255092c864d59b1213b826b230fd188b04b800940896619e62d03d14cc0a6707afa1308120e2bd04a410927980f81005092cb3fc441381198119c08cf020803ad90eb284c20249237992fce8dcf06fd81c18206476d6092c84c219ef0aeb467d00f4e47aba241c0c80304902552227c08e80b970b3ca124931fe8c660379215418264cf982cfc3d9a2cfc08ee031b0cf843738c42a113e0a7705cb947199e721005092c85dc42ae015740f8287aa459b016051c2c870d437301ba80dec06f42fa32be218ca0f4e820021005092c8e9f03b901dc00e6a0ee7476f21db967308af6059b0b49c65a80b6e58cf012a925f8089f0230a281808a4076d497ba36991b4e866a066b819a419f60689034d01b200db80d2f19d0a4e3966fa04590982a1055135e578e0c988fff42eca12e10b8c047e432a226bc0c3a4c160c80063619b00ce4d172ec516092cb38603252192555aa0555085f212a90e58889f023c01b980df212ca092c87284394a1b981b9e06f6037d012a9113ecd8e176e8fff430e01795132e1ebb427b04e986ef2377d0dcc06e9039601ca8a89c51fc25e45206176e864c49c98fff828087a08282079a95f103d390c800ae704838c64d97cc11e09364cd7c0a081db24fc851364a6604c2028201e592cfc3cba26be32c7028232c8836a2cc390cda04cd3197054845dba1931669a18b9432732dc820022edd1ffe85dd0e30a19a80cd206b402c20cc650a908fff42ea0cc0845288a861987030dc312c1001092a8bb745b38cc980bb28b9f025a825bc4528b28919090637113ac84ea448ba19b40838066c067d01b28d2e41521176e8fff42ea0cc084528947f0543018950c4cb2890e0c217b84eb41765271caec44617019b439ac869204eb213a9106c09b6081d0bb747ffa36990da899254335019b4186e0dc603490199517f413aa0a90864c597f0fff92f1a5e88327032d80cb82a960860862682ee26030205c14170f8da1bc90de886f54ab1a1b980dd40dd7039601c341cae10be02c1232590bea52d6134c108628301cb61bbc8ddf437301ba40e3a070c372b0401480a8496854302e7c323605e54ca184acc36441259649a5fd21bbc8ddf437301ba40dca071d0386040b8a62c275909d484cd026611dc993f32ba832623ffd61fa132144eb219a8132e0da60e30818950c4c902b0617b26d98fa040210ed88b6719502cacd92b440b91b7415211ffe8541195388a513236061d0312a3699324a866a026c1d6a83262193831b898b94336813600d2413aa08008548432623ffd140c079542a08ca2413ac84ea426c026bc651a864e0c6e270cc0cda0626433625a587ffa8a51173e061d305706904349219a80cda2ec4394f06f646f7a1b980dd20e16071f2a0884878c9e40f30052d0261326b832623ffd61fa132144eb219a8132e0da60e308189520561c560d5b2331cc6541e6863e81008473b81d5812cc324e079b212590a909814437921b980dec072c0255211d030540f2e453f8c954140c1e562fa889ae034821a490cd4066d0c6e142f82cd324988172abdd1c7c84742b0d0401424b260510de48de7437a21b980dd206ea037281bd81c3c0e2607270377c0e1a04aa45030c8c808c28ae7022c8585c2c0c10050bb8864d47ffa18800898089f0230010550b0a0aee0983a8db90b2485fe03330c3f82cd05818200a1771131c04c8039c03a980f0031fb4290014100ef293b218fb03b5914ac1df20a908fff467fa1a010d02868243350335c0cda066e033481b200d1806a5035501b5031b80d26054fa189513ac959f0a84104382a42c7ac0ef88a47138ea132861fa275a1ffe8d064343219a819be0da606df818955e88189a0a1231e7076b24ec938ec243c6394848118eb2247d8e74125538ac85c6026d071850bb284ea433501a491a0c066d176204a0824b223b8373686e6037b012a914ee155a0a2305540ae8214453a4e1bda098431c5453b8239c2cbc1446638408ee031b158b824aa12590a90864d4637019000c7a0efb42910444d0dcc06f60396012a9195e8966032c0128145288d0743422150019ae066d033f01a880d3a6f4a092a8548449702558603a852002930291c0a44c5c60dec8def437c21b980dd20dd70394038f81cbc102e3e6f29642fa105520ae8237b91bde8dcf037481c201c0e5efe092c864d42e102e180e980ecf03c401f100eea87ad43da21f210c80090705af21c610e3286e606e781bc80e500dce038f07ba9205c05593e5f04964326ac3d561fa316342e082e180eea87ad431b023b8098405a84b46871698b0a3a998314125962b684a603aca3ad956b23a7e62aa3157588a2c5583d441db90c6cc54e0f7031140ee504964326ac5250a640a6703b821ea111dc04c20aad0a26988a01cd40edc8ede5899a11e40c802c360200210050dca2722420aa1358084409bf0274a1db5132c12f7420725bd86d3412590c9a864016140b0d50dcc06f6038c01cb00e6227224255242f809ac054502430192509d2872942648373c0e0c0514429e032bd174c0cce509a216402d8435e961f635ee61ec2bad180f8c2541e9c88ee02610c4290dcc06f23029064d437281cb060709eea429e05380a8ccb9d1159e236d459b06e6915dc49860d2086924335019b40d9006dc036a12cd984bb05f98438c3b060c430dd076f23d7c1cfe0f4e431b30488200a125908cc08ce046781d651d3e8756453b018d8144c870646e7837980984124a092c864d58310c3550a640a6605338af5c3b841005092c85dc5864215700e8c07aa43b9218d811dc302f438aaae6038b4c27c0e6a076c43b7218d814ec0640185ea15640c9293820e512c360200a12590dca06f6038e81cb04e4484aa485f01514090c30a70324a1ca51b9e0706028a211e4082a885702e921348200a177109a404d105e7a1055090804e1425f3096584bb099824b219350a8a05462c9106360633305b831b073e980f81901844417711ffe862002aa057410dec9cca437301c140e48051442fa0c268483b0618200a12590bb8864d42e082e180e980ecf03c401f100eea87ad43da21e750c6c0a760477016a10e2a87164717a1b981b9e0dd703728383c0e3a072907070145109a404d105e7a105518fe04820270ad8095d30ed68a8c8af94493c18d818cc1b8c43d50c15160ac95d046f7a6e34e65472d924c0c0c2092c86400483861f8609204aa42a28444d0dcc070205079df993ff9cca824b23cb91e9c8a7604770c0e10dcc06f20382828990a108e074374837bc095495d037090496437b01c08095495d00284012042cbc289a299c6e0a080285dc455f01ea911dc16a60c9a90be0a420caf8324a1929217c9df5205d0bb7430ca17952136367a092c894f56bd049542a4219311ffe935f0dc80bedd121e300602eca2e3812be05c902e40bdd8452886254663830dc153e98ca4354a6f30e39412550a908bb7432623ffd0ba82fd44327033180cc206640312a36991b4e86d4436aa19a819ae066d0337019a40d7206c8099081a300d780daf034901ac81af60db706ab02cdc13ac84ea454fa14d809582fd845b30bf6d0be00bdf168f16aa062f0b478282075685dbabe085efa9c7916dd0bb747ffa8a5138ac9c614335019a41a0c0d4e036081b705f84062545fb813a90d24866d03552f3786d3a1b510daa8cd70336819b81a1e069206ab027595f6c13aa0b38bece0a90864c57c6065482a4219311ffeaf4e4336819b019fc068103468347c0d2406a0035701ac81af606ca036c036dc13ac84ea4d148bdc40c4c8da646d3a1b550cd40cd70337034181a9c06dc09908343c1aac2f7602ecabe2d0c9c05393835054845dba19310ca88661033202a7d0a6c2f804643a2f7c318cbdf538f2284316dd0bb742f2a5aa817f604da057d890485b7412550ba8095f02e481721228c1001092a8bb7432623ffd0bdc05e545fd0718517ee04d804db013680cd406254207234180d2806b409908369d106c041e020e0335c1a1e0d6f06cf8bd49196c095f335505484258214e4423a18661ffe86aa06c301b500dbc062543132ba7c5e88866a5e6f0bb7432621a4038c209d642f70bce50c9c0cc706630650ce0c41931386619525e6a21070bb3049542a42842432641001092a854845dba3ffd130c0987026201314098c0e6f03a903bf80f020786078701010101e0bbf02f1013a50d2086914349234991a4e866a066b819b40cdc0cdf033a833ec1a0c06890350835780db80ce7033e034bc1a7e06ad06bf8367c1b5e0679035501b180da806be06b3818950c4caead177301da90a4c0b6702da8bbd1125cabee092a864c47ffa12815db0aec41745812200bb28cb6032a2331c0c3a04560971049542a42243c0a5a2ec102502bb3808e204c2176c2291c0a440ef74b3f0efa83262bb100bb28cb602e5219510c5c102b066381438b45c15210b640f0655f103bdd148e2ec402eca16780b3a143a092a938e44b798dc824aa15210c98892e1759216c8171c0f0642ecaaf88198c0ef7432a2291c11bc54b25d5c0f06574c82b38b7a42bd85b7412550a90864c4527016d816cc2e9844970ba645d3e061943270172436e463720a90864c47ffa30bc14de136f0ca905c84f7b0495432623ffd0940ae8b174601e11185c18c749c70331c0c3a7b9a0b0cba1e092a88bf506d27558b7ac15211ffe845d0282011280ef084f2461781524271c726e08008bb7572ea261c0988077e03c3013a55774b5fa080285dc42c282b9c0b34236e4dcd215a815ac0bcf420aa17f898441bd90dcc06f2124d06c406d32d37868321a110cd4066d06d301b2969c4b1a05cae852002968b1b05caab3ca5b5a05b85c9f054843262327c0ca20edf42932d2296fcab92516fc0f0f07bd03e1d6d0cb9110a5c0eff07b701ef1699412590a9085dc4326ab3c9148e0522171121708170c078803e201eb50f688640048382d790e308719471b21b981b9e0dd7037901ca00e3c070909a6215640aa406494f97a28fd0c6a61b2080285dc47ffa18805c12841404c7813200f0005e605e701df11df6adeb03200241c147c8e0f438421b981b9e0724039401cb4184c7cde092c864d56d52299814ce07a847afaaf410c8009070707a1b980de4072809a621564a96cb1b05bde2df216d5215211dfe2dec1dad054842970b7b03b8415210f78077542932cf2824b215210c9aadda45bf01708170c078803de0b3c90a4407b443200241c16bc871856da07198200a15210bb8adc444c7813200e700eff03c003c3c59e48a47029101df11df686400483828f90e108dcf06f705740b3f412590a90864d56d0a14b814cc0a6707bd0b3c90a440f5f43200241c57a08e0f438421b981b9e06f2039401c78205c1419124f075d0767077d1679415215b428f6e07c38b3c90a4c0a4702910aeb43b9415211ffead0456c3a3a5c209686c443632363926be866a0336819b8148e0522036401a480d6406d503d623d9d0c4aad3107c7a2bf95a9c15fa0a90ad3216792291c0a442d7355af1bf68324a2a9851fc19311ffe86904349219a80cda06c6036a02ed90bb4a0ac0c4d2d4746d321b510daa94564335019b40cdc05c40359036380bb48b9e09c727a0456ea8afe42bf22afc15be2b5e16ab86e310c8009070261016c121be1c620c6c08ee02d521c550e2c86e606e781bd81bccaec608008bb7483b22fd8085205e542f804e9832623ffd0c4a8626569d21b210d949ee24335019b4198c06c4036f13f882ce0b4cd5a6a0bb6565985da836226321662c3a3d5d841d0968a4b49c3eaa902e438ea38f90dcc06e90379037bc2ba0a16e1bac92543e7304c2092921834faac2edd1ffe9541435421aa91aac866a0336819b80d9018d5034901b5438ba179637ec07b95685855050d5086aa4335019b40cd2a46e0a908a47029103d3d57543d7a49d6415e0d782d1a0a90ac6c167ca3b7d0a4c1541435421aa90cd4066d0334a8e482a42b3c90a4c0a47039a81db90c6cb3be26be0bb6564a05da82a423ffd0b382cc3436221b191b1c935f4989019a80cda066e0523814880ed886c8036e01a480daa076e476f229d80c4a8640061b0b3141dccabf9560921ca10e52847803730373c0e3a0706081701451099204d20274a1358a9a42edd569aaf0e0a908bb642ed21710173c2c94452381488591e076e476f23b990c802cb3436a24add657c19311ffe8626465b1e08824aa36990da8866a033683418271c86b2025027a0415fc89660773a2afc59348a77023c01304113e05aa4e5c04b2824b212a9585027ff161c075842d5419311ffe9d52114a2aca49c741005092c85484523814880edc8ede43200afe50e508729472b21b981b9e06ea037281bd80e30071d038b01c34205c2c7302d5211e008f204aa538204158200a17710ad40ad605e7a10550af454a20a9087744825a14989afc12550a90892e024c8126812ac2b31429001498148e05220efa016e057742bf6076f21db91dac077003b901dd40e6ab13e0e3a072c081710de8200a12590bb88640031b0b0a0586a86e6037b037dc0dfc071813912b0cd0954881e02a2812180ba405b044bb2301808b8138a08f22c33437301ca00ab0192608028496437281bd81bee2722420aa12a9090a085702a293098200a12590ab205540324a1ca10e5286e606e781b940dec0718139121c18095484d60243012e409d285b04264810b50ab41005092cabf9439421ca50dcc0dcf037281bd80e30071d139121c180954902e026b01514090c04e94264817480b60a2dc4577015510ab419250c9486682cb304964326aaf810b8205c205c301ed10f5a8640048382d790c6c08ee038c26f4c2d4437991b9e1c5a0ab215d04a2506498dfa9f5585c71e62824b219350b382ba615e7214c814cc0a6707afa1ea10c6c08ee051321c150dcc0e0f03200241c28f42edd5750abc2436223639569a066a033701b200db806d50e8785e585dba2ed90bb485c90f04251d9572885dd56a30fff434821a490cd4066d036e01b180da821100c4b15d009291bf607ab2aea83d941d180f6287aa4483861f8b3f4ad7856eead720802849642ee226380990073803c003bed0ef8863604770289d0e0a870643730373c0dec0de652430fff559ba30dc0c4a8da7436a21b5528ac8cd70336819b80b8805c805c701ab40d2406b206c701769173c2b5815bd21e000f100efb55ac877c95baa1ee00f8807b155ac87aa95b58ad7d0f748f5f43d421900120e0ae7031b0a71105f412590c9a8b8605c381d30094a065503e421ed10c80090714e224ea95ae239fd56b21cfa37ec0f5643d921308b3f41001176e8afe42bf22b3917f6041e09d32b4d05db21769171cad16176e8fff4363236390cda066e035901b54ef2c1001176e9e0846d321b510cd4066d06af01a480d640afe42bf217c029062b9a176e8fff4e79017950c4a91030d91064c47ffa4d7c176c85da42e4875fd4528866a0663105885dba1931178c0bc706270313c0c500652065301d380ed0076903c501ef80f8c07cd02ef01780193c06500b5d22718524eaa881580216c45610ab0905bb8a3203bb4ac182a441521560a852656032b0205bb8abbc3bb4a3f816ee1dda55a82af94290014b455e855a612ac045d5087054855672af68845902e956b01dd955de89561464211740b6aa10e0800849542a4212811a0c8684543c019a80cda186a467f81a400d4806a806d3019b0205609d6427522a7d2b3e053a420722858109e245e121ea1ce0c809ffe092a892e15638152155922aca42930148855141dda172e16aa51fca1ce0a4028fe2ad30548554781dd90a4c05b503e4a40b90c1a071d438f238f91c7e86e606e781ba40dd4072806ff01c200e5c0704085f0aab114ae052a03d72a2443dacaa94554886a143350369830d4902b2ef71a700a91064d4af081ed50c800649431b03198141e0caf42a3014790a3a890e050304e282a423ffd0a7c05490d4f8189536ce189a121e052d02a42a1cd0a4428694c4607b5824aa1259540285b11525a2598125c2a6703bb255a437ea07c94de6a16c80cd28cd643350335c09840d7e0362036980d441814543481bc90dcc06f60255211d0540c174044b785d982a421498272e84390244819a519ac87c943350335c205c8d3e035101c751c7c9825037301ba40f6a87280397014a80c8010be0324a18d80f5c98852ef72a4203bb24e5d087004390336219b40d08298b20730495424b215211ffe890f029686fd40f929bcd42d9021980cd28cd64336219a819ae066d0261034b81afc06c406cf036980cfc06a2036101a100d2a181454348189911f61039437921bd512ac06e606eb81bd80e040e0f03960395c095490be13e6817400f6a85d9428ca14693aac095f02e4029f809c812740c3315d030190b3605679cab82e2017292056079e429e969a824aaa65912cc092e14fd22ddc53801dda092a854847ffaa7000eec956914b3a19a519ac866c54ee219a819ae066d02a5013981afc06c406d3034d80da2069505db217690c4a896e030f213e509d8902b3201049547ffa19a519ac866a066b835f80d880da603510357c176c85da431322e78096a285f0c1281ed50c80090714e201f252cd06402205c8ae7038f250602d841255092c854847ffa1498272e84390334a1f250cd4102e467f81aa00d880da6038ea1c791c7c8bb642ed218950dcc0dcf037481710173c04b504b7830d80df20e2706f781235153e84aa497e0166815ce0469029a02c9d08c012ca092aa93a14c501dd9272e8438021c819b10cda0684025022559421c243c2ad20b7b024aa152152d686c44362a19a819ae06690683034fc379a04a043e4a1308205c871d471f21c810dcc06e906eb81bc81bde0dd6024a27c3408d221590f5d0bb642ed22e7852c61bcd03e4a1308301840ba092a854847ffa19a519ac866c43350335c0cda0690069f01aa01b4c06d10342018950940895604af812b40b900a9f4bdc014341f2e853e03d7218d80984061e424a229f809f006f24a8ca1ed509d086e6063f81324204272160a90852002930291c0a44077643daa2dec525e8669486a8cd68de681f250984102e438ea49850dcc04822227054854560a4750a400526148f07768ae8012a90900124a16eea1ca522629160eed069203590275909d49bd10801156905bd81308bfa41255121e28d944970a3f9272e84390334a33590f92866a066b816e80d8806a202ed225bc2bc207b551b7214a907641001092a854847ffaa12c51b8866a033481b4051c8866d035301aa80d8c06d4054fa17690c4a84b5030f212390d04866e0693027592e7413aa08008681034902479091c89d6427521070b31c125519fe06c426a1054854598a32020728d06543c019a819fe0690035201aa01b4c186a448f22759153e902b2cc90400545f219b40cd80681034902479091c84ea42351663824aa15211ffe86aa036301b50176c862543132257c36ce2a7e092a9397421c010e40cd8866d0342287d8200216c4510285200ab4a295c0a54052d02da81eb90f6aa8911449040e51a0c8d074342219a819ae066d034801a880cd815e50a82213302074117543cc152114fe047c0af0a1a850d44866a066b833fc0d2006a8066b02a7d272e1504450b09178ae001dd90b6a249d0f932879094106f4437501c351b742559388c34190cd4069004eb26b10275467fc3bb415210a4c0a4703bb27d543d74325d192c863d0a0314fc82a42291c0a44167f0f5d180c2b050aaf396d04c205bb9cb684b705da8212040e8200210945734100108322b3a32e010063a0010020a8c32be0d8886c64335019b40cd20d0603409d5083350335c0d880da6036109ed02ed4125512de04b4355510d008010400424722bf90850596a092c854845dba19314e228604140522f1c189c0c4f031401d380ed2078a03df01f180f9a07c945b781848183e102e43ca21c750e3c8e3e471fa14980dcc0dcf037481ba81bf40705070b01ca00e100def039701c10095490be13e6814200f6aa78307cba58b80f5c8a57031b056050a780a264289211e40a0813524f980f06500b0a8e0547830fc2ca492a50a9085261119887bc272e98420bb8864d47ffa18800dec8dee46f7a1be10dcc0dcf03748375c0e48072803840381c1cbc10be0324a18d817cc0c66050783099195e8bff02a3051d82ee23ffd0c40055902a904bf10dec8dee46f7a1b981b9e06e9039201ca00e100e070324a18d817cc0a0f061322ffc28ec1744657c14a939241001176ea7ac44c30261c0988078113d981e110b9027bd13df81848777415210a4c13a21ffe86904349219a80cda06c1036301b500bb2a1070c4b0b3605b782b3c205c871d437303858dc3c16e0092c854842ee29e3d0a4005260523085604f202791030901834183e078d478f03bbc0f200bcf438ea1c791c7c8e3f43730373c0dd206ea4e5706120ea906120e7505dc430901834183e2777077781e40179e871d4373038584f028b3605679b8783c9217204efa05041e2d0fff4815a11200c300da64a0d9cd69119887bc272e135f09d909c604a66272c424b217710c9a8b3613af09d7d0b820b8703c401f100f3a8bcf4567811400e3a9383163d27484e8f0401424b21771104c082702330233808d00bcf456781c750e3c86e606e781c540e32246d42d4a17100c8c05d945cf0b5e82820e778200a17714e588b361390a15700aba040142ee23ffd0abc079a422809cb50dcc0710058f22c7d0b880c2702eca18991b4ca5ad033509048b53c978824b41f05390c1ca00e100def039701c10095490be02a281218c3848d4024b4166815ce2718138e214103bcc14101e6e902e45679cad82e40979c0bb2a41202e8262e54d9c1b060aac9c3a0a541ed20a543d7e0a90a532452309bfd0f1407be03e301f340f928b6f493b04850577082f90b04856a3a0705b81371810050bb8a6f442ae015740f700f7f43e20978c2c147ba44de285051e4f26ef52f20f07937609bad493a3b1a493a3a3e49528ae70200a12590b34236e52fca60b82271660936ea26181dfc0781078709274783488cc43de139709af898344c180f0707bf81f201d1e0ec603dd0505c2c3626ca4d9b066a38c307ce535103ebc7d74100108028bb742ee23ffd15be057802bc82f3d082a85e8020b0103923b808fa1358849cc0bcaa5ad0312a187038c2866a0338019d4e3dc1b210d9286ca43350335c0cda0cff068b81a400d500dae03700353c0dbc2100122f0401424aa15210c988fff5332217204bce85d94939a1824173c06c84364a1b291b2c866a066b819b40cdc0cff068b81a401adc0da612cda1a880d8406b5034f01524095c04ac029b029bc420e05d042c20245d0a0c0f56479b284850c488661058b223d80c6c04160613814612fea0abf105f2105509ac144e0e81a10b909a406ed507685f68200210051ffe8f8e42cc81f494c2092734304830380d9086c94365236590cd40cd70336819b819fe0d170348034f80d5006ac06d701b800cec0d4f06af81b780d3c0d7602b2015c442000b3703e8a245d11f4040e422a810584b66041550af811641eac8f9e431b01f610faa87d943ff03ed91ff407dc47fb81f790ff40fbf47f781f850fea0fc747f383f3d0fe40fd647ef01fb91fae07f103f403e990fca07e403f101f410fc005a507df03e7d0fba0fb70fb513b202820f3685030c3f82db237292d1a5e5870b21c310dcc06e9037b037dc1c3c0e2606ef812a925f805d2022d0164908c2858542a881138b30c12590dca8dce437421b981b9e06e9070b0389c1bde0e1f02c0212a9159e05d2022d016142c941660fb1c17204b8817664bba236e52de864d837b038980954845a02e90592824aa12590c9a85c102e102e18170e074c0767812940caa24ea42e4017654b8892734364219a819fe259b42560245d11ec0ae70eaba36e832623ffd4b5a06264312a30b8198c8a521c2c870d437301ba80e580e56085f03259192e863d291905484317218c10a7204cc106c0a9f820021b510cda069202752541109b404d90c92a1338207412590c9a8532053383a180ebc078003dc259382a4219311ffe86a8054fa199045288c2e49e104004200a15210bb88fff43e728db91f5c8e16470ba3ebd0dcc0dcf037281bb40e30071d037881c184a6c866a067f834381a2e0690035401ab01b5c06e0129a249cd0c120c0e0364a1b2919ae066d033b0353c1abe06de10800245d11ec08fa0207215c8082c0415457701f454aa285c804470176509608b9e029b029bc0b6087a843cc231f80c6c051242690bcf87bba1590166c0acf03e821f491fbe07ec03f481f980fc407e007df01f741f6e0455022c83e79085c87d8426b01f68139e8f9f4264811e90c6c144a0d90127309d9014103cc412590a90864d42dc09300498424c54293088cc43de139709af8931d4a0a24be45330299c1ebe864011b7238594a2286e6067fa1a091c1e066a0337014750d900d26026b049cc275438590e1a86e603750383c1cac051e4325223d80c6c0917446b07a8824b219350b8205c205c302e1c0e980ecf0252819540f688640032623ffd49b0864e02e48176549d48c2e0b5403ffd1b4c06264312249cd2172841e1ffe862007cb22cd846da8acf070b2385d0dcc0dcf037b01c440e2c0726058f2163929c814650c350495514a290480bb284ad04af817201f2ca45651b6a19a81c2c8cff03730245d0e3008f616bd07c803dd24be828283c9c1e3c92fa1dfc0f0e497d07be03e6815210c98a36b4328032fc0c9c239b11f1892c10a4c92ae1b8c7b560d888b37433506b9925421b110cd406690a63092a546a492820a0a1e46266a248e124e217200bb28b9e124da874c493c0eef493b213b1076236e924981ec90f228f0707bf83a3c1d8c15cc0b0da32f828281e491dde07901076236d824aa15211ffea1ef09cb890480bb285c402568257c0b9024564335034f80d500da606d707234153e86254312249cd0c120c270365236590cda066e036f01a7842382155111e24678200a125908cc04683ac71f6049310b068326a91614282a13d4320018d80c9487284394a1b981b9e072c0398032bd217c84c21d1e0ec64877068e0364049cc2764244f4e51a14f9223c19311ffe8625522301874198e0c37026e91008d4f9ca385dba19311ffe862543132331c38309c9b42f7019b40d2459720802854847ffa33fc1a7c06a806d3036b8391a0917454fa189524e686090364a1b291b2c8cd70336819b80cfc06de034f023f94238042210aa888f0282e1d61020aa90581eac8f8e431b011e40ad816aa427a8ad6031b011e42d541001092a8548432623ffd0cc80cc611fba19a819fe0d17034801aa01b4c0a9f4312a12b00a6c0a6f0939a1824122e86c95090a335c0804067e11fd0400424aa15211ffe8cfb0364049cc0c4a86d4436aa19b40cdc068103490355809d48a9f42560245d109e23fa0800849642a422edd130c09870262813181cde075203c08203c177e0efa47832505c0c8014df028283bb90a4c23bd1076058284408a36d039421e112c8c06e602e4012a925f80e0f02eca12182c3c8b9e45b90496436221b150d8c866a066b819b419f60d2f069f836bc0d0208fe11d0012352a24050e10760582844088ef751b681ca10c6c164603730513409548e0f46ab049544ab812b009e405040ef1040042a422edd1ffe85b6052788e2d130e04c411c62305809d09ba60349249a42ed41414777412550a90864c51c001769176c9d7e43320257c209e9277153f064c47ffa1b110d8c8d8e4335019b40cdc06c806db81b54209e06444330062587ffa3058446621f03ecf059a3ec30b3627ab06c1420f0496432108d390e9c076903c501f180f9287b54a0b8190029be05051076088112c140728437301bd81c1e04aa497e05879090c05d245b90401519e85dc837b0383cb39410050a9085dc4b0d88cf9130c098f026401ce01d4c0efb4320088c80ef88524109da2d98282a31482ae015741efe87b142c1219001c2c94880e1b06dc436f219a80cda0d3e034e94578320058282b108401424b217710e50872943730373c0dec0702070781c18095484860b0f2147909bc09be0507a1055179e8636023c8269c154e14520a90a30f1185a39bc46181cea0a90878103c82149916cc1521282e20ec118188b650a4c052403aa224b820021255092c854845dba19310c9a8987026281d481df48f064320088112c140728437301bd81c1e072c025524bf0090c161e516e22e78174c0caf432c019510db88504033501de11a5c06c40537813c912bc1766430a961544fd21348200a1259174e222e111e0167042aa22bd4233011a00ea88ec643aca3ad93ac221ef031b01900272e05a942d42192945288acf0394a19601b9e071c0b9d224b50f784e5c26be2294432c017240bb28b9e0a0b8586c41d81d611155a8aa50c801d0350ca87b2839f086887ab412590c9a8636032521ca10dcc06f60396032bd453a07b2473fa1999143a15181d1ea194461f01771179e856a02cd1f6c832623ffd0ca886dc436f219a80cda0da60365049cc38c206264dbc9ab6824b258284506220c1ead0401424b217710c9a8636032521ca10e5286e606e781bd81bee06fe070781cb00e0c07220398012a9217c04860b0f28970417c842d060301055179e84e242b7011e4134e05aa42fb214510cbc055410ca227e84bb419351ffe8b9e05d301765195e85c402e484f710a780cbe43350309c1b4c2126031321824d5b412590f18878d43c8a1ce80c6c06400b05019290e5086e6037b012a9140c05d22c2b040142ee2263c09900738075301df11df68640446514c7266b160a031b014752b14192a0802854842ee2142411ac0536110fa263c09900738075303bed0c80160a1055851d824b2885c0f648e8f0763019002c14220b2b11049642ce087d00f1a8754039d01e400c80161b10760582844088728437301bd80e040e0f02552283ca21c12590bb8864a464b218d0217c8bcf4a7e01cb50aec04aa46e781609090c071902d20b5f90b9219600b9221df49cba19a519ac866c466f219a819ae066d066f81aa00d880da6036101a100dbc0d970939a1168200a125926be05d945cf0874c439488ce023403ad90c8021cc16bd040142ee21574157c07b14320016b50e30a0a90e33040150d12207c1cfe961b0eb0883b00c8021bf437301ca0ac4417710c9a8ba703810383c0e5807310507832bd217c0546064b233392ba6851e4394a18001b9e0bcf437881c700c68056a023d016a50b548b5702e722cd82c04586c41d8219610cda1b980e50218f0c950496437b012a929408ad624f51d0342b5127a832521ca10dcc072c085f1caa82ee218d03a060bcf42bb0573d0b048dd702d2038d82d6c12590bb886400b02858550dcc07280325232590c6810be4a7e02f3d0e5a84aa42bb0373c090c07190b6105484326219510db886de4335019b40d200d3e0354036b80cd8069d054fa4e5c141c20d84286a13343174152111ac05360286a245d0a2c2a7e0a6c14360f9086121e4f21430a290401424b217710aba0abe03a301d840f5487b1431b019000c948728437301bd80e3004aa42430b5f823c8415861f8b2783d8884f07b3417710c6a75061eaea0ec3a4d040142ee22638131e0efb4a8d09d783590afe824b21bd81bee09760955053c197d0496437b0383c09548545147f0f2703c801e310c6c5966176e8fff431222fbc31345aa06d341001081c84d0042789cf82c20b1682a4219310ca8862e02a002838286c3ffd0c4c86254e49a841c0b9017660c988bb642ed217249b5c16d8209e1ea53afd095f09b793dc8326233182e841001117ea0da44430109820741001092a8548432623ffd095a08d60256011a82c9405d9454fa10390cc81571032a2273d0cba8c2f09a106e60e430e164386a1b980dd4072c072b1d5b8200212550a90864c42a4819700ca885ca45cf882ed12ce20ce122f0fff459788be84e7a4e3c50bc152108f80a7f048ba2a7d0a14046c08ee0a2f90652285808d81735139f040047ffa11c90a748402020e0186029fa845644f78624824aa17589eec19290b6094bd0e51040042a421931153e84b8432e023dc08f806544207231d82b3e066544e7a4bbc26ec32d89c74383d0e1086e606e781ca00e5a4386406e2064103fa1b110d8a86c646c7219a819ae066d0337019a41abc06c8033e01a040d64067a045f222fd4108208e43bf16508200212550a9084a04fdf0259c3554848c42920106823941001092a8499102a2203cf2141001092a85da45db281dd0932205444079fa8824aa193140de877e024e019442ca096a60d9304954250225b8117c8cef433c219e50cd40cd70336833ed022c3ffd1a0c8d0743350335c19de0d7e0362036980d8408be445fa1769176c9d560f1e0624824aa24b8408805da45db22578117e8cef433c219e50cd40cd70336833ec1a0c0d5e3fcd049542a421b110d8c8d8e4335019b40cdc0cfb0340819e8117e89572c9b0400424aa1521176e9fec44c381310098a077e02020203c3ffc86c44362a1b191b1c866a066b819b40cdc0cfb068301a841abc06d9036e0371819ce0d2f034081ac80cf408be445fa8049125c08d72c9b049542a4219311ffe84a04b1f025b8096c0967063b06aa915cc0a97057d21580112e9ebb04f3219510c421996092a864c42ed24cd4276e866a0677822f912dc04a04683a5f5919ae0cc60332019d81a6c04fa115f0495432627ea109380651086b9650833e01ab40d0206b23f9905d8454fa19702e5459410d9086c9436527b890cd40cd70336833dc19fe06ac035881b100cfc0d5f034201b78176c9fb20200212550a909fbe449701720095a13df42462291811fc8402021402b3857d41001092a85484250212d4091c848c4292011c90804041d05730afa824aa1931266a4dca092a895702570a1e83e103e3d2096926d2ca10400424aa19311ffe93f44b2821b210d9286ca46cba4cc00cd40cd703368337c19de0d7e0362036781b4c06c2036881a1019bc08bf4fc0a24b812dc08a60453817690bb2840e42d9075582b9605ca43122193830f412550c988fff425022578088c05d94f1e017410c48864e0c330791478f965087ffa1824181c0c1703e483a381e0c0762397d0ae70b0105c63ceb048e49ef812d4250415211ffe89ff09d91d71856785808ae81f0d85738b0682ee21c740e5810be0f97a39590dd4070d0583a2c190ad052d20bb89f4942ac857410dec8def437c21b980dd20dd70394038f8f8047c68217c1f070f88817710de407280f86a325d1bde86f8431a8319c0dd20dd7071f179d837424750f83c42f8f9741b98a714249d09288481048317e983340319c64bc7bb42ee41935192c8c97431e8319c657c6030282e1f1b437921bd52ac686e606eb81cb01cae10be064b218f418fc501e2fb610060e58872e472f21b980dd20dd7037901ba00df07c360dcc06f6038e87ba0080284964493a125108ea08e7270905dc4372a37590dcc0dd7039401c803b7a325e0f5a85dc42ac07bd03dd486e546eb21b981bae072803901eed82ee21bc90dea86e606eb81c741cae0c96464ba31f8be745960200c141478f41bd51bae76fe0c988660022b01460c7bc1b210d94866a033681b100d08516a0eb29503437921bd50dcc0dd7038e9dbf85dba2fbc9fac14a054fc2edd0bd20bd713cd1d261eef040045dba3ffd130e04c502021098823b011d09e9c30bc32ec19350ab205520ae8237b90df08dcf06eb81cc81cbc53961ffe8c2f2ad505be0e6905be1d3d05be1dad1eb2092b06de3a650614062b065d84b3812d02d4822fa080093890821a13a5106c22fe080085484aada4e243b046e5e176e864c47ffa18990c4a8cb6030a01964176c85e54363217e80cda79ee3d021e9046d321b5528ac866a033701720e94419311ffe86264312a185439e48c37032a21b710dbc866a0336836b81b6c06ca20dd064c47ffa1938185c14600c4d16a60dbb0db7190d0da6436aa19a80cdc0d8e276f0bb7432623ffd3a7805da4f3693b785bd816f0773419a80d620da6057f215f90c4a8ac605fb03318d5b42ddc0b743b9a1ffe8bb64a2b01b110d8a86c64313218950cd40cd7033681ae40d9006dc035681af00d640b37020022edd0c988fff482b878c00bca8c37032a230b80cb205a142d1210742b2c1001092a888604ab81039084c1232092a864c4663025b82e8419a80d620da602bf22bf90c4a8bf605631cf285dba17b40bd8168608008495432623ffd3c30864e065b017240c4c8da7436a251d919ae066d025a819f00d0206b2024622bf9083a11ca080084954f04236990da8866a0336833ec271c86810359024b8095a057e4246210a047f412550c988fff4312a73f8198c0654436e21b750cd40cd706bf01b080b94892e0ba1064d470781cb023e6147a21601cba0802849644130209c08cc08ce0467811a0094c094e020807660176c85c402dc1de3857f217b4313415213b9e8524029301d650ea89dd74ac121c750dcc0715031b05a88ee8818d83ba08a26485f25298382c15540c6c549a1d3e9db40261012490de48de6437aa1b981b9e0dd7038e837ec0e0c1dbb0ecd01d650bb895634633818d4bcec15212b04075448190291c0eb28636144f04c2024921bc91bcc86f543730373c1bae071d03830768d0a90958203aa2291c0eb28a7639d905dc4ecd01d6514ec0a264288a1348179e8c672b9f054842909d6485dba3ffd0d888d8e49ac819a80cdc0756436401b700daa06264312a761d0c2805e5430e1d83832623ffd0ca8861d02808eaf8274a1488109c13760db86f2e176e8fff4ddd219a81b4c0db60313218950c8a864442f6017e8e7942fd82bf44d7c0bb49bba4e7fa6e980cd41c6131730548432621b70285e85420ca905050ea917e71d6d0b4f45678764838aa1c590dcc0dcf039601ca4217c0c96464ba18d0e81c58582d7412550c98895e02c49d01832621938df84125526ca4daa092a864c47ffa2ed90bb485c605c704e390cd40cef06d3022f93a7e1896179e8c67292d096e066305f5825043ffd0d8886c646c7219a80cda066e036401ac80daa41660c988bb649b605da86d321b5528ac866a033701718171c0d8e276706e60e0b0acf37070400424aa4cc03a2e12cd436e21b791b7e866a03368337c19de066c034313258200212551b4c86d643350337c0cd20d0626630bb7432623ffd0c4c8625461b82fd80ca8857e465b01ac924d22eda0bb8961b296b0cb60b95043527cb1bc1176d0bb7432623ffd0c4c86254a2c830b839e48c3705fb01951319059a2176e864c42f2a6ad90d908cc628810636144d0615061712c6820022edd1b4c86d44335019b40cd206c8034901ac8379a04ea4e3c81795136c0bfb0207215888134597020743ffd2ad6189a1ffe86264aa60b178200212552944155b445fa572c088c49be0dec8def437c21b980dd20dd70394038f81cbc72ea0940865c04b78a9f85dba3df8206a93950bcb05dc429697aa86fb21ba4717414b4bfa418045e7c11d0e57419310ca88619436e219a86cf42e5c25946f8c2c0c40b8bd3440b8583c19350e58073129cb18dc39370ae737350ae702cc0581824aa15210daa947f4337035581b1c1c86153f049542a421aa80d8006c6054fa176512be172a0c9892e40e3f01931391a19520a5a6052092a854843262331c198c0a9f4a40a257c2ecc1005092c86e5037b037dc082a97fc0955064e065b07064c6e422b821546dcc683436990da8866a0336819a40d2406b2381d049542a422edd0c988fff4313218950bdc1b7944eb23318198e069242eca19b40b9486aa2cd30bb747ffa1a401b4c04ea45fb862585dba4b9128908d0645fb9b8982a4219311ffe864e064f870cc0c4c8da646d3a1b510cd40cd70336819a41a0c068e034e035380d7206c8036c81b700cf80d0f034601af00d2406b206bd836dc25c809d64275263d90a92693a0a908bb7432623ffd0c280cb7065b017950d9086c943652365d0cd40cd703368337c1a1c069003540353c0d080cde04eb213a925c81a32153f1be20bb3064c47ffa59c4381886194aa0830dc1b3c98c80ca90cd70d23150d4e0284ea85dba3ffd0bca99250364218990cd46e3a08008bb74267017c02528103a1ffe86c54b370d8e87ffa2ed928ac06c543132335c1b3e18662b80902e471f260310dd20def2ba1049542a4219311ffe8cb6032e018990daa94764337035581b1c186b153f10a61c2d12c4092b12e44a3b034191a0e862643350335c196c06c40361017405d7c17280ca88cc6175f06e60e2b05062cf90afe42bf210a4083c103a2d5a100219ae35fe092a8548432623ffd0ca8938e46630199012be10c10c4b064c47ffa6ee90cd40da60dd8232d831341b70092a864c45db21769374c06544dd513dc89afa21bcdd042edd1ffe8d9e06d3036d828ee189a12de065a0c6e249ac322c19311ffe8cc603308189524f61912080086c449afa19a8dcc41b980de41252302893b90b030866240706c44dc3135f88170b068503014103cac17290cd435fa19de909b26870d9e0c3310b0205d05484523814887a7419a80d2013aa15ce16060cd406692713048109250598160f04014bfa240b90e3a872043730375c0de40dd6224d0bb747ffa17b80c2809d64c6aa19a834841001092a8bb744c3827590d2086924335019b40d8206c63289040045dba1931196c1b5d44c381e2413ac86544c640690820021255092c8bb7432626bec09d486904348a1a491a4c866a066b819b40cdc0669068301a500d4206d0036e034bc1a7e06ad06cf81b180d04065446270313c0c50074e03b481e280f7c07c603e6817780bc01ae34d82210082bca07b5432001f591ffc1b0544ab02e380b9004ad09efa3e5d159c050d048ba17500b6a07ae421401f25166c0636056782b9c0fa487d543e821f451ff60fc647e721ff00fd48ff603f6a1fe40fe08fe643fa21fd91fdc07f807d3a1f510ba410bb205d1b000a91040042a42103935fe1afc207305c80d7aa265830cc150430f42edd17ee04f80d788275935481a42092a85c804af0625430cc2edd0c9885ee0d5b23138189e062803a701da40f1407be03e301f3435c41a010eed0400424aa6acc358804a042e4012b43596061944cb06b4d109e1571448ba51086a741001081c8669466b219a819ae0cff033f19bc86cf2367d0cd40cd7067d835380d0069ba08008d064683a1a110cd40cd70336833fc0cfc0d4f0336055c4081c841c33790bb74975064c833686ca824aa24b812de04b40d5522d9c354498b94d5407a68247259382ed42d9c3544902b0280879e833501b4030f417291afe8cd7311b040042a422edd1b4c8da7436a21b550cd40cd70336819b80cd20cfb068301a380d28069c06a701b200db206dc033e0343c0d180d3f0356835fc1b5e0681034901ac81af60db706c70275909d4904b04c381324337419f00d2c8668c34649a6a43bb269b90a820a060f4d04954250255c4095a66f20800849545dba19310ca893dc42e48171812de04b402ed26935122e841c023921039099a4c4e092a890f0d0aa16c434501a4e449b054bc324a8997028207558d19210010a908bb7432621951264213dc42e4819680b8c0cb602a0829fc141c18880d1c217740be004dd421482becca4c2edd0bca96aa05fd82fe815f664060800849542eca25bc09409571020721070106c12c234301002176e864c46270313c0c50074e03b401da40f1407be03e301f340bbc05e0064f055a4cffc22fd117c88362e6b049545dba19310bb48bb644b7854bc33fc8c4e0627818a00e9c076803b481e280f7c07c603e681778193c156905bd81308c3442edd27b8992544cb817c0099a0755457f01d610ec48a76052b02de809845a420800849545dba193108120e6e03a081d101d2c074d04030101809300937032a254bc0cb005e542f40265c0bdc05f0026682f7c1cec954b473da171814ec04720cde01cd1098408ee052b0672415fc0e8e42df169082ee216c40c6c05144ac081c150e0c8bcf43730373c18fc072c03949513848ba28b847f415210c9886500327019880cc80a8602a1015000bb285da42d886628334619aa4503073c85dba13b4333405e545fd826d832c0667a0800849544630231c122e3a7a092a84a04ca9212b4b3141001092a8bb742ee817c017be04dd4643820380852084f025024098171c04ad048b8b6e820021255176e890f0cbe0179509ba85f005ef81018101c042908130321cca5c2edd0bba0bfb04db065b51ccc0e6e03a083a581cfc8529026117c78493a446009041056092a84ed0cb006549125e0eae4c802171416dc8c874318a13280a021d560800849542d9016d015f6862e020f01039159c88c602320162021e4050d09a10400424aa1039094084cc05c7018c4c80c1281171c2dba31aa954b4543a171831ba61ca258817660800849542a422edd130e135f02f2a17650d9086c943652365d0b90066a066b819b419be0690035201aa00d140684066f013a9153e84a04acf81039109c084f0971040045dba36990da8866a033681b200d2405e544c389d6824aa1521176e8fff430a818991b4c8da7436a21b550cd40cd70336819b80d6806a506b781a481aac058404eb22a7d0be004cd058ba12b829d4321c5b7416702e541259092486f246f321b981b9e06f6037d1283823f04b8820021521176e864c47ffa17950c2804ce02f80133417be0626420721b5509b204290337040981aac0a9f432e014e428ac84700aa6851e05b7415210c988fff435501b50153e8cb70c4d0bb7432621b200db806544aa0a58c50d5485ee033681a484eb42edd213861aa0cd41b7208008bb7432623ffd130e077e03c3027590d2086924335019b40db806d4312d0bb7432623ffd26be104b0c50017950c2a06264b18836991b4e86d443350335c0cda06b4036e035bc0d240584032a22759171e05f00b15064c47ffa1b210d94866a033681aa01b4c06de0aa084f9031343ffd13ac84f24349213b50cda09ee036a06258368988b8483987e87ffa1a441b4e5c8a0800867c069f970082a4213280a6a143208008fff43488369cba3415640aa415d0437b237b91bde86e606e781ba40e50070807039870824aa5cb0c35c19000a3c8649431b0a0f85ff8bcf84b785da82a4261847ffc5ed42b8086040c06056080f28859c30b306900354036781b4c09d6454fa189909e21866092c85484c0a21bc91bcc86e606e781bd81bee0702039601c183046866a067d834180d4206d00c1d040e512ac04aa424085fe80ba417c704bb21ed508b8167c453f07a6824aa12590a908fff44b3024b8095484740c1501ed514fe18254bfa812d40c3c147f0c4b064d4be3a59e50a8c52320a885f1e0a908a7f0a330fff4348034f81b3c0da604eb21899099206194265013c40f5c97b80b3f018d885a41005092c84944493a11d808e80481048310158200a12590e3a8e3e439021b980dd20dd70379037bc1bac04944493a1204120c17d7095508ff045b8976829f02a380a8a07a643daa26b828c41005092c85dc4ae605e9809288927423b011d0082a88ff2f69040148ac849682ee21bc90dea86e606eb81c740e580e57085f0325923f00c7f179f04944493a24182f9a88e6082b0d06486a8d0787ffa26b8182e13aa26a412aa120e064023c70635179f0401424b21204120c04aa4bdf04158483819002cfc0927437921b980e040e0f0507851e837b21be129f886e606eb82b5caac411a411dc050d0f5d16532f3904aa437b237bd0df086e603748375c0e500e3e072f042f8192e86340633179d82ee21bc90dea956343730375c0c680c66038e8573c5e7c3ffd2e3e977a42e405e382d72903946832341d0cd40cd70348036980da25c8a0a908fff4bbe2150414fe07b54bbda186020568da646d3a19a819ae06940697813b42aba167e0f5d16e10282079e824aa15212e72892e0bb405dc11b1e972c066f8355c54fc12550a9085d944b782a7d0d50866a035097408200215210a9216e103cf25d590cd40690035201b1013ac84ea4ba02567c0d448cd70b4203358207410011ffe8669035081b402e8086c543632363919ae066d033701a940d2406d5029d2275909d48625426601879135e103a092a85d9425a814640f6a967e2de709af2ce716b94b96017652e681742109c103a1ffe86c146c3a19a80cdc069006d301b48b9143ffd0d8886c646c7219a80cda066e036801a480daa04ea4312a13e030f415210f2896fd0b5ca15242e1417170503879e87ffa186020568da646d3a19a819ae0d06035a035bc207285840224058c8200217140b9010394b3b834190f5c866a067b834f80a18850d420e047182a42281c0f3c96e142a0814083d341b110cd419a612dc176615cc2bee092a864d425a814640f6a890703200249d0de495194373031980e040e0f0396032bd141e05460a3d054847ffa186020568da646d3a1b510daa866a066b819b40cdc06b406b781a481aac0584054fa14d00a6a07ae4b5ea17102cee0636047701e5113ac84c9027801451162e8e0e455f8375c1c5e16aa0b1884f004eb014143ca415210a08079e4815a36990daa866a0337034181aac103945378a9f843315098b328afe82ba8415820021078268419a80d82174219ae06c20ba104004362236390cd4066e0344819e80970845e44239394824b212510de48de643730373c0dec06fa025522278259423b80c6c155a0a290dcf06f3049482a421a450d248cd7033681a940d54561e135e05010f4d040042752106027441ed511dc06362cf30518428ca136447dc241c0c80562e11dc06360abc0494829b0a9f8acf840e8b0f04aa87ffa1aa51aac8cd703370367c0daa06190c4d095f153f06b10362015f1161e2eda142c14ea109e103a11fc245e12ec8485082b042e082b070649b304928934040083350d0682b1040e8ac0902e824a2249d08ea0906082b066a0dc106042b8106bc0b4506da0c730bb74a528fff89348681824622479148c23fa11ae08d60c6104aa4a6d0caf837b253f10dcc056a070b01c541c6e072829db0548452301001092a854845dba1310098c077e03c30128114fe047c145f0fff4aa0a49cc876410010a9085c8029b023580a1a8d3e4350219a80cda0669035081a202bca04b04447040e832001514090c28fe0e3a94964373019a0a71c2b5820ac52f470b412590dec06fe070781c6009548486051fa16c10aec0aee09c504964553015180a8a14d809550401424b217710c9a95e0439421ca50dcc0dcf037b01c081c1e071d039601cc40e0c04aa485f03338090c0caf451fa147918cc04e004df8283d179e8415429e0269c08f2145209b208fa0a350416081d05c52615047c0a3305dc43252325918cc0634085f252580e5a8bcf46e7815d809c00e47180f070207078283c28ec4dc424b419351cae0e5e295315ca0bb90444117f06e546eb2548d21ce86e606eb8333c0c7807280390148b82ee256c112fc04810ac22249d0c680c66037921bd5292c06e606eb82f3d0e580e572995049642ee2568d0c680c660a7e0525809548bcf4260011d018fc11e2092904964ac22156409805596132c04cc0a750521029a8a9f82ee21b950dd08dd6437301ba41bae0728039701c80217c1582064b2548d192e863c29151519092514730e510bdf142f0558192d053a153f06e906f784aa8ab184230ab74408c2ee419350e3a8e3e437301ba40e50072e085f055bc657c17710de495634373018400c1c50120dca105609b209af150f063d0c9304014a0b8558c893455302c644f8c2a4414b43bb418d811dc156309290c974a2504aa837921bd50dcc0dd703960395c86f41521099453fa271222fa092893660e0d0e160394039780b0490be02d60c968939a1b210cd40d7a2a7905020f450b37168f12701b4f064c46d32369d0cd40cd7036e01b840cba1952146e14a218ac1796092a854843262297814be2a7e0b382dba0800858a441b858c8200212550878087e0b1905dc438e83918179e8576180f04da026c0a87831b064982a4229b850bc29dc0a10289a121c16c210ec273e0b508c974a0107168326a1b950dd086e6037481ca00e5c0caf485f14e1832014d0837921bd50dcc0dd703960395c217c19260a90862e462f22cfc0a6c285e080089d642742109010de103a272e09d649d90133429d44e5c4eb41005092c846604670249874fc14d44f34223c4f3c17710dec8def437c21b980dd20dd70394038f81cbc532e176e85e5430621b210cd41b360b048ba7031a0325d0c94866805ab01738a7243338657c18d05a7431980e50325e18cc325e0c7a32be0e3a94964373019a00e50325a1cbc8dd70df1064d437b21be10dcc0dd70394039782918323e1bfe94880e010482124f096609550b3e0acd0bcf485f14898362052f05db44e70272e4d7e080285dc481402c1d160c8bcf42b482bbc20ac1b9838c42edd0c988fff46cf036980c4885e929470c7e179f0576179f05dc4326a38590e1a86e6037501c740e580e5605e7a32bd217c063c192d06e60e590608030305e5865b06198939a47589c4c10050c9a86e5038c01cb0082a8caf4577012140c7a16c20c9a871d471f21b980dd207280397042f8195e863d192d0c66195f0c97431a0bcf863f0c96837301ba80e580e5621c30b96197d042909d314730de50d7e0362147986d3a1b5519ae066e06bf836380b94176618ee321e211e18661b4c9456433513dc83730e0f847784b28296811d0092884b246f32373c37d41d700ecc4bf20a908fff430e815084fbc125908a0089e07cb03ddc255419311b4c9456433502e3c0db8195225c8176a1ffe861528930a0e142f0da6436aa19a80cdc0d0606c704b905db417209c7422d87a34156425f886484a0186f68304062682a423ffd153c12e44a2086258243051e83350cff88818d06887705da84b704f9820022edd1ffe8da6436a219a80cda0669036401ac8081c85e54219018180ae015fa0c988fff434a01a680db804ec032a2187427d419311ffe8584458701ad10d6c866a0337036981b7c0624430e865482c2219a835a4156464b4373c38cc1b950dd08dd6437301ba41bae0728039701c800bb8864d4873a42f818fc063d064ba2f3d0c6432be0dd4395a0e3a2f3e0dcc1ca21b9e1ca60a040a070f2b0495432622e3c0b904e6e0a908a9702a48a3685db232d832a419b8371417e0332c1001176e8fff4303018200bca86c846cba19a819be0cef066f01179117c882e0218040e86170654829c09e6824b2130009621252092a8bb64256891e824aa19311a0c06dc098304a089df88bf8886892785678b078283051a8200a12591c2c870d437301ba80dca06f6037a0420820ac4e250cd2866c466f219a80cda0cdf06d301b781b2e4b36108c117a08028569041f02c1d0928870d437506f485b384cd4176c85c609c705da82a422edd0c988fff429304c850cd4069003540369813ac84ea4313218950bdc0bf70617813c40bca8a9f43652331c9b742d9c9bf412810ca88686466f8dbf887a8400825024024365420b8207418700c3a05e5430a0654828a8a0e824aa19311a0c06dc099904a082002217c0868103a0e228dcf1c2f1081082b06e60e21108325f90400443382178207412550c9886694336219a80cda06c4034201b78266a0bb642ed24ccc250425f8098012aa198e2a7e0cda06de0ca905c60663065482502235c48f4241815dc16ba1b9e379a08008b67048f2123908da08f7081d06c4433501b2024e64d2e0cda1a0624c4389a0d888d8e4335019b80d9006dc036a92cd84738494825d09278247212d42ed42b3c0b782c1e11dc124a176e8fff4363236390cda066e034901b5499dc2edd1ffe8679467b219b419be0692036b013a913ac86264312a2fdc0bdc179616ce0b8e176d05c605cf8654867b13258200212550d9086ca46cba19a80cda0cdf067781a1019bc08be445fa221c088a49be08008bb7433481b200db812cd436a219b40d2409d6427522658132e040e44db05e58362236390cd4066e036401b700daa1273259b0b67176d05d212ed045902ba8b2682e48654824aa12590a908452022d013f10954854104ab04a0824b225fc098212aa0ad210560ab0325e1ffe86264312a1858185e4bbe0cd406c8036e12cd85dba19311ffe861c030e817950ca886ca433686de85c78bb684f704ed824aa15210978097a09410d06434221a190cd4066d066f836980d940dbf259b049542a42425109ea84ed453f01504141c04a044ab8a1785dba19311ffe86264312a1858185e05e5461b865484b785d0820023ffd256c866a033484ac5081c861604330189913ac86d443368692820022edd253a3ffe0cd4069013ad040045dba19a40d90040e42f2a2198136c0570027521a450d248d27466b819b419be06ad036a0359c205640f20d200da604eb213a10c4c8625443302fdc0c2c47620852409a176e8fff4354235592504866a03370265c0d9006d502f2a1870312c15210a6a04ca09410a9f825904aa835421aa90cd4066d036401a4824e613a224d61b5215ce160a0cd41aa224e6909b0d510b6e176d089708bd04ed09e50bb747ffa303889b4335c6b7c1281114c103a21dc1b2214ee12ca0cda36de15ac10860cda1b1a09d0842413ad0d8e0bb5066a034d04fc8583a1b9870b449750de486e6038e902e8200a125124aa0415423a83d39223090ba205d0dd646eb81c8081741005092a8548432623ffd14bc0a5f0298014c40e800742075b81d740efc0eff03db03db81ef60499024e044d423f48604028281e3913fe120f0916214881ebc902e438ea38f90e4086e603748375c0de4455e080285dc491404878493c23d8244010ef07af24888140c3cfe135c1149145f040142ee21bc91bcc86e606e781b940e3a06ec020aa2f3d21d205f405f381085080286e5224b0422090601164903c15210a440f5e424104380817428181e7e920202ba91fe8334840e847b012081ebc89ae23e30927421721bc90dcc1bb623e4474a09b0423a0c9a90be064ba32590c64063e195f11e9211904004517a1a850d44866a066b81a4019ac44320de486e6037681164120c0aee085d0927437921bd50dcc0dd703960395c870c1001176e84da026c81795081c8d97466f8cde837481cb885f41001080289fb0503014100a0a0558079fa3cbd0f1c9176426c026bc135c0f5e48d80464d138e11b5020aa1058081c86694335033981a5c0da60279240ac225417711bac915406eb81c805e7c100108028bb747ffa182421ba84e502f2a19a80d928d9746970335c19be04f244f3234d819bc0442030c01884081c8f7644fba1058166c0452020aa4144230c10050bb88fff48c1a1058082a86e546eb21b981bae0e16039002f3d20500f7642cb110a820022edd081c8669466f219a819be067103480365c10ec05e544cb89d68200a177122d086f2437a21b980dd406e5038e81c34082a8bcf456b81668583c249d092888f608b084524145e11021ebd0401424b215210a440a4707af23d3d090008e7023a901586f783758223010560c9a86e543742439d0dcc06e9031f01ca00e5c0caf43190c97820022edd1ffe86a14351235190cd40cd7033681a400d920cee069b813e509f4845544230187009d486090bcb0401424b24490140c0505027121bf91bfc86e606e781bc81b9c0dee0493a443c24a4125108ec10560802842c02168249d0de486f4437301ba80e3a070d08170166858341259124e849442400239825541bc8493c13a109e490b20d230415447301204255413a921e613a2176e8fff430c040ad21288da644cb909c83350da6848382dd8493c10010a90897b054fa1aa10d54866a0336819a40d2404ea4218810d82074106020743ffd0c3010b320570907124f066a0d890cd71a6d0d564313219b836ac113421703cbe0dca86e8437301ba40e50072e085f0c96838ea4224493c42f864bc2edd0d3406c802f2a2fbc0bf213ea0d9086c943350335c0d8806c202e805da8219021b82074151425542edd1ffe86a84354a19a819ae06c80673834bc0bca844a030b04f4836aa2a7d0cdc355a0c9a866806678caf82552404871f442c436143ffd0884044e0855908082840a27884884f4866b8d2f866b86c983748e3e820aa2f3d1bac8dd70e410f7646d3a186019ae0d2f09e906e60e3b0bb747ffa42390c380bfb0312a15f10da8866d0d6505e5433506c88334a19a8338c13c913cc86180895041a08950fff44f3218991a5e8cd71b4f05ec0c8b10881fff05fe179f0906124f0494438ea1b98379418700c4a84fa46d3219a834d41b9837b4249d11fe12aa0a908fff4226811381e5e8f7644ff102b82ee21844183c2f3e08008bb7457f215f920ce0bf6020722b1c2f2c1521176e85e542fd01911190c85250c630bb747ffa19a519bc866a066f81ac41b4c0d9702bf218950c4c8bf602f685e5882b862586d3062585dba2bf90afc8ac605fb05e582f405e586ef21b98372c2edd1ffe8605060785e5824aa193116fe05c00bb30927424a2120408e812aa0a908bb742f2a2fdc09d284ea452384d08813215f90b642b3a092a864c432903298250412551f1e07b9094105dc42fa04d486efa1ba438641771183e060d179f0fff42cb0186031342cd80ad02c1e1ffe8b2e060b8afb8308018385e7c113808ea049442ee21bc91bcc86e606e781c740dd80bcf42b68421820aa12a90dd086e91bdf0400424aa1e381e3e0f260207212810cd8866d0d090495479781e7025041001092a86690683010390f841282

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19195 23290 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19195 23290 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scIncC 3 2 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 5 2 (by decide))⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 1 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩, ⟨(sz.scIncC 9 3 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 10 4 (by decide))⟩, ⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 4 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 12 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 2 (by decide)), (sz.scIncC 13 4 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 2 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scPropC 16 2 (by decide)), ⟨(sz.scIncC 16 3 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 17 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scIncC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 20 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b88 : f 88 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 128, 136, 145, 177, 193, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 88 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 177/2=88 by decide, show 177%2=1 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (23, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 23 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b64 b68 b72 b88 b96 b103 b106 b107 b117 b121 b124
