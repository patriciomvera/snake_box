import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (leaf 2348851203))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 13087334531) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 1105927)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 110510650499207)))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 118480929112868742923075716)) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806))) (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 97316511015053) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980840616371454885892) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (leaf 2080612379))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 10671595675) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 1368103)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573461) (leaf 134702591025301)) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 65425170161687)) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 127008023044231)))))) (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 59929625501773))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 130305886871749) (.fork (leaf 121509793849485) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 61029271330887) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 122609439662223) (leaf 139639123456720932223631502))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 114912858284177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135158293) (leaf 51133264076869))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65426915254343) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 135804116164759) (leaf 122609976533143)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 123709622509769) (leaf 123709622493385))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1826911)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025212121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345474265) (leaf 145080544100153216969933008))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 64328745918563) (leaf 59930162520133))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 147498100659037338362216616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))) (.fork (.fork (leaf 70926084202577) (leaf 70926084186193)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 122)) (.fork (leaf 250) (leaf 8523849851))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 17114816731) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (leaf 140204578889919))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4243717) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4292909))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945)))))) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 4211027)) (.fork (leaf 4325715) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4424081) (leaf 4456849)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (leaf 4473237))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4424093))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4407719) (leaf 4407723))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4555183)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4489679) (leaf 4538831)) (.fork (leaf 4407763) (leaf 4473299))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4424169) (leaf 4473321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (leaf 4424181))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 1794059) (leaf 15033171979))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543928876)) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11543085091) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 1794083)) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 14698250284) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12080078900) (leaf 12080144436))) (.fork (.fork (leaf 136351522422836) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (leaf 1925179))) (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1925187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 136353133035596)) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff27da212cc0ea80eff03d101ead0f5b3d7209128fff27d5a11a809220751077f01e490f2b3d720912866147ff93dd9146e051d03ad03adc1e1e07c807cf81f410fa407d303ea81f589f2407cc4278905500a304e9b03b9a2cdc0b8cf56a0ae204f107d7a1a240c3c051927c381dcd09640b8e02e5becda7bba35f90d8086c15890a1a340d20069102e181a300d5c0d371f8122cb8166c44e10f9d04f243514f7443a9c750a7b823af89b36861e0ed94f6a43a801e2c0f2c079923a60f3787ff93d7c9ecccf5c0ff10fff27ae03fbc0fbc04f1278fa18783fd418801f7e0ff79eb704f19eb304f1228bcf1fa7a821d880f2007a903ee01fcc0fea4f1f461f4e3fa7a5a10340f580f5e17f74f1f82f4219859e6e85f40322819181d9e0f2f03ff21a240a3227f1032f2375d1bbc868d034981a300d4606a28eb54f33420501d9098f53c7e0bd0cf2c42f901e509e5a4ec30ff9462c0ff94f24420613c7d0a302112436d21a341a7d245a9e4291b853f84df2a78fb3c243f353af89d7e4f18423501d401dfe4f091e6f4f1343bf01eb48c5c4ec30f654f0f43b281e549e121ff61ffe4f0803b181e481ffe07fa428ccec0a77f21d880f2007f625af2170c9bae857107f721a2674d412259db8846b0236012401e1c078a03cc01018091c076d479b21a248c584791676f93b780a344916469f21a810d1a0690069701b681bbe0dce277022cd8892a3c7a920b244e0b86f192165c05a19b294ec925af21225086c086e03b4103091d3c8b2e059b02cdc0ec08ebf4230a1a650d1a0ddf104e914643b5c170c9d84c0c2474f22cdc0ed686899c8d4ead42b8cdf18344ce7382304ebd83aa4d9ba75621a2414ee209d46efa1a340d580f372759a1eca053c3ffc0ff4ad9003b583cd896bc85cb9bd14ea9423501e4274cd3a910ea00eff028c139cc79bc19899d428cdf9d330fff274ca1ea40fe4ce9a42b88171a2e9d39187f7414609d244e8e43bf01eb48c5c4e469cf7040803b2939ed8c59391a1ffe4e8742e1937b59ce8ce7342e5879287ff93a011e1c079243ca81e609b223cda9ce60f36273da12cc0ea737ce1ffe07fa43b581f980f644b5e42e1cdeda3c883ffc8a9c854c03c581f280fb807de47df81f8c9c8e84600259139550ae205a013f709fa90b340fb6672c916cd8328844b272c2cec040cacdaa676084b2676007ba50963a1783eca168c171c4e48572eacec00df087ba509601be455fc1006134dca25934dcd78a1cc077587ff814689c7c876203d481fc90fe64d900fd105e86717217cc0ec80bd602f70187840bcbf870372a37390d1a0690034601a80171cb6960bd08fff270aa12d0096a04b603d181e940f568f5f07a7218789c340ede459f02e385b1a8b3603d42172e2794118009642d6802d182e3a10d43ffc9c2407638e93061e22a723ad80ebc0768075fb0309165c4e0642e582cd888f41d821d3c84b205c7137f9151e05cb26c733762512d37d15cbab3b0037c23ab90df204f403a4040180b9723520b97363a0f4d2a7e0b972d629514cdd76062a2cde6dd41dac6d584a9f079b83fba6f243ffc0fd287e803c74dcc87ff936bc66b2455966ef315387ff5375d0ae2454e03ec12cc909641df62aeeb9769b960fd603e681fa01e9e0ebf26e6213c81ddc84b226dcbecda6dccb58a3161174c9b7a40c8076f83a788194077826dc8fb3509e24acf028c0e21a2be413c8166e40c21ec640eb82e1936d50f98c62c1f5f04f126d581e340fd40ebf26c7cb2da318914600a303cde9449462c26d221d909b4a8460059bbd2d9cbf077a8244b174c9b3c4b2d443712a6874f4122508d6046c8c4d043503a883adc0ecc076902789363c3b643cd90a344b882230076d82e5cb5e8344cb54833123ffc9af08644066f01da00ed4079803cd03d7c0fac07e307fb01fe59af684f2259e03ff90a3324ea0ef885a3025940b98244a19851ffe4b8926ada28dc0a3a075a075b81e181e1e07a203e401f410fa407d5231f81f3909e246b2425901dcd1f5e8518059b01a240c3c21a85fc7c12b82f4219851ffe4d4b42fa017d40cd00ecf03b483cbc0f320fae03fc213c4927284b296ed05e847ff934e10be405f303b201d980f28079603ea03fbd8c7e0fde427881ff10d124142425912cf83bd43ffc99dc8d0e0344814e414ec0a77029e0827542e80ddf4378a1a340d2006ac03588347c1b6e4d21475b01d700f104cb80fa305e866783342c1e6e4d1a425a012d4266534440fcc2112268a01db01e6d2cee086a40c2631fcc79825901f980ed8076b079b12ada55c41ec89a02846a03a801e2c4224211803c1b2a8009e81dba0fcc076c231f933e0970eccfa03b5cb3c8244a1242648c13d499ea0f3696b10489421b021bc0ec0a19d0eab0fff03b1cce2a63b013c499ca843503a881d501d7c051823a4876c87ff9323c99c0079203d5cbf4a66da11a81dfe078b23a50f37a31f932e0997a4cd3420681df87e3c47f90f6505e8665f215340a9c0a9e054f81e240808080f02f602f7c1f6cccc31f9692e1d166cbea60fcca7f0028c8fc3086952e1e8d512d460a9405400259012c4996b2e1e1e1c07a303e54b5e82f42c519207c86f907072383d0e1486f803818393c0e660736039f037b81bde0df6039c81c600e944c9a425a012d40f6487a8430f02cd8171cb5820bd0cc9243c48203c17be07e653f80bdea1b4d2d451e3c8b3695270fff0204810280ea00eb603b1b18fc0ec0cc82425912e1d0a300b3697034c7c43b5a187881848b361f864b87a63c903090c3c1dae0ec08b361f96cb878244a3ffc13bc054802a4829fc0a8605462613a1024081404350437021bc0ea00eb603b1b317d0ed6861e206122cd888861d824358cb87426a013d01d5c876b428c8187898aa44940ec1057e03148be9076be86f9072781ccc0e6c073e1d4f330dc179c8739439d237b81bde0e8e03a701d040e9845b103312fc600b4a0b8e25d412e650ce0868d0338a619833121774171c39241c92a19c10e72873a4338837b81bde261943a081d300d1a45b19733048a47ff9305508d40495077f81e2c0f268f37428c81878886a84f4027a81e0d0f02cb52224a0f1f82f423ffc971e4bf6425a012d80ea807a303d5a1ec90a32061e20712b64189ac06ac4356a1ab90f50868d068f01a40166c06b206e711cf00c86879c4627813cc50f21e761ffe4bf303ef4b6282002122997c28439043b03af888360761631883a7d09e804f50757a1d590c52076c428c8187a5a6c17a196bc854d02a702a78153e07ca02020203c0bd80bdf25ea114f07db415f8926e212c65c3a13d40f6c862917d20ed7d4fe007e6437c814601c9e0733039b01cf8753c866143312e4907e30392542d281ce50e748b8e06f7037bc0e9c074103a6116c49732868d06ef92ea00ce0867113b7a19ad0ca62087429007c38245217a50cc4866c02ee845a40bf8860602af015e50b628b5e42b58a2450944824a0cc486e506eb831fd0cc08cbf462f8192c0cac276f452f0fff0205810300ea20f0e23540792859f4b70a549ca94876f01dd41d3c076d077b81dea5af4122596f0846b0236012401e5e04060247124483b6d2dd51d9e4b501def048965af210d810dc219c1d3d0fff07f781fe00ec6079203d581f400fbc0b3f03bca13c81ffe463102ce87ee87ff814608ac286890ff54b5865ac83fb90a3247491fdd06891fdd4b5365aaa1a243ec51d283ec414662a752cf25a8c18a65a6c14625a7c1182546d2ced9671153a0cc2b9d21ea30826c6e8e8c7f435621ab50c68068d068f019ad0db406b202924593859b1288908241a26567c3ff81f9c07fd963d061e08dc23ff81f9c07fd02e5cb1e87ff03f380ffa07ed42e5cb1383f6b2c8d413a86f14348036dc417245d303bea2cddec4d2c800efa8c3e72c70b3708dc40eba58b212c80efa84f2258b81fb5166f16ba0ae32a368e168571027892b3c960e85a3028c12c34961104865cba86f8437c81d20200d2896185f2c1a0a312bde0ae24af6459712bec611c27ce656d215245b4eafa4037cc6d7a57bb2b695cba85495f494a7f0efb4af42512077d82d192b690a9204f4027a81f050f70a112430e01b691b6e868d0348035380d620d7e036101b2c0dca06f3035281bc473ee308e03f8a18a654bd2b515cba86f8437c81d20200ca122204286f9037c0393c0e7d1bb61a1c0539053b029dc413aa17406efa1bc50d1a069003560347c1b6e07fd07ff03f38956c4ab8425908448954848d45455bf5983beabfbdf8142cb80c7c4ab1425912a883bed2ab40efa8b37254687eda55212a9973ee07ed42cd01fc5742f2a8e8e343a500fdb04f4108c07c1908908460951903a69536051803d9a1a262a7418783d9c2cdc8286c15681850641648221490cb643c7a512412258c62846b023601018091d244a0a312a228c624518926d0fff22d607e982f42198594fe8bd7033202cf80ffca7f10344c7e4a31892891165c4a4c42a081514151e054902a5040193bda4a26074721d210e92874a46f701be40df40df6037f01c080e160715039a01d000e860733038a01c2894bcc142206c87f182003289c0b4a07f1637aa1f11156e05d305afabf7d7c180500020e811e00a04065402690113a22ac10010bd2ca2602da1289c0fe2c6f543e2303fd0df206f8071f0393c0e660736039f127fc0b4a0ab702e98bf0916beafdf423801400083a0501032a010550bf884280214818440a220f8f447f9155424241a263a4c13e250dcc5194244866c602323d60dca86e8434681a4c0d1806a3034e2dafa4e82138494228b362318a1ff10c3c108e08cb842296d7d27186038209d250522cb861d48b3e82a74a0708dc0fe71d67c15c493a8c9d5079b81ecc1f9c05cb24fec53c837c0393e40351034080085e943312bf20611e86f9038181c181c9e0733039b01ce00e7c074502e982adc5f848aef24f107e7d0b4a041d23148bf7d5fba860687a70bb6206c02f3960f6073964eda37b83a141001176c47a7020aa1070083b21320c3d271e0fe2861e228c11211875526b8938c301c104e927208e22857102e5c9af830f453e82e5c51682f4219850c42062203f002f580bdc0fde43fe21a248c58061e063fa1fa97f0e06e546e72168488f4868d03480170c0d18e6c693588b3618524630a4d303f780fe2c8f5430f0fb3a49ec16848a4207c143fe03cdc0f660fce180e114f1413a440d1e860bf20611e86f903818393c0e660736039f01d14900c494324b00c1ec64e8b04c039ca1ce91bdc0def038983a380e18072c03a60bf090ba60ab70577925ed0a840543912d05e943313168c6738067064b58bf7d929611741fc6816950a7a84d202fe22ed80a5846c2080085e94331218180cf005fc42c5a18e0083846291e881f9f82f4a15040a8a0549080321a2c1d1c8e8f46f7037bc0e16072b038c0bf094f88040062d18bf090ba61b9c646ac5758330a19890a4405200335a1ee10cf838a60ce10d7e436021a340d20068c036d288887ef01fc5926c061e873307fe53f8c141859b2eb48244a17a10a720a76031f0827542e80ddf437821bc50d1a0d1e034801a541a7c06ac06978347c1b6e099e44cfb245875f00484420c81039084604c60230a2fb9126e04bd828104894235811b02424460424241460433604844232234f90d40868d0348034b80db40ddf06e7084488c56fc26091285e84330a14f514be05301f92a124d0cd685fe022081740202084a05f9405858244b18c04336046542322c0d46082209d2470a84490db48db7434681a400d2a0d3e035290431206e09375fa50489585d8fe787e0486ac4356a35790d1a0d1e034881a580d43169e083b18a60912866163aab1d509152851d03ad01e180f4407c803e481f480faa0faf631601f318eb00773427907f780a32061e10d4235f91afe86c04360af5180d1a0d1e034801a440d1806aa036d01aa40d5c0d3721fb904c8202687ce459b2d9ba40281f980f64076b079b03f380ff807fe0278922740efac7588e170460244b01fb5166e46271ec50be19e30d21e90a720a76053b8827542e80ddf4378a1bc90d1a0690034981ab01a3e0db7035312209165c05a116d787f1980e084480f88bf67508c0f438133cc81f0f830400640ea2cb876bea7ce57698c1ec50ec3274437c8a0ec60980739439d21cf10dfa0706038d038f81c9e0733039b01ce00a300dee06f7837d80e260742074701c300e9807232403120c40f82a1292424a2ed80ad247a70218a10740838083e02bc217a53738c3b38739040042f4a19890b4a2fc259972bf7d15de0470020e818180908841542fe223d811fe084f0214842480c220f8f4338214450ca627be080085e942da016945f8485d319972bf7d15de413d020e8181809a4041542fe2213c0852063809d90f8f4260c5d0828c118c0433607f142d08bf2078c286f9181a8c04408ca8e4f043b8c9d10e748def0396120187f3c459f0321a18900ba6bc3a185ebf0a0d1247f6420681df80f4a07ac07af118b01e9cc758076f213c80a32061e05c745fc82f4219858fc285f4033403b3c1e5e07e405eb819908c580fd763ac03bdd09e40519059f09fc481ac8b36229087f082f431f110be4076403ca01f8017ac05ee231601fa98eb0077a427902cf80a32061e102f2fe1c0dca86e844cf2267d0d1a0693034601a7087ee3ce1459b0fdea3c591c188f22479423c911ead0fb28fb6430e91ebc09e247b103baa14640b9045b359d80112c710a1eea08c00b378ebb0b2e02d101dd509e51d768c580fcf48dc0146a3d3504cc200413c48f32846002d101630742e479d07bbafe7a2c643ffc0b38ba171cea8f7787772be11628e86fd45973c348205118b075fc46e23c7c10308c581e368e1487d942cd017216c2415c409e2040042f4b1dd90a98055002a881d780f14477d63188a30c87f4f1861f6e85a122792f185185e06f907278578a3ac11db91d3cc76f459702cd88a421d820c3d030a8ed8840c8285476323b3a14648284a7f0873107750777a16844fdf12568ec205198eb70b3623ae8f65d81a69a620bd085ec5fe107758eb30b8e5a9f27ef8ab905a3172ea55dde30d1d2109660753077f01e900f4c07ae03d801ecd0d1204f1028c8187a2a751cc9081a077e03d101e940f580f5e03d9318b00d120f4e57f7473b82203d8ea39b03b7909e4051a05c742ee82d189e114d5244d67e374703238311c608e4087c807df01f880eea87e643eca1a240c3a04f102e4116c98b66859a1cb38fb6a38db18b01d7e0eee48dc462d9cb2877d859701669fcfc118009e4470f03f301dac1e6c0faf03f6a2cde08b41a248e12462c075f846e07f38fb360fc428b222d907d982a601f698c583f3a0ae246b6237401f980ed60f3607e701ff00ffc0faf03e0a277c8de08460231f21460165c27ce459b453083bea168c8a40fcce080085e9461789ac57e4e15ea09128689028d11b7108140436043701d780ec80ecf234391b6074f51b448daa414243baa168dd284393c0e7cea7a080085e942a80154634d4118009e446c842a601e280f9207e003f211a62079c17a18d72414242a681538153c0a9f03c483ef80fc404040407817b017be27f0869507c803e901f56358c13848d58875a03e4105087d7c14688242bc8c534c2463c6bf412258d4e840c02481050879b410010bd2c69642a6015400aa2075e03f001f9081e68fce434491a600eeca8c3410704f2059b40fc82f431a450be4076420a107fc8244b18e08cfe840a021b021b80ed6c687074f2168dd08413c88d048b2e059b114f03b05030908c6c1554d3105e8632a119ac8ce0854d02a702a78153e04040407817b017be07755cb4813c57c0505087f20877d42bf0168df99c2cb878c2b9fd037c8393c0e7c46630278c6629d080775a32da15f87e668689028d10485185eea7a7e54c53c0344814681dde861e05c739ca827911929165c0b36229e01fc51f6c051903448187a2b3417a18c7c854d054f02a7c0808080f02f602f7c5d7ec2a902bf453ca318118ed0b4314f20fe2851a030f314782f4217d01d9e07fe4344814684fe30486166c45586069a112a31607b29fce3a8d82b8c624869f2b0e221c41229094211ea09e50356090aa0f58b9305e847ff81a240c3a45fb425a012d4096c075403bf03bfc0f4407a303d481ead0f5807ad07af03d7c8c1a84b2076f22cde2e9414680b9004f122fe211806c2845d156c3a40191d1c8dee06ff0b635165c059a03d42b1520b5d110876f417a10cc2c5e94322819180cd00669076783cbc17ae0bde0332033388bd60ef76062397e827902cde2e7d17850ec845e442301030dcbf41de909e40b378b73051a02e4117508bb084f2059b9051450ce257d8235076d074f01dcc09e315b208c1048208c0e4b60b90b57a842c1e720a6717160b90065d46eba1bb50d1a069081b504894235811b078ca1db60914a266193a21ce50e788dee06fb01c8c0a968a4e05278eab19cf417a10be405f303f5218740b90f4b6842c1eda0b90b9ae0bd28c7603028c5e8259104583bec3ffc8b280779459b814622cad0431091609372086bdab820021229117e08be8afd06e54373237390d1a0d1e034801aa80db406a903572da682e33d1f823040a78330a14f50a60066b4314031fd427441b20cc2b14e1ea30190d0c84902f031911605206206761fc39bec8330a19ad7a129eee082ac55709350fff22b801fa58aee40a70ef30b3708cec10082f4b04200bf885600302858b8259115a58ad843991ddd456a1fd0415e82e2c25183f6a1df5166f03fa0ae2455f22b0b14f08a9c1fc61ffe454f0ff5455a6090a12c88ab0454e0efb0fff22a707fa859b3d9782ec023bd3dec34f90d42868d034881a300db4c6f20c3d150e171c39711db38d99c0cc08cbf56d2a32bc0cb206ac4346a54685c70ed9c6760090f447f352285c70e5c53ec514e08a4207e603b5c537a29087b28245214608a60849903ec21a240c3d12fe8a3e452258a321be40df00e4f039981cd80e7c2fb046179148c1fdcbee60d13145a8a4086898a330fee61fb0d0e02a5114641fdc308e4617c121830f451682ccbdc1830f07fd82452198989e485cc02e6817380ec4079003c881ea40f540f9f03ee01f740fe607f5227da1ce50e748e76627c837b81bde06f9039e81cb01c9efbae0bc8854a0bc7073946f701bd85cba04f1028c90e643bc417a189c2854c02fb01e2c0f4c07c803e503ef80fc444e6621b44e4a26b212c809e20775428cc398a25fa12cc0efc0eff03d101e8c0f4a07ac07af11314883e2fc81847ac2390df20e4f039981cd80bd285d3055b8c4a989008579484c218185fbe85be0b4b4436076f213c80a34440d05c744428244a1985895a8a37028e014740eb40786078781e900f924420621b01dcd09e4051a029ea2e39890c10010bd2c49542a8015440f1807cb0208810500bf00bf6224e903cd7546854a1040b14682e9912610a9404b2222bb146863b0c23d80d5031e0a32448e476781e640f600fae221d4420a23d23ad81e1c07d402789120c0ee8bf9d05c70f3798a3c2e39e6f41180171c058c887705e9463b0871815ec85fc52fe8c3f8278810010bd28c762223a25bc09740753077f01e000f5c04100209817e417ee0ab72230911990a944464628d0c761847a1be41c9e0e7f7f4d445f42594141a22c215000a880a8e02a4077b4171cfada611e86f9037e843197eeb113909bc862d05270195408f46e720cc48c7608bb018b93738867a0282047aa2209110d08d40796887b440d6157430e85fb443f43cb443aa21d211a8886a84b266773667737b0ab72206c434869f30394350412c98a450e6c3b7410016124b15217e401be40e060706072781ccc0e6c073e03a28bf0987d61f9f45db10e8508500415420e43b3a0a0a1528628c86f9037c30a882e982adc0b12872b439621cb51bdc0def037c81cc80e7a0e4e039b0bee457b415280962103e58a3238390e1486f906f7037d80df00703072781ccc0e6c073e039c81d280800c3630cc506f90727839fde8ccc5485f90308f437c81c0c0e0c0e4f039981cd80e7c074521dea1001091485e9433121074082a856b02140213c156e05d317e130f400b4a2fdf4303017f10c2043d242ef012690942047817eea19e032ac426060f6165a091485e9433122ed83f84c0d80d53a478460f6392403028162d0b2c84a10341011e986908670429f390f820027e7d176c056921d0a10a0082a883e020e015e10bd286625369a174c7d2c1b9c5c9202df8179eafdd430301ce50cf005fc46f7019c10c20434248fb05e94fcfabf093738856903031aa783a803bfc171d09420bd08fff02a6015340a9c0a9e054f81d741d7c078903c581e980f9407dc03ef23efc0fc604040407817b017be434c42a5015000a9004b1081f238391c1e87084385237b81bde06f906fb01c080e4c0734039c81c600df00733039f01d28869c8571134d810010cc4c358459702cd81f6c8ab702e98bee90bc68bb602ee87e7d359e8670420e8194c23d42e386760224203dd2267909824105434681aa84346263e0fb285c884a5434a13f7425282b882e3a19ec12290bca873946f7038381c3ef2920cc48534053701a0c825a7f0a85fa854902a309a6c86228b2e059b0166476be8fb6437c81ccc0e6c33b003dd213cc0f6cc31c46eba1bb51bbcc296434681a400d2606a303710377c1b9c06a2214e089e114bc670e197e8660432b0192c85800ab702e98601d0f86847004bb9dfa97c02bfc00b42c45e84cc05e86128212d0096a080e19d808eb109e62d8d56c821e710b320d5e5139a1a440d4283fe0800848a61772237811be0750077f81e2c7bbeb66721288f0e0165c078e59970f1f82f430a410a98054d054f02a7c0bec075d03d301010101e05ec05ef909490ae242a710d181f154d36239a59d801ee90a6642d3525da1938852c1982852c0cbf4330219580c96064e03e1b0af1200c8e8e43a4237b80df20734039990b0044842327543f899e859b10acc1f6c85a55fbf42a90dd5af18573fa0b36037c83ed91c7c0e4f79090400459702cd87e00a46607db26e71176c1fc2423cb8cf85970168575fd0a610cb00a5e065fa375d1bbc99c3434681a4c0d4606a20244a6505121e849c2b0b33b00e2f2375d0ddc868d034881aa81abcce8e8512428c4204906d475fd09411e9c8b375b1b05e842b88172c84cc3ecd425a0914984960541080321e711d1c8e8f43a5237b81bde0df6038581c400e14048a56c6ab641166c0d5e43d421a4447589dfa4350811c0121ebd11047b0c36c24d412250812043604370101476ce33b00487a11850d328d36434681a400d5406ae037682679197e850a032c898f945927ea859bbd1a9db38d99c121e88fe1df9840e82f423ffc096604b4025a81d480efc07a503d481ead0f5a080e07a7308710a34245242a2840191d1c874a46f7037d80e16070a0244a12295b1aad90459b016640d5c8d5e59d8077e90f5086900348889cd08e00d36035081298121e849a44a702eb872c811861dbc85a3028d09149200caafe82d705e84330a3ffc0ae241a943319079d096604b4025a812d812dc07a503d481ead0f5a41ea076f307a5165c059a03d42404d0d588d5e434681a4450f206ee03cea11740a342452522a89038197e8a8f1c5c2cda90f4086560225011207226ce52166e051911212d9082f423ffc8376854c02a6815380eba078903d301f700fbc8fbf20eca2cde064c10010eeac0c94597016681f6c851a20ca215d1676006c8503281ee90d223a17437701504151e100659b5232fd0e90844a0224019580cb006f903e2a1be0722610561ffe41b603b181e488356fe868360c0c25b4422cb8166e39151d3d41ae20b3415e8244a2cdc82d106aa166e411f821705e84330b06410a9a054e03c482f7c833c8b3720cea18a0b25505660ad414685cd6859a02cc015d13f6433b003632bef063fcdf6c6da63f0c1abb226082f42198582fe066b46efa1a340d5806e520c3212d0809d060982cc8b3720ae8643a0b022cdc4ecb05920c50052402f4305a9096804b603bf017c0452c89b642cc01ac50d64868d068f01b881bbe06e6113c213840a348eb20912c1654235811b1e324e5f83b6d0581166e40c218358f2e8321ce5f81d3c051a68610661431409d94335c9ae82f4419850d8ca07e1b1f20b948c78699861f07cc861f01f640fd40eee508921b691b6e86dd434681a400d260699035281a4a0a25039875fcb6bde59413c88c141878171cfb36081c84460211846182452198909e63f9a02a5a14a80a520670424d222fd9ce4213e060417a12026899e425e812f13fa41001085012060bd08699035601b9408c8846544cf21909617e860c62673f7f7d9b061d817506da436ea1a340d2606927afd0689030e8f2e4650cf8a20a300c3e02e30f1c8756e85764346862dc0d18f4d608441212820e12267556307e5839c0fa9c9f05e98249abff822341a640dca046443212227d8564171a07b4c519847c30f80b8d03ae81a62698796306f1437921a400d26c0b250ce3cb91e5ebc588200217a50aa0055103ee81f841f6ebdc20fb53d1f5e5cbd8d868781a2014eef57e187d030a0d1a069006e73c9d82f4212d0096a04b603d101ec91dbc85196c29068c79f105d305db0167884c4f41d3dbcf65d417286da46dba1b750d1a0690034981a640d4a06925b5f392d1ded05194fd5392d0ee905a1105385789c96877c93f607fe93f587fc83b203b3d636410010bd28662463b010a00854c9c20b90e58e0bd2866243220323c0c900649032501da00f300f5f03eb01f8c1fec0bef02fd102980fd88c3e02e3397e82452ffe511ec3fa72045a1c991c9e8dee037c81c101c1c0e6e0380039d881283fd5424d215250e3c1001091484942017a10ac721288ce42a48128c5e7c122980984071424a101dc80f68a7f02a3013d080fe8dee039ca6d0838201c480e3a33930903101f437c81c180e7100be0800842e02bd231d8187ebfef1cff048a463b1003d80d084ac05e7239d90df20e7f187f04004245212691c1c8e0f4384237b81bde06f9037f037f80e720705037c02f39179ec050440f010b80856390942bca233909eaffd208008482420aa2dfcfe2412291a1c05410547815241ffc851a201aa37b81bfc07340234211a5721204ab201b812691c1e8def0382839be017c12290942fea20dec0704038e839b88054402e186f04828200210b40a2030de0907048942452129809560468438021be41cfe40144210812001f1c8b8e10ea2f3081bae868d034601a8c081c8493423884868200231d8082a8c3f055f0af682002122915ec857a4217100051bdc073905e7212b016fe049a42412602c707c1001091486f60707010550934bfad0210116c9ff6a277809e807c0428c3ff38587889e9fd383ff90d120b8e676106f9073b26d082452ff8d0dec8dee06ff01cd008d2a0644251812842d8410017f6a85411fe38ff70082aa6d140e326d10200211a50840083f02d8a919039a410010e4c8e4e4727a37b81bde06f9039a81c0008d084695a4821080107e16c67f888e4f437cb91882002fef0082aa1ff438021be41cfe0c7666b7088e0234a37fd1bde0735055f017545af4407d0df20e4f039b039fc7f520c761fd629b38245411a108d28c3f7f4b26c602eaa6e2830f0ffe861f8af6820022bd90af4842061c1397e0ef305c80efb36960fe33f8c0bd105997b8105c605c707ed8331214f80a6c22b453cf219c1089a11744316816b97eccfca83e0c1b017e101b060c569dbe0d18a75550b0a1a340c18423e0bd086ac435721a340d2006da06e7081785f742e380ffc07fc07d78fd9508c004f21fba03cd87ece85a161fb1006474721d211e6c0dee037c81c980e6806f8039981cf87ece85a15f7507f153e73d979fb0a15240efa85a363a304f1059f0fd700efab3260fe3057e1fac21519f9749f0d4a24fccd08008661433123cd80efa84f4027a8be905b4e87c143dc21be473a40629072781cf818fe8c5f031a0826c0cd686711c92019c1724a85dd039ca37b80e500e5e1505a15f4116c3f16420aa1059b434f1850df206f807278fc283bec1df54f0886f9037c3f0b83beae5a43f8c1065021c1578157cbeaa0912866145378297c0a6004935723866b944389e11200c06f917d20393dd25410017dac17a6080085e9462f841b10bfa05fc50e3215a8157c18040b29054958730e4f1354ba4a88410458834681a400d22068c0357034dc133cbce1133f24661f6f240191d1c8e8f43a421d250e948dee06f781be40df40df6039301cd01cbe0733039f01ca80e143eea62710ab762690400424522ed80ad22fb9084c27f100afa05d5020aa164d08bc126a080085e9542421be41c9e073e189c2c4a8176c056914372b7953f880611020aa10acfe1416658a3cf70d1a1c0541054781524200c8e8e4747a1d211bdc0def037c81c981cfc071e037c01cf87c948b2e1f4a213c80b320b367d693a9218bb0f3f8244afab108d6046c024881e501e5e3c641e6d3ea603ff01ff01f5e05181cad3b5b9f51014647d38b9714f6f205e4372a37390d1a0690028cb11d8244a19850a323cde428e01475e3b4174c65907e7e7d2287765cbf3d199f46a3bf80edabe2b510f04f11f41a1e900f600edf43d9ae5f81e9eb3361efa879e9f342f9e07cf63e7e1f35077d9cbf0b9747cea1fb61deeb97e172e8fd783bd2e5f85cba1faa7cd4b97e172e81f300a32333d5b338ed9c74363a311f2c87c683b981469f304f92c7cc8a88703bd3e6398e8877d828d0a21c0ee636671db38cec0743607715d1881dc90bd2b9710487ab695197e8660447b01ab10cac068d02892377c099227d1727728871def05e84330af8c50c8a06460334019a41e5e07b003f202f5c0cc807fe432eaf8c81deeb97e1cbb03f5d5cba05a3134a83dfd13bee5c609e4f41e0912be1e4235811b00922079450d7076d5cbf0b9743c6c14685daabe101ebf261dc0c84864343468b30c0db49c6e0bd086615f06a18840c4407fc463f21b951b9c868d034801a300d4006ae7c1f051a7947051a0278ada58278be0682452174c213085de024d211e13cf4f78c7bd03e0043bb2e5f85186f4667be88edf43d9ae5f81e9e85a3199b01e79211c051916ac3cd2828cb3b09ef5af7c15cba3de90efb3dec5cb181df50a32b27e7bd21fb67bd228870efb051a79a907a403e481dcd72fc333c0f993de047d7a1469e6acf65dee441468676036671db38f270756e890f58bb0f28c79a2048843468eeb5793a06424321a1b680dc40ddf12e5ac1f4588ca3245acd051818a38c3a872b43c8f76b93a8d791305a1610b3da81ec1817a1754c0464422901150600e3dab434681b940c84a6d9431881bc10de48bee468f01a4c59340d2f03533d988346034b80d46f6620d10209d53d58ea981bbe86f0437921a341a3c0693034c834bc0d4c046442290115077fe103a590e3cb1504ea377d0de4868d034981a640d4cb6be0c5226de0a28f5f214ee3d5a7b13059e0fe3209d46efa1bc50d1a0690068fbd7e834ca1a710d1a069303743c9d834c81b19eb0c17a160ea2c9c56288f5850d8c8d8e46c7a1b254e9e868d068f01a400d2606aa036d01aa41b9c0d5f0321af58d0bd4060002672108c4c7c17a143129e3e0aecbcfa0aeb066150cd8c3a80cd6b0356083048942468f2450f98857e14750f4f87a88868d03460f39d7a6a86ae46afa1a400d260d36036481195083015da1afcb9d00d810695034c81ab00d8c046553c30446909e8f4d50d18868d035601b18133e8575425ebc889e73a10390d5c8d5f434801a4c1a6c06c943ad05e84330a18840c44079403bd219011b9c86e8434801a4c1b1e069c13b5857688cd0b235433630351820a09d8344a7168200217a518ec055002a8817e017ec333e0fb5044d7a17056905db059686efaa2c0378cc5483f8c2eb80a5212960de2869051dd0dd7437621bb50d1a0d1e034801a300d4606e0069b037385b5e2ff479bf04655e1c8464834c034d80d4a06e103720373808ca846448330b6bc6028062a032029e0c0c6c840e50573bff84cfa267979c28d3643480363d47141195617a11920c54190e72b433591dadaeb3c6cce3b6719d80243d760412227938f2326cce22421db3ada58244af3080910890f423f011f0081c84710249a1a8d0d1a0dd7065fa19810cb494fa0d44869306ef032fd78641982145c2fd71728acae93b599f3834621a490d1a0693036301b940dba9e8a167c82fe0cc2ac871e5321a340d3206e516d7a190d0d4ca8a8062793a583518377dd5d4257c24d437390dd08690034981a800d38f24e61ba190a1afc86c04360a1a340d200691034601a801a6e090f5e3a848883e62b63c3e74c4847918335960cd04894330a14750d44f201e35c17a117dcad25460f109082002c4a93738b90c21fb04894330a14700a3a078603b9a13c81f5e8689028d0c48429ec119508c8882e3ddf06c6436421b250d1a0691034981a31bae4f1890f280f2f03b6a13c80a30dab2166eb2ca0a343b67090d0518788f0721073b0433d179c848a43312b6c9226a868544890489459b8b271233a2c511433883cd08ca848b081b824dc6e38048542110103908b0a7b10d1d05e84330af0f90c8a0646077ba13c872e20cbe0ffd3c3343bd213c872b4395840bd0418594b0b3616588bd54416ab6be0df2ed7e09e2f0c60cb495b2778884011e0a01df50d1236671db3817a10cc284884487ab2a50d4686a5435321a340d200693037281ba41bae0db7037901981197ea4c00335a5e650cface8a77e63c08504ea377d0de4868d034981a641a7c06a602442efe4487cefd50d408690069b0373876b604654417020bcefd412250926843c081ba11850b3211620912882e02388758c230c122176ae243e0912868919d80ed9c62ec04884487a1064105c04711de621a340d4606b0036d0124d09a2094e0230a1a691a6c8d37434e234780d200691034981ac80d7806ea037681b040dd00660465fa972d4980052652bc97998244a1a64756e846142cc8253808b0a7b209273b7f5de00cd647766ee820db48db7436eacca10d1a0690034981a641a7c06a503490243d7760103a6760395a1dadb0758244a23dc75c2124e09128661435181af40926849c1d70a34d91a6e8690034881bb40d8289da72b43b981dc4010390d18b66703468ed6dd5bc34f91a7e86a04350aed9c633a068d068f01a400d223b5b034601aa80d520d3606af2da68244a1221121e842202128c68d133c89371da706ae83bea1a246760366702072ed9c0912866142442243d11ee047e16d2ac68d0d5886ae46af212700d1a0690034881af40d8006ee44ed0d3e4351297280d1a069306ef019814b88951a09148708073b28d99d67bb4c82cc82cd8759e33b176990489420c820b808e2099f50c10124d0d5c894e0348034d8230c12250bd086615d8ba34f91a7e86a04350a1a341a3c0690034881a301a5c06aa036d01b880d2c06a90370034d80d800d5e14558267d133cbaf81d9221004105e1800025e0263d08c2860c022c231fd0952062a433b053d82f421985633a040e426021318084606000230a31fd088c8636467fa16d82f421221121ebb02434621a391a3e868d068f01a400d5006ac035581a94133e899e5d79a1064084a213118ddb57f96d2a1ab10d5c868d034801a8c1a6c3af35d70811d5d49c1225084a040e44178b59c230c12250910890f5d6ea1a340d182da54356a1ab91a3c0690034f034d875c20493447722538105c118609128937023887bbc230c12250d32069d03560b695133e899e434721064084a0d1e0477234bc091685e60912affd1d4e0eb000910890f4239011d06346040e484021a31129c094f0346a16c869f21a850d1a06910346035793e1c19855b5eac53416b0489434c834f808ca846442442243d126e082e021102538840422fc24d41b950dd0868d034981a717fa4166408aa119708c9040042f4a15400aa205790fb50af65d18057a84bb8267d3bf4a1820356211d00d1a319d03462cae98d1840e8282282850c9604700ca086608200217a508c0397e1d36212e009720efe03d201eb80f600f4f42d18146009e233591d3ca13d00f3cb3b00f6707b35b338cec07436079e5d1881e850a663a6f022eb36c92dc228d8746c3cfe0912ba65424881e501e5e05180278b6ac8200217a5730e3a5642a8015440bf00bf6146181f6918ec2da7437c8393c1cfeccfa743a851302a30e8b50b4639f713c229aa40df206f807278e8e40800848a43312bad54eae85de02ee819c1175e049a4707237b80dfc0dfe0234a11a14d88c4ee0800b71e5cc6326582f42e508097c097e13fa099e9ca5a8ab8200217a50ad4a0aa0f9807ea1d14a14f19acce59574480f7744ef87e603f6c13c40fdab66716d3a1be40df005a0741505180278ba16836d21a341a7c06ac5b4b36a970a939fe03e601fa80fda86891b33ba0f8270b99582d00d338667ab9fd19a8a100108ba39241c92a39dd0df407010467a1070082a842119b6840e82d1b9f8837c21be45b649135429b224b9cfb2b55d72ec12250cc2b9cd428e014740a3c0a3e03e901234123e0666066783ebd0d1239e503dca13d138f41384408439d74319041b140b406da434681ab00dd20dd704cfa19814f5ca1b273a621aa66a30d9e5ce80d9f9ca8b7ec8372a37390d1a06900346314a9ce521a240ff8cd66738407fc19d881f0509e82eb556d1a2ebd3464e70172b4817a6cce39b002c60cc400bd08fff1cad0267d133cb9b302ce0190d0c00b0661b3e869003502da582bf0e6450c9633b002002b55c5b4e86f9072781ccc0e6c3351427a013d4426cb35d18ce8103908420415455f07f110ad205a502d8a23f808e0121608ba268c575aa9ab0234419810ddc8dde434881a4dcb542eb8161e044808b88c3842bcc17a10cc286450323013c40ffc8689028d0e5c432ec17a10cc285711cb1a19141d9e0f2f028c3975828d07fe827881ff90d12066046eba1bb91bbc868d034881a4c0d180d5e61ed05a217e4313f82d10112db8f4a21d8ab421dc252c17a10cc2b95743b201e5017ac0665027881461b04c1b95623e373a0d121ff21ffe392d03b181e480fa004f1727905e842618130817dcb6260d1686da8356235790d1a0691037701981197e865a032c254686af294c50d22064e43870638030984ed9943393182f4219850d5886ae434681a400db40dce1260097f85f7414601ffe335918c207fa825901680722a368819d083c780f9c04f1723726130cc5048a474721d291bdc0df6039c81c28179cb155179f07f14344814658c2412290e0007084bd9057e028c39078200210a07218a99240dd05d602f329aa903841001085004290a250400421591668244ae2d908100435021b021b810de049203a801d4c1d6c075e03b101d940ed02c6c42788e3b56c4685e202f0815040a8a068a03458de19c5c410010914afc818a90e3391a1c054102a2815240d14068b08032e2e10ed68e8e4747acec01bdc0def1bb6a3ab91bfc071005d70178008ba049a4467a257d08900428082b32745c5e214e414ec209d431e018f41bbe86f04346834780d6206b5026e013a0435827735b548eae9c5c8db4d6d52d60609e8d6060a9237b4200d040042452e20c70aa846a024b024b81e1e0f2e03cd0207c082438a5468703cdd09e2c6120bac45d27128844b03c0a13c06caa3891184921be40dfa043219fd8e2580f06845d1c3784689ba9082759c94e220711a89de027a01e0d6ea4209d710f3092437c81bf40864386f08d304f16cab33fb672504f16eb1045d1c3788cf8200212290872043a043b024bc09300751075b83b380ed4336a1c33a277809e804f50757a1d596ea4209d70d30dfe4380a37b80df40e8e073ba26083b62d99db7cc233d1bfc8dff4380a37b81bde06fa074701cb01cee385903ab213c067481db20cc4a20442eb018b42c5413c5c29cd74593a41001091486625c0fa17300b9a05ce03c801ea81f3e07dd03fa019b40cdc382002f321ce50e748e7746f7037bc0df406f6072f01d080e58074103808e0b46f74b82f03dea11740b2688cf42151fa09ba9082759d8c17a518ec04f4027a8e0940b12858a4304062e8200231d808900466197d8415868732e1820021225091486615bf1228dc0a38051d028f028f80f0c07a403e481f4c0fac048d048f81998199e37ea5bf9234380a820549080323ebd1d1c8e8f43a421d296c6c8dee06f781be41bec045d06ff01c400df0070a0467a11200894041548a7049a9b2a8c9d11f5e86891b1b213d1b54c2679425463f26fcc84f407d7a1a25b1b4db4c6f6810061b2aa2609bad234380a82054502a481a280d16df4e09148e8e43a527ea11bdc0df606ff01c2992e419896f768efe078701e280f2a0798079b219c11d1c874a46f7037d81bfc070b03850c62131be0782422e8174c66d4b773191f37869bd73790839ca39dd1bdc06fa037b01c05baec3a390e948dee06fb037f80e14da5e0800848a42f4a19890aa0055102a901f2c0fc207e502fc019c11d1c8e8f43a5237b81bde0df6039581d001cbe070a1bc9a2eb80bc0049a422e0593863b01625650216220914866258c201f601ffc07b303fe8cb790ce08448228d04004245219890ce08e8e4747a1d291bdc0def06fb01c2c0e20070a1bb98ce51116c042819b52257c95b4100109148448020e8cda9094a40320800848a43312c5480ce090984747217781bdc049a43858112866d484a5445b010759ca4d99820041a841abeb6966e1036ac6e9505e842cc0b2605936057554752c6d86efa1bc50d1a0690035601b181b6e32ae234b07d81b8d8d955ba1c2679133e907b0261b62699ac8dcc514fe0543027a040b50e72873a46f7037bc0e1807c150948cca508e0090f447b05474abb41ff40800b72243d8810400826308f58a90c9d10df20e77437e81be80e0204326d2f369647ff0c9d16d52ceca08d29fab64cb37130bd1040042f4a15440aa407e103f28d954667edc3a0b302c9819cb0b26c58dc15d60914b152183d8126908b805de0b27040042f4a1a246cce36981b2a8dbd10aa2055203c501f840fca04141040213d19814da006cea0cbf43302da3c2f44dbc91dfcc6126da884f4027a8dab00ba60bcf439ca1ce91bdc0def037b01cb00e6a07411b4f810010bd2b3fb19d80cebd081c8f7e023801084082a844802b086ae10b168c0f22ed36ce6d2d0739473ba37b80df40701692905d305e7a1ce50e748e7746f7037bc0df406f6070701c300e6a074403808dab06d3e36a85b548dae967603dfa0800848a42f4ace81084204154fdc8da75089008cf57eca1170181e26de093504894235811b142dc1175ac5c10010914b3a059d7a108408e0041542240129486449b8908e0cebe6740b3af4210811c03f726ae21e1cc6123014122a0914aeb558c429d5d175c0dfe42ef113f832c832bc17dca5465b4321a3409785d8a58d8859a0ec106da436ea1a340d2606ac034911a3947721a401b9c06f10995019811bae86ee434681a440db484661bae86ee5b3781a340d2232c1081d05e846eba1bb90d1a0691036d0357866dc2fba6cc2d99208d0a28308d305e8434925315088417a10d188692434681a4c0dca0dd7036e832fd0cc0a4c005ff13bf8244a19856c468a37028e014740a3c0a3e03ad01e181e1e07a203d201f200f920f9f03e901f4c0faa07d602468247c0ccc0ccf03e623ebd0d12328603e72d8d909e8d8d20f72a0426c4f045d1ae8811a14d2a262d46ff21be41bdc07250707039780e9c3586691b19122ffb05e8425e012f4814417a16c2484b4025a812d81dfe07a303d481eb00f5a0f5e07af8d8500f6486895b0f04f4112f879d82f4219856bf685f102f901d900f280bd6033281ff10d12205e4372a1b991b9c868d068f01a400d1806ea035001bb43fb61982091285e85abea1020081404360437021bc0ea00753075b01d780ec40765076781da058d88ebf42cd01d816ba484f410d623ab96bb2099f44cf212f409860bee46dba1a400de2209d6b0106ac4356a1a341a3c2619435901491415cb0d1ac1c11746b1635c646f701bd81c1c0724072f03a380e9c3586691704004245237f80e56074b0467a11200894044b19ca210a8085235b04747a1d250e948def037d037d80e300714038532598245217a50cc4b59602f3217740bbc0670424d2383d0e10870946f781be40df40718039f01c5009a404ec4275a16400c70053e02fe246e990a41989177e05d60587019c10b268536031c81cc509da8df60e330e77591ea1be808900701119f048a433122efd8c8cd605691c1dae1d5c9f980ed704c042f5098f82f42d5d90be80f2f03ff21a2463069ede687c07d903c681f340fd00fd603f603d3c0f1c07da03f6a1a24699c34cd1a8faccf56760045d1a9e8d48c0800848a43312d5390928354f46f701bd80e500e5e0747081dc082a857d1325819c1119e841d029596589aa5840082002d5211bdc0dfe0467a10719ca412291c1c07240394039780934857d02ef014d40b26b42f6a190400424521989177e352846f7038380e480728072f03a385416857d1325818e00b2686704215015c1175e05bd6415040046ff0233d0838339442108a004669e34ac081d260d14438d3e5177e35091a8b237b81bfc351008d10e0e039201ca01cbc057d02e4b50f822eb33d82452d43108b87f460bd2aa0b58c28593820021989116c046846ff237b80e500e5e1505a15f40b26842e02ea017540ce086842aed066242f3217740bbc067043388d36c667a84004245217a508ba046846ff237fd1bdc0def037b038380e500e5e039e81d30082a849a42be89b20126c05fc42fea659820021229103c333d422e811a11bfc8dff46f7037bc1c1c207703863495827a333d82d30174c695234a5199ea10014d6626951316a17990df205d9037c01cf8082aa2af422d037f91bdc0e2f1a5781f1911fe21d4465b0375d0d1a06d1036a816902dcc14cc09903320673d068c4347253159e141001103c04481a51accf56570d22e09149fa80234a37f91bfe870146f7037bc0df40e0e0386039dc0bcc85de131b049a8234211a50890044a020029af02454174c65703464422e8d214119e8448191f0c8f42f341001091485e94331237f91bfe870146f7037bc0df40e0e039e83a380e18072c03a6039dc0bcc85de02ee812690ce0852b0225081a9673008ef02d6817f1082a9174031c013299cd41001091485e943312c6214c1a288706ff237fd0bcc8dee06f7817780bba0e0e0389838bc0e7a070c039601d300ce0849a42958112840d4a74859cc023bc0b58062d02fe21055304284d2031c022d8099413b2686834365a1c0d0c50f4c07ca685d0efe0787342e83d981f61a1741e541f7e07fd43448ca198c2416f4abb41225650c33a75a0c2103008d6046c020303cd950b818df0242a34f90d4286a252e501a340d2206930355035781bbcd0160bd0b40442a681538101e0bdf03f3215d10d1233b0036321b210d92868d034881a4c0d5406ee06af887519d1ccfec66f233a407e703cdc1ffc0fee02d30174d9fd41059986ccecc6570280119d883e3d0f828533022e8cf7067c2856619f20ce810d188692434681a4c0d5806c2036301b74655c53ce11fc04c6107f099e82f422fb9678a86da447f208c8200212290bd085ea02fe8cef9678a8421020aa1120083a08cf46ff237fd0e028dee06f781be81c1c0e8e0386039dc40d4692a6740868c434721a341a3c06ac0355b3a382f4ac6214c5a8dfe437c837b80e7c0e2f02fe213240c7013b609e807c15936339282709f9882f42cca032820cbf433024f5017dc860a31ab0fb603f8a3c780d12c612131e267a17fc31fe0b34b542081c8416658b07130717b15782ee818e42cb41c4c1c5e9ee22374062b0b170598164c318a8fdb8400826585108244a17a1234aa129034801a940d800dce0487a122108fa2ca94249a1a310d24849c034681a4c0a7a86ac036e82679133e84c30271a5f7904ea377d0de286f2434681a400d260d3e068f8462d0d4cc5ee098c267a66a01fb609d690cc66cf054908032b2c0467c12291bfc0e3f039c8233d0a968bcf45e72128c4f38410e0f68b34c0f79056b061f857a904ea377d0de2868d0348034f80d580d1f5b4b26a962ad0689190401981662c32fe0c5204bc04cfa1ab10d5a8d5e4346834780d2206b0035901a8409a25ffe0894445e187e15e23f303dde5cbaa21e0800848a446f0237c0f34ccba080085e94747aabf91bde04b8025c81c614fcc174c0b960ab705afa6014867c84a424441b690d1a7f2e0b962eb957e401be45cba0e4f625505e943312112c4e90862c0316817f10ce08685063784ed832c832bc4a8c868d069f01ab0d4543ffc0d5c9fc644853301504ea377d0de286f2434681a400d260d3e068f81a996a7c11759404cbd909e832fc19430c9b03de415f997c416550b268ade0c753184193607c19962a15040d14068b1943a15f865140400424521989650432e3421c810e809300ece03b50233d596019c2657c32e058c20fee99518c6100800848a433121ecc1ffc31d1433823a391d1e874843a5237b81bde06f906fb037f80e2006f8038501055116c0428658f0bb6213108cf4225206b995eacb08650c3f7e0afccafa0db40d5e036432ae98c207fd9953acae50afc31840ed932860ec306f6437c237b80df20dfe038581cac0e72070803a4316682f426000133e899e45f7220d8183c15d26544b2a419430f1f82bf0c61079bc1001091486625946a17300b9a05ce03d501f740bcc8739473ba37b80df406f6072f01c04082a88b60234210a82c9cca216512857e18c207d899430f9e99420ca150b34b61263081fc60afc327858c20fce8225862e993a2c23d60f63213437c8164d0e0c05de415b327658c207b39938ac8c47ff41229179ea26660f9326c64ad05c242cb21a080c2818ea0912a1290487a122108fa04190238b008824522f3d30368739473ba37b80df40e0e0380811a108d28459256d04d2024d214d4275c1229640cb23103e0a174c08ba323d02f321778647c08cf46ff237fd1bdc0def070703a380e18049a5035211c008f01dfa425f07c482253238820021ce564268dee021410798200212290bbc05dd191821269085255e66410c5ea091485e943312112c0894049a47072383d0e1087094385237b81bde06f9037d037d80e560718039f01c500e9404d20338213b10b20063802fe215800c56162209148739473ba37b80df40e0e03808233d0894049a429a95768ca0a10652a4ca21c0800a60d18c4289811bfc8dff46f7037bc0dec0e0e038981cf40e18074c020aa22d863c8848a43312174c0bcc85de02ee812690ce089360225019c44e90a659431204f500ab06b26091485e9433121f050ba605e642ef01774093486704225081a94e9085ac0316818ac09a405fc426531cb833121a280d1607b307ff097d833841128175c08cf46ff237fd0e028dee06f781be81c5e072c073b813b1410885900bcd0d5e5157048958ce81221121e847310988c68c504c840e484021a340d24894f0356035f80dca0693029ea267d0dba04d80292012f4521631fe09128425047b826790926a0af0d5905e8469f21a850d1a0691034601b681abc040e44cfa2679097a9fce175c05d6024d219c10a6a11bd08d6157682cc015942bac11a508d088b64bf706150ae1317a46eba37793282868d034981a300d4606a21654890f8330232fd0cb213d42707066158ae8bff40cc0a45a0327019ad4c2086f1437921a340d200693069f0347c0d4cb2ba0bcc848a42ef01269089408cf5035216440b5882121bae8dde434681a4c0d1806a24cf704d209d731540cc505d520872eb55308a7578385289991bec074a200d06e546e721a340d2006da0357211897e42e5d987530da8245219890e100e76081f217300b9a178e6234a6771157ac37d360c1648113c84200af3040042f4a2bd9507e15ea439699c60bd0868c434921a340d2606ac037281b7442a8267e0ba60bcf439ca1ce91bdc0def039901cf40e6abeea1afc86c0434681a400d1806a003572da59157a96214d8c45c6622887dc07dfb0fd987a8c4450feac3f6621c310d43c830fd83b22c6c9885a1fcd87ecc3f51fdc8689028c8c4040f7a84f4027981de160503dba61d40778427a8c3947b74bf20611ea83b037c8393c0e6607365f7506a25b4b062003b281e541fee0518187483bd961d40f7e42798c0d47b7c465d808c13d409e80f6f47bf284384136209d147628e08234210b020ac2eb85e7c2ed93de41b681bbe9b660bbc876e0d12051910cd8119508c8b0661866a1b951b9c868d034801a300d5cc2fe0bd086424321aa82042c230bf4356235790d1a0691036d01b880ddc2c3f17dd101353c3a20bc0846103a0d4686a5435321a340d200693035601b941b6e06f2104e819090c8685e850c5a182862f84ed9847abf200df20e4f039981cd80e7cbeea0bd085ee03fe21a240c3c0519108221b951b9c86e8434681a400d26068c035501ab80d3827d050fb0e7603a40401913041d2183fcbfb15f901006474721d211bdc06f9039301cf97d8415e50e4c8e4f46f701be41d1c10065d7306435836066188200bce872f2397d1bdc0def039c83a3d1304465c60e41192608ac1ae0912903802288c01c4224108a601530453e8f0661434ca82d50d1a0628453b05e8581a8866c6022046542322c10408a8045218038844860a48631136ca2fb942c20dce420721a400d5c60020c84a75506e7210390d20082f3b790e2f438c237b81bde0739070783a3d515c17a10c8486434318211386efa1bc10de2868d068f01a400d5006ac03558347c1b6e21125b4d3028504ea377d0de286f2434681a400d260699068f81a9808cab01408c92bfe0232a1191604421121476291286dba1b750d200693035281a4980a4377d0de2868d034801ab01a3e0db7108927c38244a21f8087a867a08c88489481c01144600e2112109206d89206e124e4304124e09128db7436ea1a400d2606a503490124d206e103a129c85da0db48db7436ea1a340d200693069f01a940d24b2ba08ca8464443f010f50d0cbf982f44bfb50c3c1eca4fe0844a0b42283b175cabf200df20e4f5f61054d02a702a78153e0404040782f7d7c5c174c156e2d7a0b16afd94395a7e6480342f3d2152162e0910890f565621088450c1a8e4224abfe036d21b7508c8868d0349834f80d241eef090906f84d75a1be40e100748142f10cf820022adc0af0856902b5843f4fcfc1a340dc418da5f6085e942e982adc0af2a1c602b4817f10b4a060616bd040042f4a2bd90af4855c02ae8a1642fe43ed95f00ae46028989fc17ce412290df09aeb437c817780e102dde53c8849a82c6012250cc287e657058b8645c50ae1e4627821fc0c86a0b50249a1b991b9e84644254ae4297afabe015f02059e175ca1be40dfa0400421a22078219c15c57bfcbad07db416845ef42f7b434487e693f82f79828d07e683f3216305ed286e546e721ba10d1a06900349834b80d40069c023222e3809129cec5c91064345c70890839d807ba427981ed90c501013426c238493f80bafd0afc2ef142b8816840fcc8689028d016317a941a8d46ee868d464f0661543b0bcf408ca887717972bc340d4686a6434681a4c0d2a0d7e037281bc8088c86434321218a009b4290c0cd70661434ca34d90d38868d034801a4c0dc406ed037401909171c1cec065fa19f431b412250914887717868124d094c049a45d702f3d0e748def038601cb05e208dce46e7a1ba10d200691034981a800d82069c02322253809520484429ea11c0147e12960c868624055b858b8244a1229126c0937024d21778179c8739439d237b81bde0e5e03960bbe808c88d36434801a80171c1222113e2ef745c71b938321a19090c480c5f02cb22bb8c00c1f650ae686c646c72363d0d92a74f4346834780d200693069701a8c0d540ddf034b01aa40d720d360360037381abe209d0232a11910c86aed2028c2ec6828d01720c22c2cf96db412250cc292a7022a0b999092685250339018a0126e2d70175f099e8244a2679133e84e4026c811610916111a5ce03eda0a7a899f44c7a283813fc13020e100e7603a40a8a8867c16813b4c12251ffe2e7057390ba850d10209d46efa1a340d960dae1739a13d40f6c8629146aa1609127c05a60ba504895739a118009ea212c43db218a44fe0064353d0a1b950dcc8dce46e7a21dc0882068d068f01a400d2206a303660363c0d820493546aa297c173c05a00867a1be40df02e7e572e815cc3ecc14605cd0053d4db081490135c0bcf530ca39dd113e06fa51132e3e0eeb05c31734a69b972901dd55cbe07d942e32e69828d018753f5430f96c2430f833e486120cc28c3e10c221b194e9e868d0319a29d82b88168d72e4a09c200419895cae2887130689a6d309c10010860085f020aa9a6d6db4118171f412250d4686a44346834780d320d3e0697811915ace243e0ba033be0c5204400232a6b442c1434780d2206cc0360adb1828c012254fe007e653e60a2905c16058c170c8b87910fe049357142313c416a0643423223739129c0690035002e38487c19850cd6addd06efa1bc10d1a0d1e037281b8c0c6c190a0cc2846553d0a1a65189e6b960912866143318b8080926887f0232a69980d348642468f033fc0d982dc3514506a3435321a340d2606a8035601b941bae06f25b8504894330a122c0a622deb023221a691a6c8d37434e234780d200691034981aa40d5c06ed036081ba0133e853d43212b6e026041225129c0b8e06578243d2fa883ee0ad20bb605e721ce51bdc0728072f26cf905206628244a19855b548699434d234dd0d38868d068f01a440d2606b006ef81b300d8206e80335a18d00a600641429ea49304c3284530249a21fc127e16060cc2a7f003f32267d0c86864242602313c0cd6a2ac433e827dc32f41be135d686f902ee8a2c489ac160119dc14f6091284644232a10f810fe867a09129038084d846583842caf96cd899f84cf2b6504cfc12290f82845d0234237f94d820dee113f103b82f4211954fa027c3143ea20bc0bd41302121e84884212810642074a1ec2f441e880f90b5420bd084b4025a81ec949b284f15ab105e8425a091483d9417a15ada854d02a702a7c0f900576436321a340daa0ddf104e813c40cc29fcc53a7a313c0cd68cfe033e8b6f828a01458131eb5460bd0ad50425a012d40f44b57a44bea206129c1162091286ec4ca0a3478093806bc0a4d04f116ac04ce96ada14f02150827609e204ce43d92146512141bd90df08dee037c81ce40e10a36e0980133a09e2b536121eaca90911048956a4211ac08d8049150d32d14165b8b2d85a7e2c87163e015d90aea855641f9048942f4219850a3a0a3e06678b4880aec857542ab0b4950d1a06e50321a19094e36860b06db21b751a3c0693035a81b8c0d2406364b80040e82f421a300db4b29e0bd086c646c7a1b250d1a0690034981b681b9c0d5f05f7219090c180518133d05e8468781a2414ee2cf7147502fb959fc86c6436421b250d1a0691034981a300d420d5f04cf2267d098c040e420c848882f4215d90aea855605678307842f4103a0bd085ea03130155459a205764363236391b1e86c94346834780d200693034601aa80daa06da0371037580d2c06cc06e70357c0c80899e54550267d30002117065b8263d097a2ca4431b21094109c058d0b75057643632363d0d1a0690034601b881a6c0dce0232a11910c80843e13c1840e82f421b191b1e86c8434681a400d2206da06e701bb817dc94310c85055533ef05e8564621b194d44363e09e4a1a60c4c9f4a3f3237fa1ceca36e121e84884244a11c808e850de091288fe27b90bee4567840e8212040e8244a1898204490b8449f044283448aa5c55189dfe58a211925920a7ab4312a75d83632363d4e9e868d034801b681bbe0dce4db3057642baa1561045caa5d642c17a10aec857542aa81559637c9d75189eb20a0bd0aa8c14750bee8330a347d4f66a7554348018c13b6417a10cc286c646c7a9d3d0d1a0690036d0377c1b9c064343130313d38c415940ac840a20ac82fba09128fff02040102408140435021b021b810de0438024901d400ea60eb603af01d880ec6876503b401008080a048c048f013c561b4112d623c313c510c19ae0d328d36434e282d50d1a0690034981b681b1e06e84ebd045d119f05e84330a1468587e0bee4305018c14fe417a10cc285ea05ff018d90cfa197a510e401a0d1a0ddf413b05181619a1a243b5caa641d7eabfe085783a7909641a64160fab0a50b86abe20bd0aaac0321a37390d2006ae03768267d0c0406600ed72bad160a8b06d44841dae133c876b42f429dfd0c18060e462d05c3158e2189057ea8545080323a390e92aafe06f701be81d5c8715038a0a381421c04d3036d21d550d1a09be4356025d84cfc1a651a6c869c434681a400d2606da035701ba10c84122908c01a6415d68aea514fc054215db81d5557ba868d035601b94133c899f43212130412ec0c5f151a81d81189e196c15208eae82f4219850db40ddf05f72a3801d5caafe15e421ab90d200dce0321218c00cd6845d062781d8108962260504408cf82f423ffc133c899f4306025d80c84aa35037321d811a3c076b462781b0c0d980daf05c7a50082f4218a05686099e44cfa25dc09b0255055a9a131535c486b109e80eae508728e082f42198556e0076043148313c0eaaab98435621ab90d1a0690036d0377c1b9c0bee536d066b82f4219850cc4899e55c0a1a340dca06424306065b04dd20eae4335aabf80cf8067042950ae1444fc9fca08008430042f87f6020ac17a10cc28662436d0377c4c320bee4335a3ab9098a067c157f01d650ce08533029508af42a5c17a10cc28662559d81d550c502b4304cf2267d12ee04d803ac2ad4d0dca868d036d0377c4c320bee4335a3ab9098a067c157f01d650ce0853302940a30515a417a10cc28642548c865b017dc86da46db236dd0d1a0d1e0348035f80d5606f110c4098f82f421ab10d5c868d034801b681b9c291917dd044b15910aaf921f8897605d70267d179e86ac439d239dd0e78868d06f781be81bec06da038b01c040e4628e004dfa233d0a9684ea1d5d04004294814a821c69127037caacb82002190d416a06e54373242bc0d1a0d1e074f21b680d8606cc02590699051c00eae427a0abf8200c2b0103b0289810e72a6b346f7010c010be41e60b06a7a145a7855a820021d214d2a86f902180217cc01c10010bd0a8ec03aaaaab00c86a0b50372a1b991b9c90af0346834780d200e9e50d60377c0d3c06cc06d781bd00d4006ae0376812c834c8099e44cfa25d80c06097e0301016080eb0876045270112c558e2abe480323a390e908dee037c837f80df008cf4234a213d408419854aa0876b432f21960171e050a0335a65c0242443f1175c0bcf439ca1ce91cee873c46f7037bc0df40df6038981c580e020723026f2233d4f46152e0bd08661431282ff80c00099f435621ab91abc868d034801a441bbe0dce0377019ad0c84867d032f076b9546a17180bd0aa910321a67cd1b9c86033bdd05e845ff818002ad415da53f4aa060bd0aa8843058183088dc17a10c84a74f06e7215d50d200c1e22e505e8552faa9d40c84a74f06e721a400d5c099e460f015d50b901dae0bd086614305818300c60099e435621ab50d5c8d5f4346834780d20069306ef81b0c1b9c06c90335a190d0ae68c4f51f705e845f721b691b6c8db7436e21a341a3c06900348834f80d5006ac035c01b080d8c0dbf037281aac0dac06d90378835bc0da4099e44cfa190d0c8484c05514aa20822e813b51c5e871846f7037bc1bfc073907078233d179c8449208705a20225813810e2a871646f7037bc1c1c0e8e039d02f3d50bc2f3a0cc28fff067f017690b1c066b42b9a15d5189ea5160cc285c602bb2a8500cd6862a4cb6019f40aa8098f42d2023fc2dcc19850cec0672062782ad908ec09fe4242a283c4f741ca01cbc057d0b2b05e84330a18300c60060a04cf21ab11abc868d03488377c0ddc066b4339065e826a29f8822e84eb82f42198553a2a9ef0321a190952320628067f21de82f4219851ffe06e54373237390d1a0d1e034801b380db006da037a81b0c0d980daf03570363c17dc899e460f018300aea8573458f817690cc60680147da18a485fc12250bd0866154c8a1020086c0438024903b3c0804040502460a6a40c868642548c818a032d80bee436d236d91b6e86dc4346834780d200691035601aac1aec06f106b782679133e866b44c7a25dc0cfa0cff027b253d82f423ffc0dca86e646e721a341a3c0690036d01b0c1b5e06ae06c782fb9133c8c1e02b9aa3ed0afc27a642aa0a3510a48174a0df238fa0bd0866154a10a5450c8c0c8e033482f78199c296104cf2267d0978296e14b60190952e8040e43462347d0d1a0690069f01b080d8c06a502e3015d94d6c2ada109c2965434681b080d8c28fb0ae706290321a1b950d1a068c036a81039084a084e16ed06ca036701b8815eea3c60d588d5e46afa1a340d220693034601a840d9205c602baa15d90910890f420d01098207417a15290064343212171851d40bee538da183088d417a10dcaa8fa232105c4156d0f8f451b07c48244a198508d8046d0237012441e5e04061492a1b691b6c8db7508701a341a3c0690035601b940d560d760378826790c868642548c818a0131e9034433ea86d82f422fb9523286e546e721a340d2006d50357026790c1c0c1e16ed05e84330a190d0c8486280306018c1055417a117dca8fa0321a19090c50a42e19fe14f6091285e84330a2fb90c60060c04cf21ab10d5c868d03480377c0d80066b428e0147429ec169855b41b951b9c868d034801a300d5c099e44cfa1319082c108c109c04c24a0306ae0c0011a58627012f48a541b690dba868d034981ab00d8c069204cf215d54f0c84960bd0906c05f72190909869fb6091485a005e7217740bbc28b1093506290b0104894205010d810de0764076781d550ec08629026e21ac50d64868d068f01b680dcc20b90c87077642d187da945d8152d09148662429581290fce419891c7e872346f7037d81d1c073c033822ebc5e7c860c3bac893433141a340d2006ac068f836dc4fee17a2133c9800505106a3543aa1a340c4c893a088006294f430489429ea35f91afe86c14346834780d2206a30370034dc1b9e04654249a190d10fe087e0c55040042d002f3935d60e77420aa1be8107e0701119d06ae4f8705a04bed069c50a1a1a4c0c6006e80c850ede427a079d84c7a1a343554267943b8263e096804b5099b05e8425a812d915041679133417a10d4686a5434681a400dca0db74db70b3e4efd0a5e0a1b05a60ca304f1028c285b8242aa1701a7c86a04350a1a340d200691036d037380d909e8a0914a8300cc50a77505b284b1416a85882b7041582f423cd9121c8d3e4350a1a890d1a0691034981b681abc0dde0baf0bee9416824394b943cda091486624384039d80e9010cf45e7217500baaa0ba0ad8056d02fe22afc20ac12290cc4873d439f237b80df20739038401d20219e8bce45d70175821c4126a413aa7811bbf062809b905fc455fa7748262040e842fa810834601aa81bbe040e504e811d409109dfa469fa1a810d42a129068f01a400d2206d4037001ba81b9c0d5e04cf211d5407c10c020ac17a1080204be0c00020d80978098f4306031fd0c84a7680328018a915fe16ae0bd088ff0487a34f90d42868d034881a300db40d5e04cf21310098a8452081c84c617dd21c14d5f061e0ffd061e0fcd061e0efb05c50fb311731b9d05c51faf05c50fd505e84330a15340a9c07c807df01f650ae4a74f43632363d0d90868d034801a441bbe0dce037722378330a1981197ea69a4327032bccb4c313d3c9417f42fe42679098884fa0fe28b360efb068907d781ff00f64076b03f301fc542a41df60c0c19560bd0a7b044cf21318133e897e17dd044c094b05690b8306614335a65b114cc1348276417a10cc286450323065e90a685e8835223478697c1039097c267e0bd0897e025f10288330a347d4eaa86900319a76c83148190d4f3e160e09d4134e4ebc190e0c8685824cf486e6822681760252c19891c1c870a46f7037d80e72074a05e722f3d0bba44a64e6a9dfe175e0b3e219f099e428b01195099c846444178868510fc13020a32267a0aec8836133f05a320430452022886368346834f92bec9dc4330c17a50ad20bb602bca15e9179c8c0e039ca17f11bdc1cf60ad610564d52260d44c1276d4331a76e82ea0cf7939a05e89393a7318378866b90f3a1060232c98345e7c19850ce406750b570ddf4378a1a340d2006c60372836dc4e36190a0d188d1f434681a400dca21750c8705a013068bce83462347d0d1a0690037281bc53a4c1b191b1e868d03480377c1b9c209d0c85048a4234a37f91bfe870146f7037bc0df40e0e074701c300e580e7702c5a1799179e85de02d6081a824d4509935bc2fb94c5422980db505e84330a19ad464e868d036d0951817dc866048c6903182f42377d0de2868d034801b941bae0db70977064382d009a314c1a8ad60bd085765065857585f7218c0335c9bc94e26868d4e1f06c6037288c9c20569ade0bd08661436d09bfc0aec8d8f436421a400d220dce037701909197e8660433e818292a3417a130ee041805f7211951a6c869c434801a4c1b1e06e802baa182c321417a10cc2a1ed10f3819810c868642433902ff9315417a11bbe86f1434681a400dca0db7229905e943312323c0c9216c20cc486790527865585f7218c0321417a10cc286330318819ad20622fba0ba6056116bf16482aed05d5179f057d0b270dfe4380a37b80df40e0e073ba2e6856f018e02ca41229094298020800846850e11804833121c05224e86fa067b116d837b03838805c15340a9c15ca23201b964c54190a091284885047890f839ca405533bc30bc15ec46e24cee228245e7a37f92052994220f41d321d1c874a46f7037d81bfc07390385101c834681a400db40dce0321a19090c4c85de0b961f660bd0a67042f4230d80c302fba1d1c874843a5237b80df20df606ff01be00e14883e080085e943312117408d08dfe4380a37b80df40e2f0394039781d1c074e0391039dc200c99b63282890f514a211d1049c1ce51cee8dee037d038380e02883e156e823a0cc08cbf464f918c8338299a90aa4992e091486624338217740a6c06391325a179948fa854b4276a46f44c6a25ea42bea287c094856124c542648434681b941bae0c7f4330218900c9699260914866245d7833d844fc126a0bba06390b2b052b481f048942f4219850cc486a3036d0377c0dea049345f7219ad0a62067c065701a050ce085d905d785e68477a06a8200217a5097004b903cf2117408d0a1d209d90700110f21128234c17a10cc2a61f0335a377d0de2868d03480375c1b6e21ee197f05e84330a18c00cfa0bee52fc0cbf8330a1ad01bbe066b431a014c027442f3d179c85d4226d0661436d0377d26ec39dd4c1086fa045b01c0423441ce51cee8dee037d01c0408d08469422e2077825108804234c32b8335c1cf51bdc39fa080084480225207888bc06da90800c7f824523a390e90874a46f701be41bec0dfe037c01c2808d0a1ff2019045d03312975d08d08bb606ff21c051bdc06fa072f03a380e9c0e7702cb240180ce08bce42de014d83434198908ba046846ff237b80e8c0e8e03a701970200c0670429b22128a25048982f421a892472869303050377865fc17a10cc28d3e435021a890d1a0690034981b681b9c0dde12618cbf82f4294f14b04875d03c483ef8101e0bdf0330a962c497684f112c5219384b18259452cd019ad1bbe86f04378a1a341a3c0690035c01aac1adc098f4804a11c8e9cc19850a60067e04c7a32fd22f01aaa0cc2853d46bf21a340d540ddf04c7a821c335c13f0efd413c52c4c9524330495250ea48abd1bfe917146f782eb8089488ce4af00660437721a441abc95ea0912846b0236048682789013862709b78244a13c44ab8846b023601e504acc0784451b01e15098a0486469f21a890d1a069312a323779204c19850c9c0486469f21a890d1a0693036d0377c1bbc93764a9c255212ac21094ef8c95550d1a06ac202706aa04c7a1384fc9417a10c1c45fa0eb28a360eb104c512a1088504a8c865822fd06ee434883578809c17a10cc286da06efa45b902f237390d2006ae2027065848c708ff0a1b0489528aa103008d8046d03ca0947909e22529128d293650cc286ac46af21a340d2206da06ef81bb926ec885c49ac84cd435621ab90d1a0690035d01b681b9c24c00a1d0660437721a441abc936649ac84cd522a81ab1284e40d20cc2a4ef420501d9049fc84f10266a1ab10d5c8d5e434681a400d2206da06ef837380ddc0660465fa9301116c2c7831b417480ab416060cc2a4d64278813350d588d5e434681a440d6c06da06ef81bb813dc245a110b866b9275a13c4099a914840bd0661526c2937009e204cd4356235790d1a0691035b0377c0ddc09ee121b0cbf922d066b8283092e4442e88b209e2133649ac84f1443f05e84330a92ec09e204cd435621ab91abc868d034801a440db40ddf06e701bb80cc08cbf5260019ad0cfa0cae09768c7f82f4219850ce4064c10f70c7f83e2a28d83e1c122548e824a9427d013e40a4206604249a375d1bbc868d034981ad80d4409ee423e0486924ca92850cb0247a452f01a340d7408ff143d07c504f721ad91ade868d03488375c0db8916a0cc2a48f04f721ad91adc868d03480375c0de216550cc104894330a91e90d1a06ba06ef819ad0c9c06604376234780d7209ff42390124d0a5c047c065b0a1e833123a380e9c899e1a7c0dd70330232fd13ec0508090d06614351a1a950d4c868d034801a4c1bae0d6e037901981197e89ee4327222d90dc21770d75c37b8abb417a10cc286a5435321a400d260db70379047005f7417a10cc08cbf464f832b85f7429780cb01024446305e84259812d4096c096e03a901df80f4a07ac0201817b447d28936121aa198509e204cd4356235790d1a069106ef88fb40ddc07a0465fa28d81e7ca217248504894330a1989480c04f10266a1ab10d5c8d5e434681a400d2206a306ef890200d800dce03770124d0cd68660465fa19f00a62067d0325814f518fe8a3f03120152d1c7e872046f7037bc1d1c074c033822ebc67bc90210a66068d03d02375c0cb032fe458022a00f3b0661510b890090a748d92091284f10266a1ab10d5a86ae46af21a341a3c0690034881a8c0d3c06c0035081bb80926853d43302253c0c9a4ab2091286a3035d08618249c13c4475aa3dd11ef229bc2a48066146ef819ad44868b2e47a5223247b52217079f228d9110419850cd6a3d5433f053b065fc14f50d808690450904894245219852a46868d035188a804462079d43d0228d81e7c84cd4290814800d5a86ae46af2124d1a3c06900348812980dc00dce037701269197e8e0e4384219f41bdc06f9063fa37f80df023360c5523ab0fcc079d827088d2546dc239a51c8228fc38bc848942452375d3282868d024e01a8c45800493510d854b8330a19ad1bbe86f2434681a4c1a7c0dd7035308c783304549029d806614330232fd0cfc053d4360273140d2006a009c3090f8330a8c510d1a0ddf0335a8c640a7a86c04360a1a400d2206ed06e7a2ae8330a1a8d0d4c868d034981b941bae06f209db06428330a198c442e22dc079f2890d0cc2a27a076f28d8d0ce8888646aa217b03ce229380b960f4e42cd088900f50854b422e8112c0e44a1cc119f04894358a1ac90d1a0d1e035e834fc1afe06ec0487a14f5464c32fe46428671110b83cf945b81135489381be40df0232c1121a8cd80f50a2b4451f829380f3889b6510c86b2820022cd80b340ede47a721174119e8468420e0217c20ac18a0189e079c43d42293915a48948330c1424129e14ca0cc28676033a1874918da28fc45b88c7209129bb039071524458d22fa116e23078330a19f819fe0cbf48c686428244a19851a7c0d7e03728375c121e853d4321232fd129e0509033ea28f8244a1985458c868d069f035f81bae090f429ea32fd129e0509033f228f8245219850cc4a2dc116e8548d0d1a0ddf0335a19f045ca0f3e4294019c11d1c874a46f7037d80e72070a08218bce8244a122945b685d405e7a1ce51bdc0e0e459f15240d470b2e448704894245219850cc486a306ef819ad0cf8067043a5237d80e14049a42530124d08e404fd435ca34781afe06ec43f3066146ef819ad0cf822bd02a5a14b00a6622310f410662471fa1c8d1bdc0df6074701cf00ce085d4179f048a48b2812690a6a115943a3229c08010cbf433e86428244a19850d320d7e03728119108ca853d43212190d09520cff214b0661435a0377d1034377c335c11a108d2845a3f410ddf4ca1064283a722138321a7cc04db412251bae99414346811c909c419850cd68ddf437821a341a3c0d7e035f014c829ec1a340d3211920d5c1336116c7e820800846850e10116820ac14d4116e054b50e68468859b8172c7a7419850c6c82520a7a8cbf433f05328244a13350d5886ae434681a401a5c06a3069b011600926887e08c306860ce10e0e4385237b81bec073903a5081fc33141985435c84cd435621ab50d1a0d1e035a0377c0d6422050335a14910bdc1b941bae0643433906608372864383a408198867c12290dec86f846f701be41c7e10cf4252054b8266a19850d5886ae46af21a340d20069106ef837380ddc06424321a1981197e867d2447070c094b15241bbf0661435d0377c0a1886580cd70661465b087511bae868d035d0377c430e14320a58053310f887a08a76066083d0253b10ea412290e00070841150e3f4253113f868f01ab4266c19384412a2110cc1117843a9067042ee868683762347835cc1001091484684234a1168116e81ce145e064e029104fe8335a18d0841c19c10bba05d30bcd07014fd98bcf82002168008d08469445b0223820ac1985145e05210330232fd0a7a864e033f066b90ea232d8426e375e0c142fba1bae86ed437721a340d20069143b506e546e721ba10d1a0690034981a301b1e069c43af066b484d0bee82118464845f895f8346034d80d90040e42baa109023241454196c32fe219837fa179c854b439e237d8391c1c890df41c060bd28af650e3018142fe412b05e7417a50af2861215ed06ee0cc1088f08d3048a437b21be11bdc06f906ff01c2008d284490935048a433121be135d686f905db81c200e9010cf5033049a876f213d43ce43a7909ea1d560ee684f50f6b04894330a14701f5e86890a7b08ff065b14b08244a1a300d4620b6081d062909b90463434ca34d90d38868d034801a4c0db40ddf035701ba0413a05e850890267d416a864244cf218000c182fba0a7a8a5e0cd7047c0297050b861f0573859b87d98351a1a950d1a06900356036dc4224267e0c5026da21201a3208b0093708c3063117dd082e090906f1413b0699469ba1a340d220ddf03608827429ec8594244c12250d2a069906bf011850a7a849e088d049e049b814f5237e12120bd0868c468fa1a490d1a0690034981ab00dca06f1036e8267d413a0bee4300064382f42850c08ca843e020721a311a3e8692434681a400d2606e5037881b74413a45320bd08699505aa1a340c4c46722084103a0978043d1056099f8271012f44db41a8c249c45dc286484cc0ee084f30ee304f4027a87b4823f011f0081c90805093868c83baa13d03dd44ab4356434f9231e847a0d1a04733f97084e081d06a34352a1a340d2006ac068fa118869f21a850d1a0691034603578133c85e84261841ec405e2fba189c2fba0bd0861a414d0693036e8bee8330a1b691b6e868d034801b940de2102f0fa390ac825e040e82f4219850c4206220c83060017dd047d121f0d5e5046890f8567040e8244a1a8c0daa049344a7012a82dcc34f9231e82e60912a0de434681a640d3a0d3e03630460908ca857642baa10900830040e484021a49129c06930242a1b74417c23ba091285e8434601a8c0db40ddf0249a827441928d36434e282d50d20069306c781ba00aec8575432122ffc0c162fba091291824232a1140129c040e420c020b80aec91b3090b059e1f9f05e842bb215d5155c056617dd05e8461b818645f741140249c1a650d38868d03498377c0dd082960d1a1a8e08a81192176c120a0d5c917908cb099e4335a509c35648204867c18705f748274321c1d200ce08e763f35040042f4a25bc0974140e0cc28d0f20db0ddf4378a1a340d2006ac08d2a12f04cfc7d1c63fc23dc207411700914913e0cc50473248105d30b1106910d43068d274d0565081d049a445b84688fd987018298032bc338632fe0894162620428579437c8e4f8fcc0f7688b58bce834681a401bbe0dce0335a18a0321c819020ac1001091486f6070701055111c126a116c11a20ca4062b19ef048a438401c44229a126a0cc484a542f3214ac89b42ebc338411743dd412290dec86f846f701be41bfc403a0bd0866143108188863fc17a11ffe0bee436d236d90db8868d068f01a441a7c0dd7035a81b580db206d2033025c003f3c090e5022016e13fba176a169c16920b50156a0bd085ea02fe87f883fd007cc4c6c07fc035688460025906b54405c8dd7437721a340d22068c06af06000207417a10cc0864b064f01808193e07c242e587f400f9ca00e447b077bc18fe8c5f0fec068b40800868c069701ad0081c9999420b01304082a885f02b5822d83f94885e437c8df78bb121a340d1806c5036881b540db0040e42d207fcc3ffa86350ffe231fd105c0dce48c1890e87ff956787ff818d4165e0c7f4373234780d980daf02e9058582b4218d43bde31fe0a7a8d7e436021a340d2006b4035007e78487c7f7d0bd08bff0c3ba1554166e5d2a165c18770fef25d70d30c2cf83e6418d408ac4be2121e8488447f1faa824521be135d686f902ef01c20219e85d509350ab702e986e7108f26b9222a2190e1a7c12220e5210cf42be81754d27c16710d20367e0b960abe0af305ca02b4817091cdc8e6f46f7037bc0e720e8f206d0400441f010550dec8dee037e0432837d0e7787ff837390dd0869003498363c0da07ea6175c45c62f32103a0ae8167208008e8e43a4237b80df20dfe037c011a5089010560ba67812084a042220230bcf484a867082ee8bce86f70e8e82f427e490806080e02f6817c0f5b417a10cc29f690fba07df83ec68622031182f580bdc0c7f4f7721b951b9c868d034801a80121e848842389ed48244a21b810de076402010101436961eb6431904638a69412250bd08661431087d8d10dc086f020101014369614d83d6d05e842a681010101e05ec05ef9d2d89230243d09109f43423886d2c3ddc86320a6281039084a042602110607d195c1f464fa7a1a340d681f4b139f066146eb819810ce46ec20cc286b006ef813410c5019ae18fe8dce434811a58330a7c313e5c1f2f0e9c85a300cd69ecd4326074c9105c04190f6c81ac00db404d048360137518fe902a0d651ee1091306614d2487c890cec09af092621ac10d1a0d7706eb8149909f81982091285e84330a74e43e0a868d035181ac00d6806da037a8124d09a08bee48360297c129c04a80314013a50cd6860e0d031ee34f7f874e43e0a868d0f6a21894f76c19851afc0dd7029ea19810a60488e0bd08661433b07bb50d1a06e906eb8198109f80bfe0328a65b008ea1eee4a62853490844103a3d8473d6091285e84330a1a8c1bbe1ed44249a19ad0bd4094e265904894f70256a4920419853a72168c0335a7b350c981ed44346835f8286a053d452f99fd8244a1a8c0d6806da0249a41b014be50060cc08dd7437621bb50d1a0d1e034801a8c0de806c00a74853d82f421985101c080f0f5ba18840c440c7f46e721a400d40600a248c600a0bd08fff0f1fa15340aa61ea30e7aa12d4096c0754077f81e8c0f5207ab43d601eb41ebe1d9f4ed31e8d8244a17a10cc284090437021bc0ec8048c05f724918265806da46dba12210d1a0690034e8375c0de206604335a16a0e8ac12250bd0866147ff873d5096804b5025b03bfc0f5207ab43d603d7c3b3e848b0edda14c03cd69e760330219c80cd694273761066146eba1bb13282868d068f011cc1bbe06c30335a313c55b445290cc28b2e0f2d0650409108660469f234fd0d1a0d1e06ef81b0c0cd6864d0339877e42ad4122508e00473024e879510c96792e0cc2866046eba1bb10d1a0d1e06ef81bd019de19ae3c8c07a842cd015692efc1b0e0afc05d30d5c2172c1e9c8b370cb412a58244a17a11ffe1d2d4206812cc096804b5025b01d480ea80eff03d181e940f5207ab43d601eb41ebe1d9f4245824d83b4c1dbb4296014c00a5a07a04d16812250cc28d2e035a01b281bbe066b4f01019810dd89941468f011c0093a06f40677a313c0f5085b402e98782836c00f4e42d09e048597031dc3c080f4e4cf182cdca724172c156e6b160cc2864b0339019cc0c9c0f3e451b077dc301c1222166e059a29e304894238024dc3bde0c7f4ef806038487c23d8ef2c37390d2076f21c6c8e3746f7037bc1c1c0e8e0390040f8ab6418d409ca057c0eeb86d800c868f4e43732172c167c0d1e0dce01b300b081ea208008b2e0ede21a401a6c06b3036681184136c0584076f21e710f5084b2027a829380ba615844225855d933c010c746f7010781bfc0415445b08cf8357099f829ea35f90d80868d0348034b80d6806a0037686665091086604dcd22cd831980470032582cb80f508f4e42e59b9c8244a198514de049c0292812213af034fa09129d9103302375d1bbc868d034981a8c0d6806a20249a243d14be094e09cd04894330a192c3b000488469f21a810d1a0690035181ad01bbe06c00249a297c139c959f0a7b06614238074c83a828a3f0537813f03ae8868d035a0377c23c4273a09128661434c834f81aee06e50487a14993ac4066b437821bc91a3c0693035a81a9809cc894e092704894245219890cf80634063fa27390c480629026d01ad50f508d1e0b1181a90207c04934253025380934846105d703b79089404a54385a38791bdc0df6074701d34200c0cf70ce106614e9c819ad0a600634029ea2739255a35fa09128ddf437921a340d260d7e03531c8f8330a19340ce8064e0e4b08ee8244a17a10cc29b680e8a2102810dc086f03b20123017dc9246099601b691b6e8488434681a400d3a0dd70378819810cd6864d032708ee8244a17a139ea854e0e76215d10d8c8d8e46c7a1b210d1a0d1e034801a440d4606ea036001a840ddc090f424421981248084894330a11cc08e4049c0328a14f50ce455d60bd08661420721a3123e6868d0310818880dca31fe091285e84330a3ffc0a980a9e054f83af80f1607ca03ee01f791f7c0fbf03f181f6537fc9c31432587295397e1bb043468377c0cd685300e62814f5093805210291812211a7e86a1468f01a440d520d5e0260099f86bfa1b011a3c0690037501a80dd7419850ce4052503398172c395c84894238024dc37380fb642c221b311a3c06ad06bf81b98e53412210d4086a1434801a440d800dce06af055b829ec12250cc29c8d4326819d00c9c1c960477012211a7c86a0434681a400d4606c0391f0489434ea1a790d1a0d1e0351835fc09268a5f0a7b04894330a72080cd68ddf437921a340d260d3e035304900487c12251ffe0530031a0718409108d3e469fa1a810d42868d068f01a400d2206a3035801ad00d7806c006cf837381abc0493429ea31fd249804e84229822b80b38899f4314827dc293471750d1a0dd706578cbf8244a1a8c0d6006b40249a71342d188c7f49da23739129c0690027421ab809a084d5133f04894e21014f50d808690035001ab8121e894e0274241f04cfc12251ffe04fc0926013a1129c045304570243d1a7e86a0468f01a400d780d9f0293218a42ce412250cc2866046eba1bb10dda8dde4ca0a1a341a3c06900349811c00d4606b0035a0377c0d3c06d4037a01b001b9c06a20487a703009268a5f04a7014f53820066b431a0493463fc198519dc052202d488ee8244a19850938049d029ea172c0a60066b4677a16d0189e0fb6455b8174cd62c198537d6066046eba1bb50ddc868d034801a441bbe06c006e7035780c8686424817819ad0cec156d0a7b04894330a192c37561bc00dee21a341a7c06e50487a40bc0cd686f2434981a98920412250cc286a3035a0377c0926866b452f818d0205e86e646e72373d1a3c0690034881af00d4006ae03608243d0910853d44a7013f009d0899f426a85268244a19853760868d06ef819ad0a60102f46e72373d0d200691035001b040910849c0a7b0d3e03748122108e604720ca306614339819c80c8685cb0373237391a3c0690036601a800b00048847db211c0156e05d3357106614dc526e4c0c86902f033906b94dbac12251b9c86e8434801a4c0d40069c0244224dc232c12253702902f4372a1ba10d1a0693035181a7082b412250cc29b75434681a8c1bbe04934335a297c207086740b440d378330a1a641afc06e50232240e008ca86434321213940ce4053d426d10a587ff82cb836a01b600db126d843ef4423820742cf83ecc17a10cc285764cf9a1b191b1e86c8431081a340d20069106ef837380ddc102f0911866087ff810280ec6987202d00e9e82f4217a817ac0bd702f6017b431be122208f98243d09109b13047f01225081c9a610d69210d810dc086f021c0123008c0132c0d962327c193c12d344772377d0d1a1a760cc28fff03302375d0dd886ed4346834780d2006da06ef81a780d980d9f06e7041e10cd686250d55a31fd0c6a059c42c222e7c12fc23ba091285e84330a3ffc0c020bff0c3ba19811bae86ec4376a1a341a3c069006ef81a781b5e06f4069b01b001b3e0dce090c831fd0c6a06340335a6bb4081c843604370118435e0059c4557197082ac82bf832da23ba080a08f733fb06f6437c237b80df2073903a410368a13866b8200217a5219e86f9037c0393c0e660736039f0105516bc85fc442f8169515be15e60bd08bfe030018d68d3a1ab483662347834d438390e108dee037c81cd00e66466e0cc09aab46ef21064ca046afc207c10cf437c81ccc0e6c6ae61c1c870846f701be40e68073302d28b5f82d9a601d0e689029207d1a9803b98488823e6090f42442103908e2047d33fb0660430221bb11a3c1b7a0bd28ab702e9842600bc68739473b237b80df20e6e039e8393c0b8485fc430885788244a19853512851c028e814f51afc86c0434681a400d1806a003570103920fe12220912922208f98243d0910840e4417011c433fa894e0230a1a651a6c869c434681a400d260ddf037681ba026541982091284360437021bc09240e9e4230a1a651a6c868d03480377c0dda12d30cc106e848d3046587ff83afd0b461d8e091299e30cfb8633034b68492331719f54cfd86954081c868e468f17d3820b020b8083204740238811d4d23412290e100730024d211702ca4410c2f3417a117fc0c4e2cbb04894330a3ffc33fa8a37028e01474147c0eb7078781e900f920f9f03e821f4c199e077343e721f090b4004b20ceca174c34041a2c4346976282f423ffc1a5c06b4036881b540db008af02d20176809d08c5f0d0da2ff818ee066049c2057682dc210010ac4177d468f01ac809b807b5427a8112c149c19e0020aa22d8119e8dfe46ffa37b81bde0713072f01c5809a6059442c309bf829ea1b010d2006ed0ccb0cbf8244a4a68249c1225123e11f30911128e82cd01898cf9c67c433d6103a0aec91500c87068c4346834f80d8c0dd709c4090e82f426654cf443478366432fd0cc086020ccb0603848741660254e91500aed06f6437c237b80df2070b0865a11e0cd6c12250cc28fff0cc5a28dc0a38051d051f01d681d6e0f0f03e483e7c0fa087d303eb012340964175c0cd6211c0338086ed434801b0029ec12290cc0864b064f81f090ba6180742e4853f10df207080386839d80e90100602f3217780934844a052784a582f425d840bd0868c020726654197e866045ff01808332c090e469fa34780d2806960359020dd136c111609cc89ce431a88af85b7156b8377237790d22069306af01b200d4405744be7825fc8bfc122523e612220947221b810de0402024604cb00910997c434681a741bae12fa0cc1066146ef84b4c0cd68660431281bb11a3c069e06d781bd00b4c0fff0477217440a4433be0cc28634083624268335c17a10cc28fff0c8aa12d0096a04b603aa03bfc0f4407a303d281ea40f5687ac07af8100c101c04b20c9f065040cc08488469f234fd0d40868d068f01a401a5c06b406ef81b0c1b9c0ab649538193423c453920d1a1b961bbc8693035104888244a11c030c2868d069701a8c0d680ddf0c94a1bb11bbc8d1e034981b0c0d440ab64487a11cc09268a5f04a710698330a32fd0cc0864b02d402ad90d8685d3068f034fc0dcc090f4953832bc08fa066b4457819c80ce8150909cd06614c89219a8a0ec17a131f0841a0c30a1a340d1806b4036d0103920d80bee44c7063f0295898d40a4b8198118fe85a8037322ad91a3c1b0e09128661428e828f84e7412250cc298e1428e014740a3c0a3e02468247c0ccc16f44ba521a341a7c06c603728375c121c92a7065fa5bf918ee0b6e0aeb1383431918d58244a102c08d6046c024881e501e5e52d20c02060308be8660891c848886eba1bb50d1a069003518525c1b9c144918ff05e8459b861150a9a18770c5983ab80f3a07be07bf81ee40f0413834a62852d9316e040e4bed010880aea917a2305041a020c0122123001196091298a60c4e221b810de049203b203b3c215e9872469b218c8233c534a0802045108c12461d0d348d36468f01a400d8606ed30bf05e84330a620c197e866043230621809108d3e435021a340d2006da06ef837380c84864348178188820d8867203d1066b8244a11ac0834618e091286ed46ef21a400d260d36035101195121e8488420c011b0c31c17a10c020bff033024634321c12250812086e0437812480ec810af499601a650d38868d034981b681bbe06e820fd185d434681b081bae0ab642d406608244a1a300d46040e43d1061380cc085a8055b21b0d1a3c069a081c01195126e124e091286ec4376a34780d2006c3069b02ad92070468a0912866148db246850aec894e043701b191b1c8d8f436421a341a3c0690034881af40d2c0d360360037380d4206ee0232a19090c868488465fa24dc0cfa082e0223213680a7a851d02848139429944a952f9a5aba197e8c1f46eba1a346df41001219e86f9037c010550890046946ff21c051bdc06fa0747039dc866c1a850d220d5e133f0def0e0b04684234a117095b4433d0b6686f90e6d08b6082b06f8082b08fe121f05d30b17097f133f09b74417048882f425fa42fa68d1e06db02fb920d817ec02ba21834183c0564065fa375d0d1a0d2e035a14e4836421a440ddc48ea0bd097da02ba21b190d90868d034881ad00db406a105f7241b0121e898e021109cf82f422b3c084c0bee4487a1b690d1a34fa1a7e0d8e037604e20487c2db820fe243a091285e84330a3ffc146e051c028e81478147c075a075b81e181e1e07a203d201f200f920f9f03e821f480fa607d503eb01234123e066603dca12c82e32174a0bcb85bd10d1a0d3e036301ba41bae1435065fa198117dc8db6436ea34780d2606b50349015d12e000b6e02072243908ea04740ca3175c0bc42375d0dd8868d068f01a300dbc040e4bc6025fc302417a10c96060202e9977c82f4219810c96060202e985d890d1a068c020725df11a3c06ad133f0694034b01ac8136c07b54222813d4089608374234a11c01bfc8dff4380a37b81bde06fa039903a380e6a0e770803016c90b6685e645bb85a58356099f834681ab01bae06604301099f820085d590d68868d036302b382ba45c000ae88d8e4364234780d22069e035081bb80cc08c9f064f173682f425cd50c020aae0301815600cc08dd74376237790d1a0d1e034981a300d68069e035c81a88081c84fe0477172082f425bd10d1a0d3e035c01b080dd20dd70a1a8198117dc8db6436ea34780d2606b5034905c74081c8ab642d4024390844042509cd041a041b02abc09fa19460c4816d90b73a5bd10d1a0d3e036301b941bae12a7065fa5bf920d88c7706db21b751a3c0693035a81a480aea970002072106816dc243a0848084e09cd05e8432c82fb925f08db6468f034bc0d6a08af421189ce82f4234b80d6806da05f7241b009d089ce44c701838115e8cbf48c692a782f425b010d1a06b4036d05b1017dc906c02ba227390d90860e034881bb865fc17a117fc0c4e0300019810f6a86ec427a8112c1a3c0469435c837f91bfe84fe06f7037bc0f848713038b02938822417a117dc906c060f09ce82f421b180dca0dd70953832fd0cc08bfe02ba2183417dc8db6468f034bc0aec8c77097c21090457c17a11ffe156642a681538153e05f603ae83af80f12078b03e501f700fbc8fbe07df81f880fc604040407817b00f7484b20b2a259b82d0c158a43120580c2bde066146ef819ad0a6056260a600634063fa373d0d2206c10a7b04894b30059cc2b5204934291814840938093f0268256690d608d1e034681bb00da606e90330216a8328c26bc09a0862a435821a346dfc129814be15894b30059910c4809af03db213d4089658662cb28634063fa561c6e7419850ce805240330213411bae868d0d61164a0cc304a546ffa37bc38641938335c57b50c48160f42530297c2b128661451f819d82c8e066b4af78ddf86f70dfe833e018d02c6c84700b1ea34780dc0062a4290058e43e1c12251a7e06b50a00848682452198908f058be091486624adc01ed90a4007c34b14812690e14962346fb01d280ca619c208940bae0252a162d0e1c86fa0e5d0662470721c291bdc0df603a581d28200c067042eb0cf78245211a51bfc8dff46f7037bc1c1c072c024d22eb82c5c12250cc295ad468f01a900dc006f00249a580c0cd6862a429195fb831401ed909ea044b02e9811a50b16910f1bff0530031a014f51afc86c1434681a441a5c06b406e7813a1254e22be0d1a06c60ae904894245219852b148a3f0ad4856b1094c048b0ae2057282ba48d1e034b01ac80de015d00221819ad136e052203db21f0d09ea044b0adc24ae0234c34fc08fa121a0cc286a90378019ad0a48052209810489431a04ac918fe894e08c20dce8244a198508e015ad468f01bc02b7007b64292019ad2564894e2769048a427a8112c08d28dfe46ffa37b81bde0e0e03860547024d436382ba412252b3a849c092706614351a1a990d1a069303728375c0de40c7f4330218d00ce819ae2b348d1e069f84888244a19850d4806d4037501bc0092685210292824fc0cd685aa031a0194418fe918d0cc11575029ea1b010d200d8f0ae9047c092704004245255d91bdc0dfe0234a11a10890045c045b01269082a8708437c86f88a91048a82ba2363d0d9286900349837381abe0c7f4271899e8803054b82ba21b250d260d5f133f05da0b7105e84330a3ffc29c084b4025a812d80ea4075403bf03bfc0f3a87a303d281ea40f5687ac07af03d7c0806080e02f6812c829d80cbf43302192c2a4e152f0a9a831fd0dca86e646e721a341a3c0690069701ad00d860d8f04e7253910a6005980335a19340ac60ab60ae506614339019ad0a6009ce4a9206b486efa1bc10d1a0d1e0372834bc0d6a12a729c90635031a0546d0d1a06ac099b0e0e070f812690bbc045c12bf044a05d704a58244a19851a5c06a3035a0377c0cd686720326819d00ba614f20487a122108e015090808a2538457c122514be0493449b016d016dc14f904db01e7109ea044b0865a1be40e66073602d285b2835921acd1a3c069006c701b10156c15d229d61a860d2c0d4f035901281136c11120ddc869106af04cd8244a297c14de0493424e8cef8244a273d139c84a9115f04894a0e852f510dc086f075723b3c26ca86320a692375d0d1a06b4026189cf82f421985197e86604307032b8139e86b4435aa1a341a3c1435437812238330a1a311a3e868d03480375c286a86f1244d05e84330a52ac296c14004322852bc330417a117bc52ce248c243a0bd094ac4305032fd1bbc86930351090f891c890f8244a17a108d8147b0a00251990bd414974346834f80d8406c606eb832fd0cc0860d02ba21221083405a8156d0661434601a8c1bbe06f50a24848e4091092264244a19850dd886ed4377234780d200691036181b000d90124b0249a253c0950053d433b019ad195c1a060bd08661432282f5c0cc08dd7437621bb91bbc868d068f01a440d26068c035181b0c0d9006a202442492c08fa40ea091285e84330a50010bd414304a1aa1a340d1806a30a24831fd247206e646e72373d09108d1e034801a440d860d8f037681b04249606604249a19d0129e14f6091285e8430581828197e86ec4377237791a3c0691034981b0c0d9006a202ba212210834124b0207223dc249c17a10dca0dd7063fa182865fc17a10cc29426063fa18280c600cbf4335a375d0d1a377e0cc286e546e721a340d200ddf0376819ad195c32fe091285e84330a18840c44062303b201e5017ac07be463fa1b950dcc8dce4346834780d20068c035181ad00d8606a006c78243d0910924b0249a253c129c13a20cc29365075701e08270693d403302375d0dda86ee46ef21a340d200691034981a300d4606e206ef81b001b9c06c803510243d091093e249ec819ad0c6c85982063048942f4231fd17fe057442130103908fa0471092704894330a33fc0a7a849c270d05e84330a193017fc0601030104efc276893a30207210980ae886c646c7a1b210d1a069003488377c1b9c06ee276f066143462347d0d1a069003728375c0de20c7f465fa19f4335c1985274c868d06ef819ad121e86a0435121a400d260dce06ef031fd0cfa32fe1a7c243e0cd686930de5139409c62198508e20488469f21a810d1a069006ef81b001b9c066b429ea33fc63fc12252718849c024f01221106e8d3f468f069489c321a340d8c0dd702ba22db865fc12250d46490223641bba091285e84330a2fb90db48db7436ea1a340d200693069f035f80d8406c603748375c0d4a069203302243d0910924b0249a253c11ee053d4207219d009f804750ca30fff0923047cc26be076303c9128e8244a17a10cc284b2098304ca025568435021b021b810de0753075b01d940804132c0335a4d0417dc86da434681aa00d620dd70330219380ce40674098d2137026044b4c0cc086ee434883578133e897e025e825d80eb087554527013d40896046946ff237fd1bdc0def038981c58860414c00c684be20bd091e50cc3048942f42377d0de2868d034801ac41bae0db7033022fb917fc0602095521225086c086f075b01d880eca076804db8174c0eaa84f50225811a51bfc870146f701be81d1c0e77080305e68245219890b9a05d90955a10d40ea00eb603b281da0080412ec121f0c9e064f88ee82f4213a10d6886b54346834780dca0dd706db031fd0cc08bfe17dd0661433124b08259c868d037a817780bba12e00338219c4256a19ae09148e8e43a5237b81bec0dfe039581c280934844a05d7023390b2216260bd0866145ff01930256419ae0cc286c203630375c197e8660465782db80cd6857443260193455b417a11bbe86f1434681a400d8c0dd706db832fd240c19821bfc8478227f044a09350530031a032bc340c14c00c680c7f427421b950d1a1ad211dc121a0912928e4235811b0487418d40b30190a1d3c0ede03b981dd40ef40ef703b681dc5248c127408f9928e82f4219850d4686a5435321a340d20069303728375c1b6e06f223cf048942f42243d0910927d46eba1bb10dda868d068f01a400d4606da06ef81bd00d80124117dd05e84330a32fd0cc09244434681b681bbe124317dd05e842f5018c8245e090f4244248f4091285e84930a1a340d8406c606eb8492c197e84934306823dc91fc12250d6006b4091d21bb10dda86ee468f01a400d2206c30360037380d900c7f49258124d14be094e029ea13a1135e134208e20473020722ad8084c15d2244486322473047d2423064c0657866b890c811f4249c1039083415d20d18868d06eb8196465fc19851a7c86a0435121a340d20069306ef837381bbc489e0cc286a3435321a340d2606e506eb81bc818fe8cbf4330232b80ce419ae0bd08d3e48c8217a10d4491d0434982ff81bbc198209128661424e012740a7a85300335a1930894417a11a7c0d7e036101b181bae0cbf43302480d0d200db705f72180416dc15d209128661435281bc409268488424e011c408e6053d4207214c0084c066b42ba2193055b417a10cc2868c468fa1a490d1a0690034981b941bae06f1036e8198117dc8bfe0326031fd0c6819ae091486624395a1cb11bdc0def07070387c1d1c073a081f040180bcc8bae02eb01269210219c20bd08661469f21a810d44868d034801a4c0db40ddf06e70377817dc8c7f4330218d00c9819ae0d4086900d8105e94849231b88c2c17a50c1046c6187c061e0fdb0b370487a15d90d4286910d91060919ef05e9431c01659185c13ba0800863902cb21a19085c05c00ae106930d390d1f0357041ec207411cc249c2cdc2304917a0aed06900ddb0b37233506da17dd05a516bd10550831841990d32869c434681a4c0db40ddf0374108285f721a3436d431fd228e1bb60cb22fba1a3e06a00207223f848744609230012220c2c1a1a090c86900d410b3708c9046448bc86a082e4032fd133e8d5e434886ee86c7a1a4069b41a346ebc1a3435d4198918ec424e0c5a33de0d2006ae133d07014893a1be80bac0e77179f04ab119d0bcf42eb113682f4a18440c201a1a085011a20cc48e0e4385237b81bec0e3f039c81d280a968bcf45e721758876c122912bc10ec42a5a17580e468bcf46fb073c82baa37390d20363e085005de12bf0bee4313064384cfa190d0d5c86901b9d110e074721d291bdc0df606ff01c28864440a424d412691c1c870a46f7037d80e72074a05e721774338412290cc487080390839d80e9010cf424d22f3912bc0bbe02a5a33d833841894677c12290cc48dfe4380a37b80df40e0e0747039dc0934867045df0bce82baa26790d9286931abf040042f4a15400aa40fb745d702f3d215216261bde1cb208008545080321fc51f9c0e8e43a422eb81bdc06f906ff01c2c0df004694467a1295109e041d082b048a433124390179e8bce42eb043b009348e0e4385237b81bec0e3f03a50152d0d0a19c20914866245df025780ce0854b4747237b871fc436c2454438424542ef833841c000e100e760467a1269095c2f3a0e728e77439e237b80df40df6070701c040e46049a4467a12b42a5c39d80e901006179f0dee1c5f048a438001c202018233e0a0a8e36438e237b80df2071307170134c26f417a1216e90ba02b9a180c4cfc16d80b6a1a060aaa160a0bd08fff05f7230780ae685c402e90160c55b41225086c086e08c506614817841b4321c41e83964377d0d1a06ac099d04894330a19ad1bbe86f2434681a4c1b7e06a60315221fc249c36dd0d201bc60a94100642f223a391bdc1ce60cf018ba0bba0c6e0b2d068d0356099e82f4219850d18908620c705e84330a1a8d20aa868d03108188880a414c04e7440bc83c429b84afc4014244c10644cfc10241d9e41e209ac13420984267a1bde1cea0dec10560bd0866148392188820d890310cd705e84330a19010c8486210344066b82f4219850c4441160bd084b5025b04e6882c0103908a211920bd0866143462347d0d24868d034801a4c0dca06f1036e904a8244a40dc2070124e0bd086614351a1a950d4c868d034801a4c0dca0db70379040bc0cd686880818819090c642fba09a626fe0bbc126a08ca882f133f05de05d7049a8245212c00962126a1c1c126a091290350cc3045308c9043c08cb1006179d0669092704894330a1244335c1a200c4a190e1a1e06340c8505d302cf0bcf82ac0576868f06e686f70e0e85f7210390dba86930d25068d06eb8cbf8313058083a4040180e000708073b011a508d0848a45e722f3d095c04a309350dee0ded06e50c810519030f099f84ef84e683140149026ec1c2008d0845c0935049a422c84158296814e013dc13f62002198a081c8493468fa1a40352c1a280d1619c2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16317 20412 == neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16317 20412 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| pos 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 65, 87, 90, 113, 152, 168, 193, 207, 213, 248] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b32 b43 b45 b56 b76 b84 b96 b103 b106 b124
