import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 1105927) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91819355463811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 92919001391241) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 99516339658901)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233367) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280490633)) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 56627600613383)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 1384489))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128105521160329) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130303739125901)))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 91882494582086001678942224)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 105015642841239) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261)))) (.fork (.fork (leaf 136616439954784637960077444) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630151012359) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 44535120453701)))))) (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 1744981)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785941) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426781003847) (leaf 65426780905495)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 122610110881943) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 123709622493337) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717661)) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 57731139264549) (leaf 64328745918563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303))) (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148706731317236538923385004)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 141303419363561)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141303419363537) (leaf 132507057856721))) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 66528440279127)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528306077785)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 122) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4227377) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4342087) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4440531))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4440565)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263120072776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bc98659826cc1b26165304c98282c6b932b4904c049726130a3db09ce4c364c2ce61fd898e4c7ffc191a0b0e9f64c32345d931fff051f4db2674221e6d0bf98ab261b26178a9964c214c459308330f784f3262fe62cc986c985f4a699309b30b298282a7193161516904a3263ffe09ee9864c32b41806080306be85df442c12749852c8ed2648920ab295a4c2484192a095491a4c264c3f260d93042985b2c3f96366094a4c32347f11314986c985b2a42930cad1a708300c10060d7d0ef6836f42e3a0d63068c8241c6893092b0b8d491262f2608729c24c5e4c156528499a708246464a232909fc4c7ffc182209e69bc4cb984180628e104014ae261a26162c99c4c30442cd639890f9582f4419d60c709cc4c200418d631898495878ac2c813e898faa822d25d1309f104e88e2224d131eb5058a8295255130cad060189fc410053c89846a85cb47a620b2c9244c578c119938898bff87ffc7e122131047f4fc2642623b089784c235414d62d310f354ec263ffe1f7f11208f42246131f0d06a84f4263c561eab0ff58246c3cf616fb04838c40418220a6b0b35879ac12d60b2b0f95832ac2d560b6b06758576c2ff617b106388cbc4180608031b788f7c24fe309e306b182f1412fa0bbd0ef64f7c610020cad06a482c941ac60dbd0ef68357412ba0c210b204dbc612921e1304f28278c1ac532f18f868c3c4145a094906b1827942d8a0d509478c28e419f930f18400883c62c820cad06a485894164a092512b8830841b2a0a5d16b8c77b419fa20d092b8c32b42cba09e894b8c235419c2327106a482794138a175906b18784c3ff93271853282c941ac617bd0ef14d1c6195a0a5d0bca4e1c614961e6c9438c5fcc14160d930b298264c1366098104908aec63cd21fe899d8c23542bc61f4c9ed8c5ffc3ffe3e3104f88aac43efe08ff10d8c9ac418213eb185bd859042d560aaa9358c31ac5da233d09558c2354426216490f248304418d60a6b0f35824ac16560cab048382eec2bb60a7b188082cb42e5a09e51e98c578c6e412d318595832ac17760a7b046682cb262630b071880484c6191a26d09f18c5ffc3ffe31d118808f0c43efe08ff1118ccf4418213c3195a0824241822166b0f3587cac19560ceb053d8323473a137d18b55877ac12113bd198e88c40257a330a104004cf4618d6166b1ee8c24ac3e561e7b044d8b54273a30a7114e8c5a243e5931d191208241a43a30c6b0fb58f4425da3262118804db463e260ba29368c31c475a32ca106754ab46123a1de29968c32b410060cb50ffe8787414ba0a3c9c68c27941a9216c51ea0483463c3a1ffc9fa8c59c413261f9306c98214c2d16083306ba829343de12d519a708246443020d189ca8ca18418f529518582878845a220d549f28c31ac2cd63651849587cac3c56089b1928c200444a3091906748590258a30a9104d84d1463c4208d10f584e146115a2d1104aa878841642098104c987e4c14a60d9304298594c2d961fcb05258b5824b2308ad05e587f2c1b2608530b258212c3cda16bd0b0e4ea463e56172b0b204ca4611d217249148c32b42c320c21068e829743bd9389184928279251230a111848c33ac3e56166a9f88c7e2c3cd92f118bff8ac441b7217b90f674ac462ffe0be705dc8299a7a2338a10bd84b446115a16230bf98302c1b260c530bc582f2c1396366104918d582742308ad052a8595413ba172104908a48268230dc306298272a70230a110635829ac12560b2b0b7585fac171209089df0c5e4c3d952be184c1879b267c30d93065948f86106a0a55048585e4c3fe525e1869c822643eb129e18fdd8df04121121e1860885cb43cd60cab053d49b862e5a3ae1863d829ec3e560cab0675879ac494134e1865682f743fba1dec9470c9684195930e18456857741a0a0a550bf98302c1b260c530bc582f2c13962d619b308d5863e260bc30be18350c19061e6c90b0c358c7cc30dbd0ef64b98665420cac9b30c22b42c463c6105d18580c3c060dc29e30c5c4c12860bc29a30c2cac3df60cfc9c30c5ec450c31f2b06754c1861b7a0d629030c22b41616170b06c985e4c2fe61f8b052a88e8611ba3da18b6e879b25b430ae3058e821f24b432ea10ef68797412fa082305718358a5d430cad058e836f410460c1306b14ca862fba1ddd0ef64f28679821fb29650c7cac2cd60c109250c29c471430c8905084a286121230a18b20827ac3e56172a9790c364c3f6537218546823324e431e7b06bd824ac3e561fbb15e082cb25a43092104c04d4863ffa08030f0e821f2524309811890c79b442430a530b298292a5c43171905cc4d88658823c209310c24ac120d3a2186b48260254430cad0b9e87cf43ff93c21846a831ac1b760a1104c482332504316710bff87a7c14fe1ef097e0c79343e5937c1849585baa4f830801045085902578309eb05838ce024783094d06b14f7063e5a0c030401897063dc61e1306b14a7062fe61ff306c985e4c1616090b0f1a8275418fa39409960c5ca42f3122c18f958226a79830d930b394b30649821e349a60c360c3f5d24c185858e3061b2617f29460c3734139a090904a6826241ac60a1115808241a568322410b754cd061302165305294f5062dd609070484895063f9a0d629ca0c32f43ff929418bfd85aac12d60c109f20c59c4172e1f570f78499062ce20b670b7387bc264831e7b1120c24ac78830c6b06084b1061256090706b1491062ce208ad17c087bc42f7e1e7f0f364be06115a089f06cf879b277030c8d0f6685cb267030d6304a6824227b031671041f8287c3de125818b388787c2e7e1ef098c0c7ad43ca921818400878ac3cf61641065685ba418221ded04b585c742d5617fb06014920610020cad067482ba42c821ded1780c2aac2d560b7a9380c30443c562b018495831aa660315db1180c32ac3cd60c109680c214c106535018b3887ffc2e3e0dbf0f784c4062ffe1fff1e0087dfc11fe0aff0f8f82efc11260a9306b14f0062ffe0c930b4987a4c17fe099f0b3f87bfc1ac5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a55865987acc1b260c5304c985f4c1ba625949c2ac588c1a8a08b906948206419660ab306c985e4c1ae60bcb047987ee41746168304bc49656130239959a808a6562ea217490f584865610020ca10b204ba563c56172b0555824ac3e5616ab050382c1c16f637889a4ac9054109a168904c48a45414220c6b0b35824ac3e561e2b06758e7643f61231586568200c3ffa0b130f0e87d0c3bd929158fff828842d420ccf051f830543c1a0d83193c8b4444352345904aa823d42ce9241597f2824ac3c5627c116d28ce227fcb088504f74bf9618d6161b04cd85b6c19f609fb0443830443ffe0a210b5089f04199e0a3f0b9582aac3e5616ab0b4d82c1c16f62a6516d2827945aca0d631f9c824bc1a8a08b906948206419660ab306c985e4c1ae608f30fdc8360c12f12d658656823542f46091306928200c3ffa08990f0e831a410fa1f610fac4a9962c461fff06e287b141ac6092f05f1822e41a520819065987acc1b260c5305e58272c17461f130b41878342f852da584428a3226b4b0989040849696110a0b85121c4a696100208d5101285c443e2208910404830241bae15f10f4b8b414110a0a790438897e43ed608eb0675877a412560b2b0f9582a6c1ab6090704358786c1b36166b04ed831ec3bf6172d0f968909414ca0d1305128358c113208110f718338411b229d90634490962ff209e505098c0962bc60d629012c20044a8a3b451762859143c8a176f0442827942db609db049587cac3c560ceb13e0831c47d8b0dd10b204bb16568a16a113e0878ac2e56092b0f9587eec13f609eb0b9687cb45442354504848aa141292088505c28e6e2768b178d147c4ad166af2234499a2c262475092345954285994110a3f989aa2c27c442f12545846a85a145772172d0f9687e345f0a0bf104318bfe42db61edb04ed824ac16561f2b0f1582eec19d627c104668294414e12f8595428aee4158a172d0f9682624129a3a8513e0878ac2e56092b0f9585b6c13f60b0704f28a8841a260d629d42ca24473a12a8595dc85cb43e5a248513e08d216568227f89242c78ac2e56092b0f9585b6c13f609eb05838a88412121fcd04a48358c2bc609e49682c20042e221f1104488202418120dd70b4b85a1410e21f6b0475833ac12560b2b0f958241c12b60c7b0b9687cb45ef220058af185b8c2df12ff98b228791413c927f992e48ba2412112bf98b508f2a267f32bb90b968aae44b9216cf187c497e610021711058b826142d423ad105384bbe63ed60ceb049587cac120e0c7b0efd8f3e67b82172c967ccc6242db534f98b6d88ee42bb538f99bbc8588a51f32bb90f964c3e65dd21e4904a48a0625ef309cd06b14dde619661eb306c98314c179609cb1ebcc2e8c5af317130be14d5e65772172d0f96825343c9a3e7890bcc273457813e7994a08f0845442092b0b758a30254f317930be54c9e62c4637b91c1485f0c2e260ba305e587f2c1b2608530b458322c613137b98b658d2643d953bb98bff857ba57731fbb053d88ee612560cab0f15879ac4b7327c106084e6e6487229b985d88aae26373172d0fdd824ac2dd61feb06a482422757337c10fdd4aae61ace27c10f1585cac12561f2b0fdd827ac617128b98fae8300a61731fff119c827ba7e730cad0bde8778c3ffa0c03048e821743bd92339969c85cb27a7315dd0b0f4b4e62ede34389a9cc351411720d29040c832cc15660d930bc9836cc10e63a398b8c85e6254730b5515b48585413013c3985aa8b0e6142a1e6c9a1cc3734121124398bff87ffc7f3209450f8f85a7c133e1f9f04318318c2ece0c8d156c8304418d6092b0f158e76617a23ad894ecc32b4177a0c03068e823625db3092b1b6cc78ac75b126d99234878aa75b3164104004ab66100208d50608831ac14d6166b0f35825ac12560b2b0f95832ac2d561e2b0f558246c2f3616bb0f3d85bec100e0bbb0675829ec2ff61fb10f968ee04119a0b750b208b8641472093905be82084198617f49a2cc360c182a21a906e1835d410a230289fccc5ffc57321eff0ef38ee6652822a2095ccc7ffc43320aff12cc87f9a5b332301053d4d6665a02084a92ccc323475322b4117f44c6661b9a0d4890ccc9a641acd3e998f24824225d33092b1b4cc7fac1a912699954c8a0627533251917744aa66100209d105e88a282793309d104844b2662d5617fa9a4cc364c2f261f0b0f458c2663f6a1674904cc7c547e3320610b9a4bc66131616530b7949c66152a1e6c9d8cc364c13252b19865982acc1b26179306d9821cc5c4125198f248878272332cc906594a466195a0803060182df47cc12e1986568886410060cfd06ae82574184122198656895c418420b9516b8490661b060c1511d44a066403228c8980cc7c6414712019864689fa45fd3090906e68fea24fd316eb0ef5824ac2d560d6b0fb587eec3e0e1fb10b9687cb4139a0d510b268358a5dd32b4104844dba61326292914744eba6195a347119d485e5245d3236915b48a3a469d309811274c58542e420b549474c588c13261f9306c98214c2d961fcb18b44eda62e260ba295b4c248466d31f1506aa48da62c4617f306058364c18a60bcb04e58c5a61746171305e14f9a63d6a0b1513448e3241aa93a698f95835ea54d308031934c300c44d317bd05de8b1a61ac6097d0ef6491a612561fba9c34c2d041032384904a9481a62f9a3fa986088352418d6092b0ff54eea62fa61ef095d4c2d843de133a984ae8200a475316711f14886a463521ef10f0882c4412e931a985268caa24353168b0f458364c2f260bcb0f658c8a2555317131b684caa61b061f9106ba4f2a62c8a1e450fcf85d9c3c9e09851854c2794415316db1ee88276a5e531dfb1160824624e53086505e14eca669c230c89594c5bac13d6092b0f9585c6c2e560d7b1c94cd38464a1292986c987c4c2d960bc29f14c5f4c14660d930b2985b2c105632299c148d982445316cb0be14f0a62db60dbb0fdd8f22413c938298f8982a0c2f8530298b658272c1b260c5304c98302c6b91) (ReplayFast.packedGroup 6 0x2c231111c338410213c238b0a82d525847081114118300c70471e591ee14a08e195a1fff042e877b4123a09ef044287b442c4a297119d8827927b870cad15448300c53b217bd16344a70e6d86243c98e1c7c1c2d561dea9f61c22e41a5225d49b61c9f043c56172b049587cac3f560c6b0b6d827ec13d60b0704848c4043ffa08110fff8235419c217bd0bac8358c164a3d4384f78221413c935438ba08300470062a83121e89f045e020cad0fff823544f821e2b069585cac147e092b059587cac3f560c6b0fbd827ec3f360d3b0b1d82c1c3eaa3101040187ff45cc21e1d0ef68597410220ce1196887964117e1e391aea87abc3e7228709541c7ffc147e2e0313e0878ac2e56092b0f9582fac2c36099b0b6d833ec13f6169b05838c404692a1ffd05d8836c4197a2fd5153282e2413ca1ee31f01cb5941ac52e03976c8200418d609fb05088bf542c820cbd0b9587ff43e5631309c01c22b4195a1fff063e8eef41a122fed17be8dfb458ba238d049787abc3ec21ec505be823f43bda08bf05de8cbf45a9a1e6d0bc58364c2fe6261c997ec32b43ffe1efd068e8cb541b3609ef059582214144a1edb04f24bdf62ce208ad065687ffc196609b306c98594c2fa616730bc58282c3de2247d0ef682fb43cda0d691a3e822fc11fa1eaf0f9c87f1415c21fd89a3ecd7545d91247d8fff82df41afa1eaf045f87ce43cd21ee10fe287f62777b1fff10ae832cc156609b306c985e4c2ca617d306d9859cc2f160d4b04398282c77ba092f06a2822e41a523b3d06bd82dec3e5616ab04f582c1c15560909188089f046fba2e889d9ec59c4115a0cad0fff888f43cda0bed0b5e877b42f320a5906be85c6416c208bf0f3487b843fb21fc50f78488f6153a0d69121e887744f81243d91208c0f2707b1ebd041282e8a607b16eb048389fe4620237dd8b328221457313bdd8456832b419322fed058c88d743bda0bed0f36835a475b221dd8fff834ac2e5608ab059587cac19560d1b05ad827ac2cb60909043c828fc152a35d50fce822fc2c8608fd04f7857a4110a162505fc48d763ffe0b7d06be87abc117e1f390f3487b8417b1215d845687ffc68ba2fed11c6879b42f160d930bf98f87458bb1f3915d84d1763ffe210d06b487abc3efa08fd045f828fc2d2a330d06c98352c17961f9d0400859042c46172b0f9582c1c1ac60b631f4ec790c17452e9d845687ffc705a3bed05a285a443e9209b10f698274c1ba60d930bc98314c13260d730bc5823cc3d660c0b1bf6824bc743a2c1d11e6826042e822fed11c6879b4421a3e1d8f57823f4117e261d9aea828fa743b1fff0b5a82ed4117e2a39051f4b076483a23cd04c049076115a174117f68bdb43cda08a91d2a4bfb67d6208009bf6c22e41a5208189df6c2004115a1fff171a88fd44d9a092f139689ab472da17411b76879b47d622f6c9b76c22a4103217e90bd285a9415821eb10f698274c1b26179306b9823cc3f72178304bc4bdb610020cad054e877b4177a31890400827ec3ffa31011d4882c1a72db08ad06568aeb43cda0a9d11e6826043f26085304198d4042f1209090b75827ac3bd6092b0f9585aac13f60d7b0f83877b462020bbd0ffe4aeb6115208190fd285a94130617c30b6587b2c1b26179304c9823cc130209910bbc49ab6100208ad0fff898b4665a1e6d0454820643e721eaf047e822fc147e16410f5a85d045169272d8b388212c669a2ccc9996c59c4115a172b055587cac2d5609eb05bd82424471a17890f368d6643de1262d8fff884343d5e08fd045f8d0b4671a0a3e9a16c7ffc751a0a3e9c16c7ffc1a120ac9171a824bc3ec223f518fa8ebd4489a0a3e99e6c2e74178523cd8f9482644103217a50b52826c43da609d310e6c364c2f260d7304798e9524d9b0cb30f598a9541b260c5304c88cd52599b178b04258292c1b2608530b2987b4c10660a531a80826042e92099104d84cd3670ea08530ba488b225a9b0cad0fff82a741ad2210d0ef685fa43d5e0bbd04948cb5413360d9b049582cac120e15fb18808e352489b1fff10c68300454aa238d199a87fa43e721eaf047e822fc671b1eb51c7a48e36195a1fff05f6822a43bda081905be87ce43d5d218d86568dfd4751a1ded05f68b832751b1fff19868364c132617d304c08d404132220d50ba487ad4136208bf06e9823f418a61eaf0f5988432661b1fff065985fcc421a1eaf047e822fc3d6a310d8b8a83552421b1f3904b487fa25c1b08ad0fff8a2d43cda1eb50bc58292c117e0d930b29823f419660a530f57826043e721f29040c4dfd63ffe0a9d06be8a2d43d6a08be91fac7ffc2d6a0bb5045f828fc71ea20d5117a4c7d65dea3101157a8241a5deb3af5107a89dd410053af58f3d8abd6125632f586358204245eb28b504c085c54132638c106aa4e3d656d217f3111a8302a41eb1fff051f8cdd43ffa27758bfd85aac12d6081099bac22b4195a0cbd0f0e877b4153a0a5d1b5a8300454aa3bb50bd287e9470ea1e6d04c1822a4142a17c3163ac58743d9617930f254e1d62f16084b06c98214c3da608330f5885d446a013bb58456897543fd208a90560879b42f16084b06c98214c3da608330f5885d246a0136b58fff8a2d43d6a08bf046a8204418d6092b061d824ec3eaa0cb4945ac22b441aa098104c98294c1b2616530bf98292c78713335845687ffc1ad21e690f3687abc2f1608fd06c9822fc2fe635d4971ac22e41a5222d5040c832cc3d66223586c98314c2fa60dd31cca490d62c821e2b049582eac3d41203586a28b7527fab09e10fec4bf563ffe1e610fb0824bc1a8a08b9069489d2410312dd58694829626bab1eb515b449756103208ad065982acc1b2617930bc58792c3cda0983050a8587265ab1ec50b6c48b561a8a08b906948d55269ab1e2105908260271ab2919146ac7df41ac530d586c2886c241ab09910b0a82d542fe60c0b06c98314c66ab17d306e98d4045aab174904d84d55610320cb305598364c2f26099306b9823cc130209911d2ac7ee43cf1))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x373b86298374a4e773d3b0495831ac3eb616db121d4f4ee3ffe1e2b109d8279413b61f2b044d8b8ea4277383b0fff8b8ee64a209ee9b1dc57ec17f617fb0595832ac2d5608db0aed825ac487737db04f24e0ee3e36089b059587cac11b6166b1bedc2f143d1217e09dedc292c4e5a165305298d3527bb70d190b8d87c6c1136092b059587cac3c560a9b06cd877ec2ffa1f7d044c895ac19b122db85f0886543c56172b049587cac133609fb0b4d8c1ac19b12f5b8f958226c6f3609189dadc35642ffa379b179448d6e7b36215b10ca834641232315b04958de6a62b7161b05344856e195a08d51f8d4b96e10d6166b194d4996e2c46178b04258364c10a609330fd9820cc17661fcb0f548d40417460b610f5e8f06a6f3708010656878ac3cf616410b74877b27b370cad046a85c6c3e36089b049582cac3e561e7b057d877ec4635269b8662836a4793609e4994dc235445370ce10bf04f26e2db609db049587cac3c56089b10ca83462413717a5052c4fc6e3c560aab049585aac19f609fb05bd88c6e10fa1ded04be85ff26a37178b04258292c1b2608530b2987ecc2fe60bb30529859543e2a098106b08f06e14b20c590b9c85c6248371fc10b204e06e11721729040c4c06e2f1633eb06c987b4a5fd71fff0f37858145bd53beb8b908b48257d736c904564cfae4e5a1f490b48826c25bd71fff12e5879ba4bd71fff174e879ba53d70cad046a830ec12761e7b0faa87cd4132a1dec9575c9f042d0a0a1117448ad042cd609090f958314419d60a709075c279459a627aa97b5c5d843fa9376b96a9826024ed71f2b04f54edae164a0d1304848eae42e593d6b8b428e6e25ad71eb50f4a4d5ae13a20d4892b5c5bac3fd63c6a94b5c5bac2d0e2dcb04844f9ae10a61f929735c5ffc13260b0b0fa5826043cfa1f150b9a4f1ae10021f61048485904145a083106a44c1ae2ffa1f7d044c4feae1a922fab84008deae1062164093d5c35ec2c0e2e6105114ceae13a235ca91d5caa6418e13dab8f95827ac793135ab9e55820024b57099b06cd824ac16561e2b04758b2aa5d5737d10f834daae18e2164905e88aaae57a209089955c7cac160e0d629e55c5b442c812cab93e0829c2695716230fff82c342d861e430bdb827bc3f720ba3044285f4416c6174506b1835e4120e0c91049587dac10e1292b84568351411720d291bf68d4e4563209b306b087b542ca62fcb0505879b42e2a31809c15c7ca42c2a0b409815c2424405709d106384ff2e7632098097e5c5e2c14960d930b2985fcc14a631810f8a826025b970a2d05894d72e145a0d4892e5c7ffc5d3a17b70f648be4c2d6a0bb5045f828fc78a637ed04978b54c743a17f30ff98302c1b261793062985f4c1ae6178b05e5858ac12a608f30f258272c60e621f30f578ec2c3cc22da51bc5824ac6c963f8a9725ce2441211364b840087ffc1aca31010afe8341c160e0b2b0f9587e6c2e5609ef069c87ba42c813f8b95c58d22c5b15378b8400878ac2dd6248a95c5c7ffc2db609e50512827ba5b1708010532827142cb20d63068382c1c16561f2b0fcd85cac147216410b3485d042fd21f2904c04d22e7fe616229245c24242c8217890ba08d40413021f290b0a85e4416813b0b9df98f02c4f823a530b118ebcc14ca09c51129824ac2f36090706b182f8c3efa0d3905d1859a43fd21fa513f94f02e2c46172b0f9582c1c62023af304e28358c7fe70be305d18dfce3e2627f38b4185f0a77e736f30495831ac2fc227c10b9582aac3e5616ab058382dec69a521f38f9c820643e5228709b79c79ec120e34d29d79cf9cc59e60d9b0595829ac2fc12cf38fff85b64125208190bf487ce42d4a16690f578894c125616eb0bcd879ec1212178904928d4041a72238d199a826042f223a549f39c7ffc4f821e2b0b95824ac3e56099b0b6d827ac2d360ad9048482264124a3d429839c59c4195a1fff068487d843d8a1ef1145989f043c56172b0555824ac3e5616ab0b0d8266c2db609fb0b4d82c1c16f631011a6985b6415b20c69044c834742ffa0c391ea14a2ce115a16230fff8e94c70662833063e85bf4471a1e6d108687abc3efa17e10635829ac12560b2b04838366c1ac616d905b1824a4174608190bf482b34184a1fa505ce8204a706732530f3d4a0ce5fa617fb0b55825ac2fc12fd38fff8a94c69a617fd04f78221475a6092b054d85f8414d61e6b0595832ac1b3615db056c82794144a08989d69c32b42c36099b0b6c8347418d12cd38f958276a69a708ad06568588c197a0bbd0bde877b41ac60a9d05f1879b4174608a9050a82e0c2c392d5384568264c14a60d930b2985fcc14963e5385aa83554142a17150f364e94e62022a5384838c94e12562253863585f8278a70cb304d98364c2ca6099305058e87260a7080106448fb142f612f939aa18e28c5b263101058387cac2e5627c118e84b64e692a20131df18ea4c13f617fb049585aac3c56096b1349c9f0452913a93865687ffc54c608030ffe832f43c3a0a3f0ef682a742cba3ec3049787b142f7a2e1313e082ec43c56172b049587cac2c36099b0b6d833ec2d360b071f01827925c270a110635829ac12560b2b054d85e6c120e1e1b06cd82bec1ac60c6916b28978240271e7b17f6824ac11420c6b14a44ef8e70c62941065687ffc54c60a110635829ac12560b2b04838366c190e2ce304978c9a475c70cad042e82bf43bda0d1d196a4b38e195a16230fff8351411720d291bf6832cc15660d930bc98264c1796087304c08358414b20cbd0f5e8300c1746085d05f1828fc3bda0d6315328f28c55a12a638fff8bf543ec2092f1bf687af41b0638f89c31c7ffc4f820bb106d8878ac2e560a3f049587cac17d616db04fd8221c160e2a6504f28244c1ac60b631e5182e247e722fd50497832f46fda1de304418e3e27947084d06c1830543eea32789c51c23545386243d13e0878ac1a56172b0555824ac16561f2b0b5587eac18d6099b0fad85b6c1b7609fb04438206c13d60b0705bd824246202) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173d0fbf85ed43d263241181b492be11aa09e3043e4a2be3bfa3a2e9857c2ed4182120af9ce785cb27e5f0b1516888f95c1aaa0d431b748d352665f23e1041a87c547f961e0a9a97c22b43cda1ea90bc58364c1265212f8fff8249c2e4e34e10bda8c902745f17e104008f0bc445f08e90b204f0be11aa0899067087ffc11b20cc504e2829943cde2cc706b14df3e191a0c7093e7c7a0c2c393bcf903382002579f15e314e74cf3e1b26179304c987fcc6b9f34d519b48db1a739f0b2d14e7c5c34119931cf9a6a83552439f1fff058582e2c1a9617350fce8350c2d9932cf8f5a85cd2459f161916508226a599f0c830be14d33e2f1a1f8d05964e33e2ffe17b5049f4c33e195a0929060c8c4dc2e7a24b70efe8ad3e648234e099a7c7ecc2d960a5904d282f0a6a9f09930bc5826043c2a22b698a7c7ccc3ce60b690fec4b93e2ce216230f4682e3416ae0db70bea8782c771e090a9a27c59c42c461f8505228265c2f9e08b7062c87ecc10e63b8f86c985e4c13261ff31b634f63e115a1623049e82cf41a5e09af0b9c85f647d1f3ca10fcc4ba3e2ce2210f0f0882444102e08970b8b82c14182a1739115b85e2c1b261ed30fd982ac45e1f1ea5052c4dc3e2ce21fa104308309c168e1f47060a87ad42e720bd50fcc8342c2ca60a729087cd5dc59ee3ff70f5a85c54581e36e911b4826042c2a0a549607c22b42c46169d0f2185cd417462a790b854ffde115a09b70b1782abc2e720c15177b8dba446d209811a6a8364412aa0b410bce87a7473921e52977bc22b42c460b9d0b4e8790c3fb20ba3153c879ca59ef2d7704db858bc182a22b70bc587e2c14960d930bc98594c2fe61df3052987a5469aa095496bbc7ad478ed35778b3883694174a0aa50582834dc14b21fb306c982b4c2fa61e330668829243de13c7784568cedc564e26e712f3879b4142a1e831fdbc58742f86164b0b898364c576f0ccb05a14cede166e0d37060a85ce4456e178b0fc58364c2f2617f30f0587ccc3ce60a5505ea82da4146a1fd8915bc22b43cda2dd70f418b1d2496f080106568b4dc12561e2b0f55879ec50cd37378bc58312c1b260c530b4582a2c3f6a0974969bc235418d60cfb0bf082d643f7931378400832b42ffe31d70495878ac3d561e7b04838c4046fae1641181b87bfc3bda0a5d13d34c0de195a34e10bda87cf453ad37d78bff87ffc3efe34e1047f4cf5e3c4a0a431eebc31e42df12dd784568b79c3cd925d7842987f2a73af0dcd0b964a75e52821ffc98ebc5ffc3ffe1fab063587dac2c36171b0b6d87eec3ef609fb04438835c3dfe1f7f0f4985ed4544120d78bff87ffc672e09f1172b823fc69c20d7b0f9582c1c6202315712abc589413dd3957863888c242f61315793cb8279242af0da9194d4f95e59762f66972bc5ffc4f2e3c5704f285894182217b50af74f15e10023101068382c1c16561f2b04d585cac1af6164117d588a424f2f17e11dcbc235412b20ce099cbc5ffc3ffe2ba70eff8329c17ae168f0f4f8267c3dbe0a7f0b3f85bfc11fe26670684824fc3c1a2c969e4bc314414e12c97865685ffc15860c3d054e8217414ba3d170f0282c141ade15ef063b83144462f17d10bd84f45e2ffe2917063b83234722f22c705384a45e422e16b506084845e100217ff046a8ff9c2e822d670b2085afc1a56172b06da82cac3e560d3b0b1d87d543d9a1f349ff3c22b44dce25e70f36828542fc217ff0fb082cbc5bcf38290f418bb9a4bcf178b05258364c2ca617f305298db1a5dcf162312c88f5e24dcf16cb04e58364c18a6099306058db1a59cf0d2b0b9582cac3e560b5b15e087fe43ef20b8897b3c22b45a2226891b6382854624133678ffa820342e1a087496b3c7c543c420d550bf98302c1b260c530be98374c532a28209333c2004195a09090f75827ac16561f2b04d585cac1af628678ef68297440cf27a70b204fe9e3f960ba297d3c358c139a0b1293d3c308414623bb895d3c7ffc107a0bdd1a70825ec1af60b7b059587cac2d5609ab0fcd82d6c15b60c0704f585a6c160e0aab18808bfe47e4e09090bc687e34177e17b505964fc9e2fe227271b93c7d842fc127278f8c88c9c2fc12b279b7488da46d8d2327840087ffc3d1209890b20829a413ca33c70ffe88f1c2d6a17b50b218584c2efe0cff0b8f836fc147e0d630661828c416c63053061085edc1a2a0b0505868305446d20a5499e3c27f4182123c78ffe85ed43c723ec706b185c943bc608f9051887fe27d8f1fff0f12827ba6d8f09811a6a8f08a758f1f61056c4ab1e13f63f3b0efd48b1e191217e09e63c30c41a912cc7853c8c51c69c21e7b04bd835ec16f6092b059587cac2d560c6b0fad85b6c103609eb055582794432a37db1e3585f82628f1e05040087ffc11aa22070bdb85a844e0e235b1cc3827942db61edb04ed8576c12560b2b0f95832ac3c56086b06758226c3cd61641048c87f042fc217b1064483382730f0cad1c1d834641232171d1d43824ac18d62fba9d43c20043c5616eb0ff5859046c761fc10bfe8784c1a9209090f4482a242fc230910bd849c1e640e0ba905de834647936171b044d8279412561f2b0f62878ac2dd61feb0efd824242ffa35ab0f0983522640f33bb06564881e195a1fff173d82884432a2d530f15834ac11560aab049582cac195616ab0b8d87d6c2db609fb05ad8596c16f609e5043c8f3ec65f61ded04be85ff41ab21e191240827ba65f70ba905de88b6a79f71671045687ffc46b60bc505f68342477b620d504f7879b41302171506aa85fcc11860d9305fc85fe416a617d30b3482d44138216e10f784b9ee3ffe3bbb1bdd827bc7ca2347b04f285b6c6ca209da9a3dc2004707609190674859043c56092b17ddc7d6c6fb537bb85d482ef47bb53bbb865688d6c677730bb04f28baec12fa1ded0f3d824ac18d6171b068c825642fc12ebb9a5d8346411361f2b0b35877ec2ffa17590bf04b2ee162a29509a5dced6c1ab2092b04fd85ff2617716db04ed8fcee12562f5a979dc364c7751) (ReplayFast.packedGroup 6 0x454104c05378611a20980baf0c22b43fd217e9045c826a4142a081d041a5278618d6166b04b5824ac3e5616ab0f3d8241c2c0e17fb1bc455b862ce2162322b087a34131a0b8d0b7385ed42f725d6106db82c14dac217f30ff98302c14160d930bc98314c2ca6099305858242c1ba609b31a6a830444d621f4f25b0826042c2a0dd504a08790410326b618bd2826c296c31f15049a94d8611821f410ff485e943d615d619ed88ba22dac36e813b408b54c3e4222310fa7515862ce208ad244091a04c58248a10fd38fcbcc2822f1105339d684dd02768104c982e4c3f260a5316a98dba41b26179304298594c3c421ed3049987ecc2da6083305d98292c3de21f4906b382b442c4a0ab1064885a443e12170905848259c665e0a150f3687aa4517e1e431e0d87c4c6b5e16670441836a4198a09f92ed0c279412b60b2b0f6d5d6862ce217f30ff98302c1b26179306298264c2fa60db30699821cc1ba634d50f7887d241ace09b10b1282a442d221f090b8482c2412ce332f050a87aa4783616670662827942db609db049587cac3c561e7b044d8e4a2914351210bf98282c1b26165304c9826cc1b9a0c8d04e88df3c3ed60ceb049587cac120e09db063d834b41ace1625349082ce4562216b904dc8efac3cce1667040c82ca450e16921b4008279411863024a890c2004195a6fc117888299c1b9a09d11be787dac15d6092b0655878ac2e7616bb0f3d85bec193634e1048c83464b0421ded0b8e859047a7e08e904108bd7ab0430cad0bae82d7466cd702186c987c2aa0430dcd06468274418e239510b965bf06100216710456877a456d224e904c08264c3f260a531b748364c10a616530b2187ecc10660bb3052587bc41ace16250f688df3c3ed66801049585ae41372091b06ad85cec2d761667040287d1416c23c1b0b94879b4153a15e904108373466cd62c18bda85ee444622e893fc098504f6822b6912748c3bc1302099305c98dba41b2617930b6582b2c3eea08ad23a0879b41686171333a0c7a0c2f8547418b8a8b8faf68308ad0bf98282c1b26165304c985e2c13660dcd1df596504166e1f3910868a1c48a8308190654879b2b28308d504928304414d6256f0f35585062ce23f2f0f908b54ccd0217f30ff98302c14160d930bc98314c2ca60ad30be9834cc12160dd304d987bc43e921eb104d882b44152216910f8482c24158208350ff485fa4142a4041845c826a2ff031671049b8fcbcfb0217f306058364c18a609930be98374c69aa73818f7887d243d2209b0a1c0c331413c97d818b389ba04ed02099305c987e4c5aa60d930bc98214c3c421ed30b69820cc3de21f49056887a4415616e818b0a82c8416a976819a6a8cda41301668195b48db1a8d030d0505828bc44850217b51558888c4126d628191208db6285030d67053387e9c3da237cf3a40c7dac15d6092b0655878ac3cf60c9b1c9452206197a63010f3282494164a162506b39bc06195a17b50608831ac12d6092b0b5585bec2ff60c030ffe8217419f96301930f9380416722b110b5c826e41a0a3bff0f338599c557e41010fd38df3c3ed6092b0ff58c66282031f211e3f8b54c543e2870a700c22b42c4626ff053383414557e3bff11748590c1ace68011be7893fc3f4e16bd045c87c8478fe2d530bf98a87c1b2630ef125f5a0063ed60ceb049587cac3fd60c5b06ad8276c2ff238d1043c4effe115a1623055e87d8c3e2617c30b658272c1b260c5304c985e2c18163beb1886879b24dff2ebf064c88efc49fe0b0506b387e9c3da237ce927fc588c557e37cf0fd38b5fc3ec61f130be18272c4dce0c530f8a8788418160d5496bfc22b42c4617ff1e3f85fcc3fe60c0b06c985e4c18a60bcb0ba58272c174633bf04de4f1fe48fe1f150f108355248ff08ad0b1189b9c6d8e1f9316a98214c16421fcb145f82e8c677f1fed16bc48efe3ed60aeb0495832ac3cf60c9b1a708346412320ba91bcd4bafe50be26df1b1f8cafc557f0c3106b34cafe1ace1f6917ef4f2fe2fe60d930bc5892fe179638bf9f4e879b2517f08ad0b11826044bce2b270fc9879b410a61e431fd34ccfe2e2a1f1515374f4fe3ed60ceb049587cac3cf61dfb1a7085ff2427f0b1516888b8fe182a0a549b1fc200413fa243f0b20878ac1256171b048c87da41acd243f8474824642e36092b054d85e6c60312fdf840088f7c2c820d2b069c82cac3f3523df869c85e6c3f36085b049582cac3e56171b0695825ec1b562291192849b7e71be34e104bd82dec165616ab040d82aac49bf245f04004e37e56be092b1e2f4c37e195a0c130f2e833f25ebf0cad1337833f43cba336695afc32b42e361f5b0b6d827ec1a32091904f285ff41aba0d6704008920419d217a90b2082f141a5617a31a304f17e10021e2b0ff58917e1b9a37ab06a44a17e1002349f1ccf824ac3c561feb0f3d8d38418061dfb0f958226c123216410fe08c662733f08d506dd87eec13f61ffd06018d38417ba097b059587bec19fa17a30fe6882ba693f3f1f0495827ec180634e106e688c7a7e3f08010f1582a6c2f361f191117828e2663f318904fd48c7e3cf60d7b049587cac2db61fbb04fd82c1c13ca0b2d0ffe8578c51a9261f8bda85ee4583d2a1f860082ca46d8e34c9040c4b07e4bde0c110635879ac12d6092b065585aac120e15db053d85fec13ca1ffd0fbe8358c2bc635ef86e682cb24bdf356f1eb7889042df60c110f35825ac195616ab053d85fec3ffa0cfd0f0985e8c2e5a170d17844e3be6dd2236918e74c3be2f160a4b06c98594c2fe60a5304c08ada43e2a31cf049b4f5be195a085d14eb4d5be52820c0292b7c2cac19560bbb0aed829ec7cdf09e505968af3c2e59266f86098cd9a74df17ff19374a9be4bce1e6c9937c7bfc15860cad17d7824ac3c561eab0f3d877b414ba165d1de74bebe195a171b0fbd858642cba0c3c99d7c2714653523af86b18f50416252daf9d578ad3a6b5f16230be185b2c3d960d930bc982f2c14560ce305d149abe3e2622289d57c32b43ffe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3d068e827e485115ac98400823541a0e0b070b8382cac3e560cab069d85cac3c7674c98b2087d542f8208b4a264c32b411aa08cd0f2887dd42dc617bd060187ff410ba7b49051e830541a3a327933a4c27e41b060c4ebda4c86545e0234e0b5a4c5ffc3dfe0be70b5f85f34160a414930c882354c09269492aa4c24ac3fd60c3b049d96526eba20d48b4a4c31ac3f760811059685c349f1141498bff82ce43cca2f110f5c82ae4165e0daf3838857bcf092092b0fdd82cb4109a1f75060a9bac464f20981143887a0c58ba6d7104aa511262f161e6cbc24c7fac798d58498400878ac3fd6164106e083522c09308010b968c6e43f760dc118c453e2611aa1fab0b6d836ec19c209e52dc4c271411996b898f5a8b54c6b9e0b053ac458e263c56092b04fd8a8845d296d898f8282a142f5d75898b3885fcc18160d93062985f4c1ba67380a4c4c588cad122d7f0f8987d8c2f857e8984e589b9c18a60c0106059da02ad1308ad0b1185af43d7a3c7f1e5f88da2951336f10b9682cb43dc629cea144d15c42f5d7c898bff912243dfe1de70f4985ed42f723b98a244d89c4140a1f65067285994b2126509398495c24eee24d090f828eee42f6a0d66ab84c5ffcd61217b5063b822142bdd6b098fd392c26110a0d66b984c5ffcfa120be704da82b9afa1317ff0bda836d42d7d4d098bff8299c2f6a1eceb284c5ffc14fe17b50b73564261b9a16710b1185ffcaee257f104c682e3414fe1f230b7385cfc3d6a66f1390451826182a0b9106c1825d2d413168b19e787a2ae4131f4f210494dc41b6d42098bff87c845aa666810bf98302c14160d9306298594c11a60b0b0bc587d2c1ba609b331f092d842bc20935059a85c543cf957f1a678967c4dbe243f10f8294fc41acd4bf186c98320c4d5d53f18bff99bc42bdd43f185338fea418620a4eb6f8c2004eee20ae706088fea418d6083118c4567c6bde21de929b89cdc4fde217370b8287cdafde32d9922b857bc62ffe58f104c2831dc3f4e66f1b578904c42e1a251918dc5abc618220c6b04b5824ac2d561e7b048385fec69c24f70a678d83c4d1e258f104c2826dc3d6a213eac78d4dc4126d68f18ef494dc4136e1eb53588583c6dee20aef0b828906414dd6f718f5a8fcba9ee338d504015ddc63d6a4510abb8dcf442dce637135b88359ab6e331490be95adc62e0a241904b35cdc63f4e53718b4289692c6e30d670b82830c49ae20966b6b8ccf84d7614d7186a487fac12561fbb22b8c3054f2e30d8305968213464f1497186c8879d2e2e308d50fdd831ec14f6092b0f95832ac1876093b047d82fec3eaa32d0bd38c24cc196609a90bf4529c63e0a0d66b938c7eecb9620a7ab138c5ffc8ba24f3105f382b9c3d2617cd04da9eac43cca16b905dc91ec4125650b0b838c22b413260a5306c98594c19660a4b10868e06c3cd957b186b185df4475d47b18fdd98ec42e595bb18bc9877cad76308ad04c985e2c4e320980b1d8c23541ace0c3106a48206c18360a1b059587cac19560a3b058d85d6c16761f55045a83654132a1ef50af482012dd630d9106b082ca470d156b19df5826042c2a0954bd58d12c42c4a0d66b558c7d54956308b506ca85902a5630cad040187ff43c3a24aeae58c24ac19561e7b048382fec765164b19d3482c1a896308d52858824acd16316db06dd87eec7cdd50b18f1587fac1ace080132e885902de6308fd055a53cc6d0621e930bda85ee41b9a4631329890cc42c4a0aeeb998c2bbc2e1a0c3118dc50cc6da62092b0fdd954c2da631feb06a485c344a3155318b8685cb2ca6359412098514c6100208d50b20878ac12561fab0b6d90e0419c141318608879ac5e120cab0bd1829ecde021ee30596518c61002324106089cf4418d6096b135885924125616ab0f1587aac3fd6091b0b7d8241c2ff620f11864560c61b063278b418c5ffc2d7e0db50be69ff442dca3bd0bfe8c2354a32273d10f5c96f44afa3092b0fd5831ac19c21fe0ade8c5ffc3fd6485106a45cf4611aa0c111034831ac4a32092b061d824eceba31f5504fa822d2cba31fd106a4517462ffe0c350f5a9944414fe0be733688359462020d07058382cac3e56081b0b958937acda37cd121a851b461a3209190bd489202d5a309070583824ac3e56171b0b958c942f9a317ff06e69cd44a9a2451131a8553462ffe2f110646831dc7e5e0c153ba8835bcc32258510fd5831ac2db609e506628ca6aeea30d8305c88c9e47ea20a4d1a6a8a08479920b54b9a8c5ffc160a63518646831da86a3579106e69d542baa30cad048e878743bc57551b828946448aa1655198678e9ba8aa317ff2fc8831dc8a221ecf34288da6412561fab063585c6c2db61fbb04f2834b42bc617ff06a485f8410360c1b1dcb82cac3e5616190f9d8341c107609bb06b1857bc19d208c31a388cd9ab0a3092b3d885a1462ffe48518618857bae0a317ff0f328bc448a220c772fc8dde4412561f6b10155de463fd6356aabc8c5ffc87221e6517889144418ee202b0fb583734c72309d1174c50e461b9a17ff20c894644d4221f2b0b95833ac1136202b063b914443d9e32510af7546462ffe61918b12857ba83230cad0bff922442c920b2506b18241c1a0e0b07049582cac3e561fab063587dac2e361ebb045d835ec40560c77228887b3c1a3209192c108ca6c17521deca448c5ffcf622092b0fd5831ac3ed6171b0b6d8279440560c7722889d4443d9d7b118f1587fac7f556b11845682c545a2230e11f3482854fa230a531b748594c1a863870ba88c9e5c1a31551198ab83462ca231e932b70514462ce21f2104828b54ccd0217f30ff98302c14160d930bc98314c2ca617d306998242c1ba609b32bf087bc2d42309db063d827942bc60d2cb108c32ac17f542118400832b412da171d0b2085ff411d21fc1067e82c941a9158118400832b43f9a09491ea08279413c617fd06ae888bc19f94fe184008f2ac18e157e18fa487ac413620a910b4887c241612098105609d782c7c308ad162e884343e72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46f984568588c6dd2382905d185f8c3c865f38b17cdade419661eb306c98314c13960c151c148255471f21e8335d8563e6191a0c16b47cca654e70148f9be749f222e1f317050bb7543e612127ce90608503e618ce1ecd0b96821ec14f60b2b0655821ac3cd67b79846a8888ab6f32e6118645ade6115a381b0ff4879b41ad265d904c05f5e6115a17f305058364c2ca609930bc5826cc77d65e58acbcc7fa415821eb138bcc5d243e921ef0b0bcc79b4112a7e79860a82552bcf31f45042c5b9e6115a172106b082ca412aa0819044a832cc15661e6d06c985e4c2d7a160b04a98242c3c96161d0baa82d0414ea1fd4a23cc5e2c14960d930b29832cc14a63beb04c082ca410317fb98f5a9156414421f211df58264c14a60d930b2985fcc2d960a4b21dc832341b6e48b8a1dcd66e4f97209170efb8343c151e0c670f1b97ae4110a16f6acdcc295c183e0b5f0b6f8239c2d6e5eb93f5cc221411dd5eb9a81096ae4125616eb048489b8451823ae10f9656ae611aa1fab063587dac3f760a111ce883382f97317ff245c9b2e614fe16e714d2836daa973172d04e685cb43e5a164d32ac8a302917308ad060a829542e2a1e6d0b948b75abe7367410f365bce62ce208ad0bff87ffcbdb27c39061782ddc2e8e092f0b3382cbc3e5e162f06e485ee43d261eb516a9999642fe60c0b05058364c18a616530b9982c2c2f160dd304d998f8488b277710ba487ac413621751062487e2413020d410bf485da42f3a423984ce85cd2f87317ff0fff822e48ab20a2706ab8283c2cbe09bf0f9f8247c117e0abf057385afc1b9217b90f4992b6416ca0a6529ac9576414de0ac50b629fa642dd61deb049585aac19f609fb0f839ba641ac61e1333f455766e0b21622b2ecc22b413260a531b748364c2ca60cb305258e06c3fd27ed985ce879b2bdb31fff336c822e48ab27309045f59b662ffe1fff04978599c2f6a0b2ea56cc5ffc3ffe5cd9061782ddc2e8e7a58ae6cc5ffc3ffe08b922ac8289c1aae0a0f0b2f826fc123e08bf055f82b9c2d7e5f5930cc826dabeb30aef3c2c9cd64155e0a2504f285b6c12560a9b0bcd87c64a1317359b83894e62a6b3178904f89e8649e617d598b9687cb4139a1e4d0b269fa64cab331c306b151566115a1eb516a9999642fe60a0b06c98594c2f1609b32f2cce06c3fd208190f3682ca4744166599aea8d3a28cb3174310755e966125e1667059787cbc2c5e1eb516a991164eee26681362cc5d2418160c5306e992a62c8b308e30be15116683320d36bc2cc588c15de170505379c16670aa1e23214c581666a7216bd14955fe6653a20870afccc5e2413e27c88a7ccc26042c2a0d610594820641566179304a982d0415225698a9ccc3054dd62098114388b17412aa0cb30f5982a541b260c5335d88272c2e522de6a4ccdd4643de251998fa48b142c3330c8d101250666191a29a4bf4cc7cfc123e0908b74cca8849d330cad046a8d482ad331671328c9c1c4c6325a998f7885d2495331eb104d885d44c5330d9104c050a66115a37ed1c2a832cc3d6638f90b898364c18a609830bc58272c3cda1e4305e154266144a09e5051c87ba4c3515f198ffe8217418054f1984f285b6c3db6092b059585bac190e090904a68778ae63308331f3598c662fa6083306c98214c1966084b31f05d4662e921f510f58594663da60dd306c98314c1326178b0f5998f82a2330dbd2ea88300a823308110644827e2bc3308d50635833ec13f608110ffe87d8410f97a19be749d062b4330cad046a8b6829433601904005c8662ffe31010f4982c1c17ce0c770f9585cac4f817419bff4940641292162506b389f04191a1e2b123485cb2a0330dcd200c5806615421640a00cd8e4478517fe9b7f4858943e6d6fe98f9b83734cfd20c31174c59fa611aa68b0a3f4c28143eca0ce50b3298ba43d6a7de9043b9d7a43f4d7de9844282e142d0a09851cdc5d7a62ffe69e9063b85a84110a0b851eb55a7a6edd241e9044285a14176233f8a0f4c24dc194221950f15824acacd176e98ef482b0cd6220dcd2974822142e0a17370618935c2a5d33d6b0f9b58ba6136e088514dc5f3a62ffe1e3135c4996a4e3520a050fb28599490d20abf057385afc1b9a60e8a874c5e4c13a560e984009d9a42e820ca105e083704b092174f06a4824ac10360c1b063582cac3e560811052d85d6c3cc20aef0b3885c1414de087906028590c6dd2098104c88e0ac3ca6095306c985e4c2fa609d30f7887d2413617669a554959a6100208d505d587eac18d6099b0fad827ec10220ce10b2087a842e560aab050c82a143e5616ab04018300c160e0b7b1c11521a62ffe17cd20349b8a43dfd4069afd49cea4c0915fa98400823541b8217c106a48206c14360b2b0655828ec16763e88b9d4c200411aa1641069585cac16561f2b040d834ec2c765948b2d4c5ffc62021e930f7f85afc2f9a5ac8b8d4dad241b9a41a8b0d4cb3e4100141a9a754879942f720bb9265453aa6e2526e293d5455aa610f21df8b354c5d543fa946a9be88822b2f5535ca905739caa49553092b2c245caa618d61fbb040882cb4e6624f88ae54d2ca489524ca9b254824ac175609a0b254de1241acd44a9b0249c2a4165a1fbb2454c24ace05170a9846a9552411aa1fab063585b6c13f6081104f2833842eb215e32d6487ff42efa0d62a594dc9c42e5a4329059658ca616f630c8a194c2354e052092b0b6d836ec579e09e4aa94c23542db60dbb04fd82794119a09e306015c4a614ca0b250b129b8a41ace0b0527145b8a6c0520abea714c2bbc10025ac906b19c0a412560bab0fdd827ec140e0b2d0f718300cf6921ea10be0950a46f1257c8aa14c235412f60d7b059587cac1a76163b1f445c0a6100208d52de4580a6195a1f3d045e8a884156a09fb0495824eaaf930801046a9cf2412565bc98f15830ec127674c8b9e4c32b411aa1fab0635835ac3cb60dbb0fdd87dec13f60811059683384109a5ac906b1859342dc617bd0f289132418061ffd0fba877a410ba) (ReplayFast.packedGroup 6 0x6a35053b93f542e5d6a358456930d49faa0817059b983542e7216dd30ea8c53a986b08ad0be7878bc179e2e8f0b6e879b43f16084b0bc98214c3e661e7305d982da416320838a7eac22b42c464dd50b018240c3fae0d3f05d7830542e72314f0bc982e4c3d16098106c8825d29bab16710456907543ee208f10b2b8225c2e72314f174785b74c3ab17931f8850756115a7cd5041f832bc2e72314f0bc982e4c11161e8b0fc5826043f6a1e6d0f0a836443d060974be6ac22b4c1aa16dd0f3685e2c14960d930b298794c14a609811a6a85854a1ab0d9105a058356deaa2cf70f0f87ad4689d6f558b9f87ad45c9d775585d38219c16ce1f670b738579c2fce0987067382b9c2cce1fa70f5a82c14182a08ad0ba08308414424a550494878643e360b2b04ad827e419224e550f3685fb42d52376aa72ac5e2c10960d93042987b4c106609b10ba48990294ab08ad3c2a85b743cda178b05258d46c1b2616530f5287b4c14a64455b14c826c2f0ab25e7115b56156be320cacb42ac25341b8a5118b82ac7b341afa29eab02ac32b42cba0d5d040157e562e5a1f2d04e688f02ef2b0cad0b0d8796c19f216f90f8e821a2d72b1fab06358888ae72b0cad0b7582a6c2f360c5b06ad879ec120e09090f8c858e43bf21ded0fbe821e41ac60ac50fc1836f49e314195845685f4c10660d930429832cc3f26084b0ff48e06cba295a9585958256ad52b1671364a9c25419660d9304c985f4cd1f20980b64ac2ca410320cb306c985f4c892b51993c4ac59c43de21749244ac3644136170958b38822b43fd2381b32ec826041ad20ac114ca879b43d62084b0fa48cb22b62b08ad0f698374c1b260c5304c985e2c3d665e58ae8ace8843cd96d158b38822b4e84a0c35310a82a042d021e11048887dc411e216d70feb85ac43da60dd305e98364c18a616530bc587acc18160dcb0ff48e06c3cda0b9d2942588562ce208ad3bb28779417ca17e50b3685fbc3cbe08df0aef85c042f5a09550bf987fcc10160c0b05058364c2f26085306298594c2fa6173306d9859cc3e960bcb04398242c13e60dd304e5826cc3fd20819377285a643d320a990b8c87f5413b261e50f7887d24a18961e58b1185d2418ca17631db45bb962ce217ff21729839416c209990f7885d24a9ca1eb10b3e87e24109250e4a172c59c42c461ebd06cc82e8ce70254e58b388588c2e920c250f58831943f121fe32872c5f642ed160e5842c87f543d4a09a504d8829d42f8577658b38822b4964a66650be4820a43dee160f058087eb410320cb3055987acc13660d930bc98314c2ca617d30af9821cc1ba60a0b3b3287bc4ea321e9506aa8255419aa0ad50fcc5d99616c21f4505cc599962ce208ad0b1194a94c8ca586506b082ca410320ab30bc9821cc3f320b990f1e87e14810964658b118368c2f7e4084ac32c59c42c466ba50fc28227cfaf27e7927d287fa470366ca4a7d2c32cc15660d930bc99aec410e616bd19605ae96115a16232042878f42d5a45a5365287fa419660d9304c985f4cb44a0980a2d2dca941b2609930be982604fd4a51a586e98314c18167e78bf52c59c4532a1ef105b087d143e9208590f58821cc15821793055987fa2e54b17f33f3c54a962ce208ad0b1182914167a4084b652c59c4115a16230bce87b0488f209810f368be0413260b930fc9878f4167a0d930bc98214c3da61fb30ef9820cc3d2a75190f7882d84bcf14b2584568588c14da16030f01857fcb84a552506c985b2c1b85552584c982604984a1fe91bf68b1742cd20b6f05d7877bc2e0a08fd0512834e42f36092b0b6d833ec13f652b104f2568962ce216c10f6087fa43d660c5306e98a654db895c25859482064984b34110f595d096115a162332e2831b414da16030f0182a8c2d461fd70f5f87ad4ef8a24e9150f8ec642fe577c58b389d7141aaa17f306058282c1b260c530b298264c2fa60dd304d9965e413016dc58f7887d243d6175c58f8a957164dce0dc2b2e2d2514ed8a41c504d98594c141661c50f5a9f512c38b0c0f3ca250716115a1fe9040c87f2416524f44bb62c59c4115a1de505f285f942fde1e5f052f825543d6a17f30ff98302c1b261793062985f4c1616090b06e9983143de20b610fa483754a18b1f0904d8583162ce217490f5887e2418920934a7a2c22b42c4679450f5a91564127a0d3d2ea287b041302099306c985fccfa8b0c1505aa575161aaa17f306c98264c161609810460834d2f28b1e1f065f85cfcf87149458b38822b4150216810f08824442dae09570b5887ad43da60dd306c98314c2f161eb3060587fa470360d550bce879b2f88b16710bff9021417421fa105788261c148e0dc7065382404c10a1f213e4297e12c08b0b1506aa501161876093b1f4457e16115a6a852ac285e2c3f16084b06c985e4c10a60cb30bf985b2c3be61fcb0ff49a414173a6d85860a825545ad60b54aac2c22b43cda76852f4285fcc14160d930b2982f2c1366690505ce87fa2bd0b08ad294283674fcf1768584568272c18a61eb306059e7e43fd16a8584568b444e90a6178a942da41417960d9326fc5f2162d7a17291c0d8ed243f3174858bc58212c1b2608530fd985b2c3f963661046287af410b16085a0cc87e1a810b08ad3fdc9f5e4e20a66050600858542e420b2904aa8206419661eb306c98314c2be60bcb04e59bac4aa0a45050646836daaa0b08ad270291416dcf279058f4a964161b3a69058b118aaa4178571058bc5911e41b260921065987fa43d827e78a702c5ffc121e0d5f365c598162ce216230bff907e4131a0d8d04878357c14fe16e720cc836dc3e427004a602c7b342e5a1fbb053d824ac19561e7b048382fecb6f17005a6fc8364c13260d8b04c096fe497f209cb0629830543d6609551c0d9aec2b7f308d1064a82bd297f30c1504aa9aec4152a16bd0b9487a0c7f6e0dc2a6fcc22b41966381b0ff4879b4f3f3179d3f3c567e68d5236610b5e8231419061f130671507e6c5f23beb2f7cc264c3f260d93042985b2c3f96))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9f0f4f8367c173e0b670f0f85ed43d261eb537c6826042c2a649d0fae8237418061e6d04fd877ec2f16092b0f958364c3c561e7b044d8794c432a0b4116a882644150a1faeb24ec2d5487da1ff2bc4ec59c4115a162339b696c743f0a0a45044f8367c3c3e0c590f5a87ecc689e0d930b6e8237488915b1d84568588cc9da691d059e87a8cf23a1fb304398364c2f2609930be98274cf12a0980bc8ec31642d4a1f98b48ec59c4115a162338f685854afda461d0f4682e343cfe6f550fea85b74ba59461dae26940743d7e1eb53c0e922543da609d305e98364c2f26165306d9821cc1b963c1b04d29b3b2f03b1749043285e94d9da3be12b7a54076115a3da11aa78364c3da61fb3244a87a94413557ed8b3882374deaa55ed06c985f4c3de21749244a8274c87db179304a994352bbdb09eb15a087cac2e562194aaf6c22b42fe616cb04aa83674669e49ed8fd282f0ae3db08ad04c08264c3f260a5306c98214c2ca61fb30b2585b2c17661fcb05258f06c134a0c1536769b8d43cda08dd37aa91be2d9db08ad0b118580c3c0609c2b276c22b42c461f452bb68296418b21739059e85c641b660bb306c98214c3da61f9325b655db63f66087306c985e4c132609d325b6d46641301736d8b38822b42c4671ad04b8835c43e9277ad3f36834f42d5a0cbf22d687ad41b26099304c085854a332772d05ea5f9b6115a162329368580c12061ead22d68364c132609810b0a83504ac5a5198a936c59c4115a744d04c08264c17261f9306c985e4c10a61ed30b65830ac8b5a0acb0fe5826c42dba0c1d0f848dba45af259f905a15deb6115a0dad05d682ab411ba45ad06c98264c179609810b0a946641ba60bd306298594c18160dcb2c82825528b5b1ed3049994664136216910f545c6b6805a16710b1190ab43f0a0a45044f8367c3c3e1eb537c6826041a8216a917c085e2c1b261ed30fd99e332855b08ad0b1195cb41a7a1ea3065f87ad4d15a0d930f058305417a968ad8b388264c2fa609810f78858541a82174905ea826c4ee5b50e9048555cb62ce208ad0b11934b43d1a0b8d0f3f85cfcdeaa1eb50b6e85f54ba5b1e6d15648782a9a5b167104568588cb85a16030f018240c3d5a7a2d06c98264c2fa609810f78858541a82174904d8958b613a617930f45825d2f45b1ed3049985a2c2d9609c30432826c41a8246090f54570b6115a744d04c08264c3f260a5306c98214c2ca616cb0fe58292c3cda16dd237c500b6115a0dad05d691b343c3e173f2c6682374d39a09810b0a8350412aa0d9d22e68364c2fa60bcb12c09a4142e920dcb04d88594c17a545cd8f6985b2c4e5209b0b4e6c264c3f260a5306c98214c2ca616cb0fe58292c8df14ecd84568db1c1aaa0d9d1b7451b362ce216230f5a9dd343f0a0a45046e9be346d8e09810ff98302c1a8217930629821cc1ba678cdb5b082162b19b16710bf98302c1b260c5304c985f4c1ba609810f78835045aa9774d8b3882374df1a6f551b63826042fe60c0b06a08364c18a617d306e99fe32ba9b16230ba787d3c3f1e164f068b82b3c139e1eb537c6826041ac216153926823742e2a7e891b6395a2447c217f306c982f2cd20a1e4305d185d8cc8b1724d84569d13494aa16bd3e26c79b4b89b178b06c9931363ca650d4ba26c59c4115a0d410b549e1363cda178b04258364c10a61ed3041994664ff1b09b10ba487bc2df1b08ad05298b54c2ca608dd0b6e8e1c2f71b15dd2dc6c22e4da296b8d8400877a417ba0803063e9ecd412560c6b05f58586c2e3609190f0c8288412520a692b0691a34991a5a8d048085d04feea1641167387984b91a3d8f05829a9d28d1b1fc7042f9b6d2b51b1671264698a34d11a0ba11b8758a362ce217a12e8697236160a0817290653236115a1de505f285f9414be1eb5166085952d11b608d058287edcc61a1fa6b046dcc34ae1a1e611673886542cce670d0fd355c367b1e4634b386c2d9c2dce15e70bf382b9c3d6a65f4b986c5b5c174e630db69a886543cc22ce6ae86c59c4115a560d3b068784412221f71047885b5c3fae1717040b85ac4182a1ed306c985e2c3cda16dd115b5d836cc1a520cab06d00341aed660d8b389efd4b9ea17cf0f178599c981a0bcea906c59c4116e09b7059b87e9c1b6e4c0d860a87ad413c208110f78879842fa60d930bf98782c2caa163505ea50036115a1fc904148219c2eee08110b9c879847d1e1dd8bdfad73d43d6a6df522fa8798410220b670b738579c2fce65f4b6fac26bc175e08af0b57997d6182a4a54a2fac5ce413c256f50bc985b4c13a60ad10f5885ac43d4a0a590fd98364c13266298ab7ac59c42c460b930fe9821cc121609810fcc85854148a08350f4687bc2b9eb0ae7060a820443cc268f50bc982e4c12a650d504c05a3d62ce20cd304e9877842e921f890f585fdd610021671068082c042e821641167387984acea1f410660939d4b2ea1e1f0b9f82abc136e0ae10b9c87bc42fa60d930f6987ecc5e1e1eb0acbac59c43d6a1ee10b70822bc2d5e1ef1060a85f4c71821654a73ac2f3c3dc2162eab3acf63cd4ea62750b979c9d42c5d6a75853b826dce4eb0c150f5a88262c4eb08ad365a991d42f261fd30fc5891043d5a5074b23ac7fcce0ea0aaf060a87ad43e2a1654b83ac5ce4af695075845687f4c3f1625810f3687ad43e2a0a151f8c55ed613a61e730b8587f6415821ec10f5887a9414b21fb306c985f4c659e2580b6dac7adc145e0ce70ffb858fc143e16570fef832bc432a0b050b9c8b39c3cc278b50f709b2d47b0217d30fe9830cc1b261793062987b4c3f661e730bd98f06c3fb21ea5056087ac2d96b29950ba485d443da60a4906c9878caf16b4fd504f08f6042fa61fd306198364c2f260c530f6987ecc2da617b31e0d82b443d4a1eb0bd9ac20043c561eab062d8356c3ff208790b209dd54432a0c20b69ac22b46e1e463506d282a949c6a4c35052c87ecc18e60d93042985e2c12961e6d050a9b8d62dba27cea71ac588c154616a30feb8d5da8c6b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46a30f5a8315410aa1ebf34b19f58c2bba09cf054282dbcf68643c2beb1c5774139e40dd26b1c88c4432a172b055587cac2d565963858398ca2d2c74da33b31830042bba774304e782dbc81ba64dd2a518200aecc717ff21d182dbcb0c617d30fe98364c2f2616cb0465859f42bba5f4336768273c3d620ca50fd290374cf4650c304015618e8b4609b10b3885774139e40dd326e8200c197a6c2327d1c2604532a1e910f7859e8e3fa608330bc98214c3ce61f9304c082b043e821fd8a1d1c2e4412ea09b132d185a2a9b4715dd04e787c143bdd65a396649168ee2f21670bcd1c364412ea1e8b0bc98274ca332167106c8826c412ea1749179d85a2aed470d8531c48865461a946a38aee8273cbe867bc305b782a1481ba64dd0401832f418fa40a3060082c84a94744a310ca888c28947172b055587cac2d560b0705bd9df0c61926582a051d1f0cba461ed306e98364c18a609930605888c4432a172b055587cac2d560b0705bd8c324dc861ebeae91c20043d620b513611826042e8216c10fa0859041a56172b045582aac16561f2b065585aac3fb61ebb0f7d82c1c19760b7b18648e3543d7e3ae9186f8cd9c199a173505858e304dc856c238b3887e4c10a608331118886542e560aab0f9585aac160e0b7b18649df0c2e5e658328a18a654575177c3934d85ef412260d62a3e1c288444617bc3bba190f0ce18634d504c98364c2d164608a1e1c20042ce21ed304e982f4c1b2617930b29877bc132617d30b39823cc1b961f0504c08270c81ba17410652826943f4a080306bc825e418fa1691049487bc42c821e2b0b9582aac12561f2b0b5585c6c160e0b7b0f0c8e3546192166905d78ff543d7d70c385c8826c2a18708fd05d75830e132617d32ca182602be8716710ba487d24ca85774385909ed0aae8740dd040185df442917b4384c89b50c13a60bd30bc98594c11e60dcb06bc8269413856d438b38826c4a332174932a1c21943de25b7136765650e2ce2299504d885a443de1514384c99990c1b2609a50b659b3b2dc8709811a6a87c54182a1654b321c264c3f260d930429824cc3f660bb30f548f06ac4875c433a2187d3c98855c438fff836fc988755bd237c5d10eab7a5843237c8789c9f0616e6ac21c5ffc14fe46f8a421c304418d61e6b0495832ac120e0a7b1880952e29f071e930bda91e0c12fe46f8a3c1d6e0c3eae46f8adc1dd60c870646f904878357cdac2173ea1c1c32b42dda1eed0b9e8b6bcc9b975838f8285bbc8df1658384568588c2ffe1fff2bde9fc0c127a0d3d0f518268c3e4e16ff04ff85dfc2bce0cbf069787a4c2f6a17b90f5a98a0c9cfa7b8d056758a0e2ce20b6106b08260413260b930fc98364c2f2608530f6985c2c10661ef10ba487ac418921f89059a5fc0e2ce208ad0b1185ffc3ffe53fd050182a8c2d4609a7061b82e3c2f3e0bdf06bf857fc3d5a0bad0491877fc19fe17e70f5f85cbc3d2617b50bdc87ad4d9ba1f5d0aee97534e57a0b6106b08260413260b930fc98294c1b26179304298594c3da61fb30b65820cc17660a4b367687bc4194a09a50fd2821942f121eb105a887e243bde1f053cee90374197a0803063e8c53c2e320baf0bcc87da416fa0a2504948786468927394a9fec5ffc3ffe68fd0b5a87ad4144e09bf045f8787c2e7e162f057385afc2f721e933a7e9fbf49cfa5b8d2ea65fbf6115a16d5056a835841302099305c987e4c6dd20d930bc98214c2fe616cb0615877cc3f9609552cfc836743d2974fd8aee956f4ba9a72bd052583584668168fd8b389f5f42bba55bd1788975342f16084b0525996f41b2608530b299e1f43da6083305298260412c20d610f2085f3cff197d7d8bff87ffc4bce767d0b6385c7c3d3e0b9f05b385f3c3c3e17b50f4985ee4df1a098106b0939f4b71a164ea73ec77a4cb79767d8b389c1f43bd22f1132de9e1f4a8fa17f306058364c18a609930be98374c130251990f209fe32a8fb08ad05aa93b345871787d8b9f878bcdf1a0d6104c05c1f62ce216232ea69bce4131a0b8d0bb887c8c8412173eabdec59c4115a1e11048885b5c3fae09570b5887ad43da60dd306c98314c2f160c0b1f29956f6474208acb2dedcaf42e5e17cf0697878bc2c5e1eb537c6826042c2a56bd324e822b42dba08dd3e2655af62ce208ad06a09b8f4dd0216dd046e9e132e57b08ad0b119e2743c7a0cbd0f5e85af4ffba17ff0fff9dcf4134e0c3705c782f7c3bfe0cff0bf387afc3d2617b50f5a9b3743eba64dcbb9ec5ffc3ffe603d249e85b1c172e15f70ff785c7c193e1e9f05cf82d9c3c3e17b50f499be3413020aa90fd782a14c9ba7b491118524f6907a1615371e9ba0411ba623d0b739d132dc7b16710b1187fcc1816179306298242c1ba651992c6687a34171a0dd4b11ec5ffc3ffe1f5d046e9d1343c4e1f5704878357c1b7e0a7f328487a4cc9b9483d84568260493ba3120b01ec5ffc3ffe77dcbfeec5ffc3ffe639d36ee9df762d6a1eb50513826fc117e0d57055f82b9c141e165f0b5f87a4cc9ba5dddbda48ad3adbbb60dd04c08294c2ca60a4b2b6e9e776115a71dd0f369277611ba42dcb8eec5ffc3ffe09a7061b82e3c17be1dff067f87a4c8db956dd8bf39be3415cd46dd845685ffc85ba1f5d046e879b43bfe17b5326e50b76d9ba6f8d0b9f8a2fad9bb08ad0b118580c3c0655c4b26ec300c13f617fb049585aac3c56096b286ec8654182160dd8b0a91d7281bb09fb0efd97d7612561f2b0f15879ec1136219516a851d762ce208ad0b1191574a0ba1e8d05c6837543c16090b06c985e4c2f161ff30f3682374dd01455d84568588c2ffe1fff05018580c3c060d0304d3830dc171e0bdf0aff877fc19fe17e72ae287a4c2f6a1f5d0601827ec3bf6092b0f95878ac3cf6089b10ca8b544150a0b6f06a28264412f20b4105798314c1aa5505d84568588c989a0d930bc582f2c3cda0ba3046e8790c564d479d8bff8361c2f6a0aa6b5cec2004195a0c29051487862c73b08ad0bff87ffc2d8e0b970afb87fbc2e3e) (ReplayFast.packedGroup 6 0xc0336459ab2c3dc6092b0f2d836ec19f608cd043e836242d12171d04fc52f2e195a08d529c58300c10066c8b065e831f411fa177d3d2592b2cd596092b0f2d836ec3f760cfb0b9682cb4b432170d042687b8c119a087d060a8c9e41b1216890b8e99d22d5971e7b262552b2eb71a0bcf0f9c99464a29664cb3ea59bd2cc63245a33525826c2c997178b0fc58292c1b2617930b29832cc2fe61df30529884343d2a56b0b7a5df52cc7c2631904c0832cc156645a30b0a8364c2f2609b10b058242c3c8266a8bea5c22b413261f9306c98214c196616cb0fe58843410324d130f36830742f85514b962e879a419660d930be9836cc2ce645a3058c87ac43e820bd8bd25dd62c2bba744ab525c59c4109a1f09059687bc43f761789049589c849897090718645d12e3f1e084f0b9c956f42f161f8b04258292c8fc60d930bc98214c2ca61ed30f39820cc14a645a304d898a64e7660ac10fa0996cc3e4a1fd8a9c5c235413f6092b0f15830ec12761f5532c55d62e2bba0a66aac5d6e342ccd658ba558820028b1708010b388588c11aa1e8d04c682e341ae21771069187c8c2dce40f3061a87b34b1e644f30fa79982c1932488b3645827ec12561e2b061d824ecd5616c8b86568300c100617bd05de85df41afa0d633258877b29117450b230596fcc180216af328c8b1743e721e69065982acc1b26179306d9859cc3ea6090b058c85d84ea160c7d0eec82f64114a1f410f585d42e3ffa0cbd060a87f528a1708d504fd877ec2ff6092b0f9585aac1876093b0bd5825ac18221f55045a836543d41660badc6878ba8c170c9920f996fcc2d5e65190f9c9402c18fa680b06c98234c15a60db30b3987784163217d9045282b443d61680b8ba9832cc3c1645f2a805c32b411aa1ffd0f0e85ef453d6092b06dd87eec2e5a0b2d0b86997cab7e70cad046a823f43ffa71710f0e85ef42e5a0b2d14f585c3412560dbb32f9d7864119945f38456884343e721e6d040c82874103a0ca917b5507ce115a17ff0bc587e2c149625e706c985e4c2ca60cb30bf98782c16961df3052995ac413021e950fca82ab42f3a09bd0bf4825043fa944f3a06e97774a1e558f38fae857743e9e40dd2879d9374ef660802a079c5cfc3d6a6f8d273994ff413020c990b0a975cc3eba15dd2ade87d3c2f1664dd06c9832f43c1609d4aeb9c22b42ffe7e891ae787fcc1816179306298242c2e960dd306ea827543c8209bd04d887fb410ca17c2a739c22b43e2a68733f448d73c841217f3060587d3c1b260c53206e82c2c2f160dd314e0878d4126a0a150fa0879b43d62169d13945a1ce3eba15dd2ade87d3c3f1640dd0bc98200c2e160c7d0f1a5dececd261ecd393885df4432a0b2d0b9587b8c655573b38bc58212c1b2608530f69820cc8b465942a6d9c7ffc1b7e301b2ade596ce3ffe725333a982884b6a64233065088654c9ba40dd0f15834ac2e560aab065e8200c12560b2b0f9585aac18fa0c6b0b6d836ec3f760cfb056d87f6c3df609eb058382dec619238d51d748c37c9a66177f04938335c1b7e1e6f0f57956f4160a16dd05869df0c3f167f0323f1824bc2f260c010ba882b043e821739132d879cc104a1fd8a699c23548a6609f12544594ce160a57bca299c32b412120811068487d843d12651304c49686413ca0ccd0f0987cb42f8a0cfd06b185c943eea16f5060682a7412da605505b19ae3284671671068b82b3c3e9e094706279a74c19320b050586956f42f16084b05258364c10a616530f69820cc14a645a304d89174c97a60909068487bc4532a6298a5e9c5bac13d61deb049587cac2d5609fb06bd87c1c619253fd0ba08af428ba716710bc49d84c3de169d38fc79184c160a0b0d2ade85e2c10960a4b23f18364c10a616530f69825cc3de608330fe58294c8b464d130408859c43ec268d30f7894664149e09810ba0914c457a258d38b1282422d1a716710bff85e2410921f890484831942dd60cb904959cd4c13f66912b3a9d024c84a64b532da9db624af260c4ea5a9d104c182173538b3882c1411ba0b0d2ade85e2c3f16084b05258364c2f2608530b2987b4c3e661e73041982ecc14a645a3058c8d3543d627a5304c0946643de208493bf15e94e2e820ac1229885f1410717253865685cf4c9ba16cea129c59c4c0a60ba10fd08251c164e0a01326e832f42dba08dd2ade8d4bc2f162f21062c5814edf266793068b9de4c152d6f938567825bcef270a85111855e4e2e0a0a4eb3c9c59c4bc260b050b6e82374ab7a0b0d0bc58212c14960d9304298594c3da609330fd9820cc17660a532f499fa4c78360b6106b087bc4532a0980bf49dd1343d515e93865e8d5badd270a530b298292cab795693858291a4acd2732412ba151a4e2ce216dd046e956f4161a178b042591f8c1b2608530fd9820cc17667093060085d446a5e1ef1326e82d84197a3c1ab849d960c64826d892ba15024e2ce216230f4682e342f7e1fbf0fa7859bc150a64dd19e8956f4197a0a110bc5879841b261e0b0fea821542fa94d1395548588aea271f4f2fb1836daca27080104c4859044db20b2cb489c31f41005491384568588c18da0ca331f15044e8c122f1927095784eab7a21211a6a5384e1b060d78bb09c2d84ac271f490f489c84a8c270cad0635825ac125616ab30095c84e149a09b104448274c2f261632ae09c35cc16e60d93042987b4c10665fe2a209c32b418d6096b1358824ac2d561f8f3009c79ec120e17fb153457f8e8b4609b0b7f1ccc04144a09e4bbf1c2da4107157e38f098d882cfc70a851a6051f8e2f16084b06c98214c3da6083322d187ac2c7c708ad0b1185ffc3ffe0a6d05018580c3c060903068182a8c2d4616a704d3830dc171e179f05ef835fc2bfe1ead05d685c8c3bfe0cff0bf387a4c1b9217b90bda9438c1a7d52e38b38823443ea21ef10be9820cc1b2608530f6987e4c88a944e384e985e4c3d1558e38b968a3043e5948e3869085884130150e3b7b1829dcbec615dd04e757d8e2d4225c8b7b1c78c4160a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab9060a82cbcf20e0daeb683c5ee42d7209b90b338799c182a7907a0ca955aab20f17ff0fff823fc2f7209e6a883c5ffc133e17b90bb35f81e2ffe1e8f0bdc8319a9c0f17ff06c385ee4154d66078b3883054cad60a4d062697cac3d06745b06c985f4c1796649b0f785b01e3f762d993a03c24ac3c562194b203c22b4ddf60a950b6091f8c3cda0a153dfd87b4c17a60d930b2982f2c1b964d1333a055fee2ffe179739bd8267af7f71eb122d185f4c1b261e833a2d54fee2ce245a314109adec13615dfb8f698374c17a60d9306298594c2f160bcb06058372c9a2609550be182f0c142a0b3304d994eeaddf751a5237d9168c2fa60d93395251bee532a5cfabd7dc32ccf4e208b90ff452bee2d821ec10f5885e948b4639190ff4573ee2ce209b10f5885b04182a09550bf98364c2fa65b7ab47dc59c4ab7a178b04258292c1b2608530b2987b4c10660a5322d1826c488aa29952dbdc7bc4d6f70b090b849584ae6f708ad0b119c9ec2c061e03055182eb4be86657b0fae98f8acaf70dc30b658272c1b960d9306298594c132617d30af98302c17a61eb1333d9d9eeed76345104c0599ee94f66cdd04c087ad42c2a77eaa53dc5b04fcf1727bb71d85914128a1ec7058f82fc43fe2176717fc85b6c3db615db049582cac19561e2b0b75879ec1b360bfb35dd8793c2bba7bbb14ec9a0acfd3257eb26cd5eeeeb71a1fceaddddf6ec9b756bbb90ca882a2977740dd36dd5ceeec7c240baa9ddc22b42c4676eb0f365f6ee192a0c151c285b6eebbba4d62a6ddc22b4a97609810b0a8e144112a56bb06c985f4c2f160bcb0f369344ced760bd30b298372ce97576bba4cc859c2ad771671045687b4c2d9651993a8c87bc410660a3304298594c1096082b0f369344ce9772ccf1b30552ee132646a925f888d22f1771ed306e9994641b260c530b9987acc817717690bf45fcee115a1ed3065985fcc2d9609552c9d98f8486761fd3051985e4c2ca61df304159e412867708ad22d1826c41a8217e90bce87a542ed20bf30b29822cab27708ad05c98dba42f260d9d0ef987a5282770981340d828549bd56e3b840087dd4a5b60c6106c38789c1b0208110635879ac12d6092b065585aac2fb6173b0b5d879ec2df60907053d85fecf3b60c152bed9536c9b365bab051382134ffb71ecd059657f6e2e1a1f2d0b96859345ef157db845683054cad6084d062682cb4be561ecd055687a0c144e745b0f5a8b54cfd121f1506c98e3bc5af22bb6bcedc7d74ab7a6acb23098200c3f1647e305138eba4cb060c7d1c6a85e4c16a21eb50b6087d0461be170b0b9a8333466cd52dba2c59cfacb6b640db3a6d5736e115a0add04ee879b2e9b755bd2a6dc5e2c10960a4b06c98214c2ca61ed304198294c8b464454a06dc59c4ab7a178b042591f8c1b2608530ba887b4c10667380adadd216c1802167104569296c3d6a2d533f44926243e2a35cf0bf98302c1b260c530be985e2c17960dd322d19a414136229950f5887bc415821f41058487c24665e0a150f368790c2d3a21cea52dc3054c4b5725b8fdd97d7418f5625bb2b582934189a5f2b0f419b26ce8b71ed30bf985b2c12aa17c30b609a16e10ca1eb0a42dd366c182a686b2dd583134f7360d930b659706c1b22098133cdc7e4c4bae46f8bdcdc22b42c4609930be987c2c1796098122d187ed417460d912d0d5366e3d6a2d531ae7826042fe60c0b06c98314c2fa60dd3224a5466e4bce17f306058282c3ce2174906c98314c2ca658cd0b9982c2c1ba609b30bf487ac4c7c21769062487e242e2a4238b64dc364c2fa60bcb12c09926e9a2629950be182f4c2ca60dcaa44dc5c34fab2509b8fdd829ec12560cab0b75879ac9e3709093b8dc7d841021571b8b38822b43d6a2d533f4499a04eee225e70bf98282c3ce20d930b29963342e660bcb04d985fa4d20a63e105ce85da2d23708ad0b119a1acb7560c4d340d83644b8360d930be987c2c179645a30fda82e8cb43709b13cd182f4c3d0616530f368372c3c866904ae0dc22b43da617f30b659173413620955043283674be71681b84568260413260b9326f58364c2f260aad0bf9877ccefd71e9504aa55fae3d6a2d530f5a99a04eee20c0b1b9d8a652e7d70c350f66974ac3eba716b29c59b7ae182a6aeaa6f5c22b42c4609930fc98294c6dd20d9304298594c12660cb30b6587f2c14964d130f3685f0cedd71e4305ce82e8c3fd217e90b4190102d5d772eb39959a1aae5d7776b21759e9acb9d542ebaac5933acb9d70b2d042696eaa99d70cad0fdd821ec12560b2b054d879ec120e0d9b3415878743ffa08fd0bbe822641ac609c514ec5ddae195a0c0136b590dac3cce08fd0ffe8787453d6092b0fdd9f5aa86d77a6b3eb5c2cb4109a656ab6b5c7ce4aad67d4b318c555ae3e72596ab2b5cc9e43d060a832f95565aeb44a287104aa525ae11aa4044b8b5d06aca7160a67060a9e9ac165a084d2735cc9e43d060a832f959a1acb7557a6b865687eec10f60a7b049582cac195616eb0f3d8241cd0560c870f35878743ffa177d06b19a154cb55686b845685e2c3f16084b06c985e4c10a617f30b65877cc3f96790504aa59eae2e5a1fbb24548b662b75775ab06c992eae132617d30f85826048b461fb506c8826c489c61e74bad5c5fccf3560954b2d5c24242f1250f8bcd5c22b464f21e830f36836746dd2629922e6506ae11aa727122798d3842e5a0b2d0f3d835ec2e1a084d049587cac3cb60dbb067d827ec160e0c15193c9e5c411060967285585e8c2efa08cd374c836242d120da904fc542ae1ac6272104a685e2491f15f2b84568588ce6561e6d054a825542fe6236906c98790c17960ba2b995c5e2c8fc60d930b6085fcc12a95d2b8b3892f2ce4e244f30b9682cb42e1a084d060a9e8acab7a178b04258292c1b2608530b2987b4c10660a5322d1826c41b224fa2bd15c2004f2e2327904b38220ce05609fb0efd824ac3e561e2b0f3d8226cd05617a90f0c8346417821640b415c32b4e0aa1decb815c32b411aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eaf0b9c904dc199e0a3f289bc5774161a4416a09bc8654eecd7e378fff9565c1a125a37331b82c142f6d66378fff97d8c1a0a0ccead1bc7ffc99ae17b72fb18333cfbae5de7051f87ffcce8e77d71df58264c3f260a5306c98214c2ca616cb0fe58292cb9b64fd737eb97f5e692a1e6eb7ebc5a1467114fd7860691be2efaf6bd7056285a1467120c0d0aee92b62d7af1fff0f3790f5c181a15dd1a4a50f5e2bba2deabeebc7ffc144208a113e08bfb43c56172b0455828fc12561f2b0655831ac2c361e5b067d827ec160e165b06019945c197a092f2d0c9831c117208110f3087a24191254170f37880d45faa50c70fd95335e3ffe1e313ecb8bb24f2ae0ccf058698d5c432a1e2b0b9582aac90ce092b0f9585aac117e09fb058382dec3d6a6517347e9901c9b6655bd22ab996cac6af1fff2ef3824bcce8e53fd3203936ccab7a569322abc7a9470e979578ef49455cbbce674705869b95aa2af0b0d2dcb82b149cae5397372bc5774de714e578400832b411aa68a7282b827ec2bf6092b0595830ec12761e7b04838321c3eaa5fe70be082044196a09890bbe835f41ac61ded06de87e0c3bc550578fff8300cd9166acb04958586c3cb60cfb2d0c9ee5c2e0a09eebdcbd831c82315b978fff879bc4bd6272d2e6d54e5e8c26771ab1cbc79ec120e6516becbc28845d921fff0f909065c199d55978fff9725c199e5f630bdb82c145d920b0d2f4b82884832f09ef0f82888c2bd2f66972ef399d1cfe061741314059a5e432a1e2b0b9582aac12561f2b0b55827ec160e0b7b328b9e45ab92f1fff0ef49985c2e8259170510822841a0a17b7051f9825c12121f752f8b5825e2dd667173f8bc24acf22d5f178fff85e24ae2e4317045f55c5e185a6786b38bc5bac13d61deb049587cac2d5609fb06bd87c1cca2d431785869ddc4b9b61f8b23f185e4c2da60ad0b28bc300c9ece0802bc8bc2354d72959178fff9179c2f126747045f9385c3ffe0a3f0f5a82c34ffcd4e178fff85edcb02e5d60b30bc2004b82e331f04015685e17961fcb06c98214c19661f9304259736cc7c15c1784008cc7c1806681731405505e3df243e704fc5105e3e4265c4bc0bc7c1c619158178b329f7a2d02f1fff046a9005c2f6e6fe713e05005e3c625fe6bff3c57748a215fe7921a82002dfcf1e2b0b9582aac12561f2b0b5587eac18d60b0705bd93d9c444553e7b1c489f02c7cf1705040250f9e2e0a0c78bef3d6864dbcd5de7a30983042dbcf1e1b04ad9831c13f155e78b2887be2cbcf7c6704015179e11aa09090b75827ac3bd6092b0f9585aac3f560c6b04fd835ec3e0e0a1106018200c9ece0ce0bd73cc37c17e95ae785038581c3c0e092b0f95832ac3cf61dfb064d9b39eeece0c02a673c24c41a621e9129715939e115a16230bc582f2c3cda0c8305d15c39e3e5a172d0f7195f8a81cf086522d196dc42f856f6784c8826029ecf226906565dd9e195a0919068c981542e3a1decadb3d52ec7c5245a321b394d9e3d6276bb26f050d9e3da60bd306c98594c17960dcb19145559e2f16084b052591f8c1b2608530b29823443da6083305299daec13015e6786739d62cf28d4e67a2d39be9c88cd56678ba887bc2cccf7a67330587d3af4cf08ad0b119ed1c2c061e0306818328ce68d4267bdc68593af8cf2ed904fd5719e3fee1e773dc6835dae8cf094f042f9ee34105d446784008590418221ecd33c35219e3c56172b0555824ac3e5616ab04fd9658adf4f16110f0b82e5c18ae1f5704eb830dc2be21f1738d382c5c117246c72ba39d71c109647e32a6d8214c2ea208331f205169ed9165f2705fd832ac14f67fdab8d3dc9c4834e5f273fed5069effb608d504269da9ce38e6c26bb53c2354838e09fb0afd824ac16561e7b05ed82eec2ef608cd0f7185b8c3cae0915060a87dd4d0560c9d0bd49a3ecb0621696b453c31ac12d6092b0b5585fecd59540a7ae63956f4b7755f27846a9184cd91609fb0afd877ec17f6092b059587cac19561e2b0b7582a6c1876093b0f3d8241c1b36095b05dd85eac14f669c70faa9ff1ca1ba1e1705cb820042c221711044887d5c186e15f13e1382d94bfb608d5046685ef43d9a682b379882ea4113208d8be13db09cf78e6426b613c59342e1a0d6305e685cb2c84f08d504669eb1c2f7a20050b4b82e441b065c1329e396f1aff8f77c706b185df4179a0ab4bbe3c2004129a45c705c09371af78f1ecd379856f1e113208d9049487ee416f153c78fb9823cc1b2617930be98274cbfc54dc78f5083042eb8f08ad066e87b743cd945c784848a5042f9a7028b4e3c200418c20810b8e3c241c12561fab11115071e11aa6acb0601824ac3dc60dbb046655b1e19ce70c7204251b1e3e8a7612bd63c235414ca15e32a948233412560bbb356582cac2bf55cc78bc58212c14967f4706c98214c2ca61f490f69820cc14a6767ab863d244cb9b550c795649736ac18f0cad0b8e821a2fe8f1671042591f8c10a61f51116455d1eb62a6a94b3a3ca504ef0e0c10bda3de51c1a5e0acf045c98852e68f737b2fa18370c2d960dcb06c98594c17a6454705b785c143bdd4547bba19830af28f08d52b8394e1c15ce1f750f669dc1ce4f6166525388299cab16644704fd82fec12560cab0b75830ec127609070b43829ec12121f552fca9111c2efa0b130f7a87cd2c88f6deb36455111e13f60bfb0495832ac120e0a7b06b18253416594047ac2a823f43bda089914ec53e1e125609fabbc3c31ac12566acab3c3c20042f8270292d64950a4125609fb186454e1e11aa1f75334382234ed464c050ba79bce49136509b0b9687cb4be0e09cd04958af0418d60dbb04fd87cac1af62e61060185ef4ee3608ccb343d4b6ce90e0c1533039536cd2365bab0ba783134150a7b9b05378364c17225c1aba43c7b34b10e0b2d0426830549cd558878fdd829ec12560cab0f3d8241c17f67a6b186457c1e2dd609072fca82422ee0f088d260255c1e2f1209f1247c51c1e11727c44bd83c5ffc16722f11368382f9c3d72) (ReplayFast.packedGroup 6 0x1e0d06735627e1b9a5848b44fc2c3419cd489f869483514b63e75c7040c9d6dc196616b30fe28364c10a60bcb04f99344c18c95b1f8bc58212c1b260853065987ecc3de61fcb05f485e649a2609d906325547e19ce7c453e1c833242d9209090b75827ac3bd6092b0f9585aac13f60d7b3c0b5387e10020dc9395793cbc2c221711044882e5c3eae09d73557824148f6e656f0b4b9007c983f75c70bc58212c14960d9304298594c3da6083305299407e8b460d0d33775007e1a1a4f6f3d779bfbe83de7def06c987b4c2d961eb139f782b04130254db33cd5cfbef5f61fe90f4187e942f857def84c985f4c2f160bcb268999bbc13a60bd30bc98594c1a660dcb348285f0c3d0653baa0f7c32cc3d660d9306298264c2fa60dd33377c26c43d224276bd77c300489de62ef0f598314c1ba64894b177c20642fd21fa5244a822b417a616533c5d8372c679944ef849482ca41a821f1704d883314ca321e97064b85c14144a5da1067c53dbe115a08650bd29168c81ce17d304198364c10a60cb30b658212c10321fe905e183074fdb14d6f84568264c2f165d14b2b7d3ebc17220d0d29e39704c3f72426f04d887a948b4640e70f3c85f4c10660a3304c187ca41b2608530b29824cc196645cd0425820aca775426f84568588c3da60bd306c98594c2f160bcb06e59344c6fe669050be182e8c3c862be0b037cdfb41a520d4506598873415654faf8b389d71c2f16084b06258292c1b26085306298594c3da61f73041985dcc14a645a30fdc986bca35e09b10f6182de41af21f2905a29599c130151af85989dadac35f0b91377b506be182a66af056e82774b9b62beb0f8a9536acd5f2d5322889b16416a95aafaab39923ad55f0c172c7c8a692e55f69c70635879ac12d668a72309824ac195616ab0ba38241c14f617fb045c8300c10065f2f04139fcbc191a0846bf97c2414a26d5f2f8f96897042e594f2fb99783034f65e090505869853af65f6b2f14d28205ad65f29a506829f4bae65f752f26978341483327d2f845b87edc1b6e7e8ea697d0664102d752f8b38822b43c62090530a787c84f8ee5a2f0f08824442dae09570b5887ad43da60dd306c98314c2f160c0b2e6d8f94ab45f08ad0b1196f3c3c7a0d3d0f518268c197e1eb50aee930be182a0b550bf987fcc18160d930bc98314c132617d304858374c84ee0a4d04ea57f3e2fe60c0b06c98314c132617d306e99168ca6cd5bcf8b388588cdc9e16f104b882dc4164608a30f0f87ad4a29e0c9923099563c909e15dd35048b54cccb217f30ff98302c14160d930bc98314c2ca608d30b9982c2c3e16178b0fa587d4c2e960dd304d998f84a19e1fb5060a9533c109a6d4f05965533e2ffe1e750b3a836443d06176135d8826f447c150cf858a82004115a17ff060a9f53c109a0b2d0666859042e8209810af0836442e6a09b10f3e85e94133a1fe8bea7d353c10215d4f8b969b53e1b9a5276a6a7c2004115a17ff0f3088f842c8209bd0ba082ab4103a73baa8a7d099c2f9d614f850f8595c107e163f3f475b93e2ce216233f4787a34131a0b8d06b885dc41a461f233227836dc534a0c0d041f85774a89e4c4faef39563c4f81544fb407878bac89f1e313fc782c34107d584f8b9683734f1ed484f8fdd829ec12560cab05fd98e5aff1f17ff22c783264bbce0a21041f9f1dc2e7e1eb521049736c13ba178b06c985d4c3c160b4b04de827542faa16150bb05563e3c564f8729fb5163e3c5e08b9041f85774c8c9498f853d832ac17f60c032d7b8200afd1f440f04fd82fec2ff6092b065585aac3c5616eb0483829ec12d65e0f0f189323c5282720f051083034f8ed4c8fa2479703ae91f08d504f88888ac91f75c72db35123e181a530f05109fc3c9e36717706e6961242c4a0ceebf87c59c4ad6e7177379c9736c1212084b23f18342410a608330f7885d44a7f9530faef3820042c821741268787c84a7f94d0f8517822e4fc1e650fa4719143e13261f9305298364c10a616530b6587f2c14966db6bf07d536cf56d5e0f94a089f043d6e7c0f390783034b41e09f122e35683e9e360d37045c947dae41f1f2d0b9685f34179a3380be07d303cb81f172d06e697c1a981f0c0d26fb93c6c13e24bf6a207c300c1006419924075a03e11724084a407d87dcf3ee09f132fb9efdcbbce0d37045c95fdc181a55f6abfbcb6648fed67f78aee9f1128fef54b938735efdee5ee0c0d0f5b92fde2bba47e93ff454fde2e560aab0f9585aac160e0b7b328b537de1a6e08b92afbd47dc3d6d65f7b5659b22cfe2d79f78f5b949dc1a6e08b90f06947de2bba4084b0fbddedc14425ef6bf7bc27c4f22d5ef7868696ddaddef178b04258364c10a61ed304199168c19615af78fdd923dc12566396b97bc23541b9a172d0fdd821ec14f6092b0595832acc72e086b0f358888af1ef1f2d2fed879345d5548f78fdd821ec18f6092b059587cac3cf616fb048382bec2c0e38d52d0c8c37c3f855b77aa3b9c5dcf8ee1671293b9bce4b9b6178b04258292c1b2608530b2987b4c10660a53363b87bc4532a6582b8bbc5e24ae0e5cdb0fc59559c8fc617930b6982b442e825fe6b33bc23543e5a172d0f71823347a82092b06dd549de8c266717278d509deb5321670be3bda29c90ce4e66b63bc3424a3324fb71555551decd6e0a2f230999c5cc72e17bd0495836ec3f764f1b04f88235418ea08cd1af753ede2e820980bbdbd779cce8e4db723dbd238c13261f9305298364c10a616530b6587f2c14960d0d36dbdd71c8df14db7868693adaeb6f16710694835146fda3539065982acce0e2631906c985e4c3de20db3043982d8478354eb7b72b95adaed6f73b337b355ade145e66b7845c96adcf56f75c72ba356ade109647e30429820cc2ce246c72b339536af96f17ff0fff85dfc3efe08ff067f8249c1a4e0cd7056b82c3c2e3e175f06df8279cfc6e08e50f6482324159217b7048485bac13d61deb338b824ac3e5616ab049785c6c13f6172b06bd87c1c160a0c0304018c32471aa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e791aea92bec197e666706e987b348a160c532df987acc58ba09aee3a0e2d04fcf2fb418bf98302c1b260c5304c985f4c1ba68340c5a0ff505a6821eb5261774d063d2a1df30bc982e4c3fa68341a2d199bbbfa831ed306e98364c18a609930af98302c5ad636c6faa0c59c574821e11048887dc411e21ed7041b858041a0249bf0faea7904141a16b10f6982f4c1b26165305e58372d8281a1418f5a9811382833c612efd9344c112a64e70be167906115a0b0d329985ac4186a1ed305e9977ec1b2616530af982f2c1b967904fd20c2234dafdba418aee859c42c46d4010b7882114148a0c9f04b882dc411460b0d68c0bd605d70216156e206f10611727d78ee20f3e041b2609930be985ccc2f16c0412b588302c14160c530b298374c139609b331f0ac10413620d41040c9ceec3f4a0d4305e16c10610ca17a505e187fa41a861768e020c225448820ca93c5d9ceec3d660c5304e5bb6039f031ed3065985fcc2d9609557dc0820641a8245cd067a85ac3f70317a50fd287ac419ea0bc2f5c0c260413261f9305298364c10a616530f6985fcc2d96083305258305412aa08951220bb6063d060dc30be1833d4d0b5f581860083054115a2b4918148ef242fe60c0b06c98314c1ba63451043285e942f861fe9040c830749addd1818fffbc404111a0c154d80a6a043d6a6f8d334082604fd1217f306058282c3e2a0d9306298594c40c2167305c58374c1366f0810b66af00335031e1f0f66bbc0541020d930b3987c2c19961fb57840822bc11fa717105968213559024d6f06b4aa2035903988104aa87fcc141617930b29834cc3d1609b323049cd7c3fd217e90f419010331036bb1054aaa2063d0637b905a18370be1031f391438879a412aa0cc10aec68206196617f30b659d16c12aa0d830f609cfbbde0308ad04c08264c17260d930bc9832cc2fe616cb6980877cc12aa0b910f4a85e74e7dd9b018600836458a021e1f0f66b4c041b26dd00e980c22b42fe645cd2e0d825541b3a1f8b2dd887a53ba030ad30f8587ed5120209d3328c85e4c115e1e8b047e879d4e2e25fdee280c7ad4df1a66810bf98302c1b260c5305698374d12030ad10b587c40610021fff3cdf8787c3d6a6f8d33409a824fd1217f306058282c1b260c530b2982c2c3e160b8b0bc58374c13661fb50b6698f84115ebc01060085854fafa82010fdd824ac3c561feb0b209426c1b9a083104928352304031f2d0426925c3780309810f8a94d84115a2e6b0b9a835a42d3a49ed0ff4750062ce216232fff87a34131a0b8d0fdf825fc1ae21771069187c8c937e0b0d3305832658002173f3b8387dd50001c0018f5a908230003173f0f669222abfff63ff06069e1fa9fff1ec51d635dffe2ce208ad27bf9e51c180216150f5a9ddc416aa2d5328cd58ffe10020cad2fbf8300499fe72ff06e685cb43f76087b053d824ac16560cab0f1585cec2d761e7b04838321c3cd616410418830442f821ff50efa85c0c10ea667f24df5cbfef37e5cff04df90bfe3d6a0b0d20d7573fe161a571b29c3533fe544209fb05fd85fec12560cab0b5585bac14f6096b0f9685cb4102209891a1c57dfe3eea537eb7bfc5f34cf554f7fbebf9e51aeeff09f106e685cb43f76092b0b5d82fd44a321649302454dfe161a7d7f3303904eafaff1eb52bf58ddaadaff49bf1730879ec1af6657f849587cac3f7609eb058385cb4bf2a3438a8bfc5ffc3bfe0bd70f4f87b7c14fe16ff0f7f991fcdf7d667f8400832b413e20dcd04189210cc09217c105328edac66ce0d63062e85934baa21decaa3fc7ad45aa5647f860685774f0ff640735df85854814e571b343596eacfe760c4d2fdfc364cf7356fbf858685774b77e0c010bff9e6fcae3616beaddfd901cd77f098104c987e4c1b2608530f69820cc8b461eb104d89339cae36413ab2dfc7cac18f65f06bcdfc7b34cf5559bf86599968c83dd49bf84569a2fccc7e17c90fe48311c2c8e1e170433837243fee0d05355f83034161a44beb55fd92fc639216370f909f1dc181e1eb50aee85fa41366165305059f512c97f78bf225fca6942c6d78bf8f909a0fcb8cd68bf84568779417ca17e504e382f1c3f2e17ef0f2f87d9c1b92085f068285774967e563f058698cfa967f0c0d319f83234156d633f8b38878c43e427c7704aa8297c2fe61ff3060587ad41b261793062985f4c1616090b06e99168cc18a09b10f7882c243e120dd4ab1fca694156d663f8b3895b7c3e020da105d08218419e20af104c382e1c164e16a706e487f1ce07e0d05241f82c342bba5edf341fd213cba9d483f94d287e1ae07f0c0d06829bb7c3f0e1f2137ef57f7e109a0b2cb7efc22b42ffe15dd2f6f832648c26671728ef8309c3d6a0c1529efc2d542fe61ff306058364c2f260c5305e58242c2e9609cb268982f54705217c30ff6826f2a3bf6c8b04fd824acee3645c6af6fd1c1c168d6edfa62782d1c117267f6ab6fc22b42c46635f0b018780c12060d03065182a8c2d4609a70feb830dc2fce0dc9069f9837c181a491306829237c191a0a76a46fc78c43e42088d39a35837ea6be1e31048287c84161a49133e3b9cd1c931e1ebf0f9687ad4109a6a0939afc30542ce9535f94d2829dac6bf4e1f05d385e9c16ce16e70af38361c1a0a579f0b3399c5cab1e484f30af833242d920908b0afd897c181a0ce7060a9697c3c621f21352f9d62cbcce66072b8d5697e191a1fa6b52fd731cbf9e5cdb13449e51ac4bf2ef90f969117c3f4e689f067387c84bcce1eb520d75117e3c62789f067382004eb164b0927cf9be7c2d12087106e085902df3f7419048453e7ebf3239d1048455e7e193208b920cf51e7e8b4608b10b9887cc42fa66ef706c99d71c19660819059490652db3f45a304198214c3f26084b24719d71c9edd599fad579238c14a654bb0b298292ceb8d419fbe4f82724199216c90fd3824242dd609eb0ef5824ac3e5616ab04fd835ec3e0e30c9289b8339af93f749f3c4f8339ceb16551eba4fde27c19ce56c710908efaaf13f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac91065e892bcb432087d0bd187b8c3e5a1fbb043d829ec12560b2b065585dac2f36173b0b5d85bec100e086b05b585fac12b61e6b043a9ede413e2b6e10f6c833f43d9aa291067b825441a8a0b91069482e243cc220350fd9831cc1b26085306b9833cc74a9a291857c85c143d0a1631066182fd3b9231eb56fd06724619f6bd11057d6b247d122ff110532b124412561fbb0f96836242bc6e510e248c5e6c2df6090706b18371481f228f0f448c27343efa177d0b9687eec14f6092b06558356c2df60bfb145cafb83fe23cf1106b18241c12560bab0f508f1039e23ab110495835ac3cb61fbb04fd87cb41806094d0b7187d743ca21ef9067b82e44c0ddab11ae07831ec14f61f2b065585eac3cd64dc6f188eb8450222ed11046c60c4613360d9b5e88c24ac1656087b2e077b44616ca0a6504e287b15ca22092b0483be4441ac5e511846a836ec3f7608cd0f967e446139a177d060985cb4cfd20a7b0495832ac2fb6173b0b5d82fec10ea0c031a38857d30223ea115108824ac1ab609074c7097cbb5c23da11046a87ff42bf60bfb0595832ac1b360bbb053d823649ffe5b890f96768462f7ab2117508c7b14ccee0a7b0655879ad6fc1b211d108824ac120ebc1106b16884613361fbb0fac87d84ccedbc1184e685cb43f76087b049582cac1b36efe0fa08d613c3f76087b053d859ec12560b2b065585aac2f360d5b0b7d8241c1b36095b057d8321c3cd60bfb0eedb9b843ebaebe16bf087ff42f7a0d635bf0bbf863eb21f611db58a5ac118616f6dbf0c5d641021d7e1857e8236416ca0a6504e28358c18260bf90b7b76f8611b209c506b17af8616ee08b96af087ff4a5620cbd2d0caf785c7c31f771a9c858e419ee1665057c6f786e0e2631922d185bdc913e0cf70b8282be3ebc3174306428308babc30afd5b7087b64e0e2631922d1afb842efa40f906b1879341b8a1de30421833dc6fda0cb30b598364c10a60bcb04f99344de4c1bee1867e8c37c17c609130b7b82fe42e0a3855067b6db863eee16f70512828e3cdc30c030401832f571c28ce10fbb87df41ac609e3057185ef416ee08b95670833dc1a8a0d291a9c9d71c2f16084b06c98214c3f660bb31d1c6b38615f21665051c6338611aa1ed90f9ca6384495e5a19043e82ddc2f46479f4fb06e386db3ed0e14c70c5ef41ac6091306099426c2dee0c3106027438611aa24af2d0c821f416ee17a3045ca3d843db29f61a44f833f419ee55e7207c63d863eee16f70512827942e0a0cf77cb0834a4eb8e0cdd0bc587e2ce7660d930bc9832cc3e66176905f46cd862c1a599ee9b0c20042ffeb6610b0885c4411221e1705cb8315c3eae09d706eb85f5c186e0a370bd387a4c2f6a17b924df87d748f6ee160fcb0db67c84defd210f589830dba420d930560832cc3fd217e90fd2a2483c2c30d0d2cdf9b67d7cc2a9210b4b6f98614f26fef06008364489de09b1731085fa3ecc36607348d6d9862ffec46105d38219c16ce1f670b738579c3bce0be70bf387f9c3d2647b7260fb4983e4c3162306a2bd183a4c30ce7217f82c35c8c20b390b5c826e43cce1667383893e6418027b06e630dc1c4c632501efa30d227c707a0c64ea30c241c2d0e2fa6f230dcc24161a77fee230c5ffd9f4238cf32849cc242f6a1f210eff82f5c2d1e1e9f0f6f85bfc85fd90618656878741a3a5d510b6c82a1c19560b9aefd0c2434835d9fa185958316c12b63dd6e7d0c5ffd9b4216e5188087a4c120e1f070eff82ffc17ae168f0f4f87b7c14fe16ff049585aac18d61deb0bff824fc3e4215dd058695c1cdb3e4f1b0597822e4abb26fef060a9bac39b438a210ffb83435f341b5a18656831743bda5d510f0e8358c18261ffcfcd0efa842cae0a1f041f8217c91c609930fc98294c1b2608530b2985b2c3f960a4b0b1f834fcdb6dbea18bffb12843eba86a10f5c85ee4165e1dff05eb87a7c3dbe0a7f0b7f96adceb8d86a18bffb52849226b2a10f4f87b7c14fe16ff615062a863c56657f0b956ca8769420b9f0eef825fc13fec2a1bae39b67c2f16084b05258364c10a616530f69820cc14a666eeda50c78fc937dd4a18bff87b5c17ae083724df71287924217b90b2b8217c1a7e8521050f820fc2c7e0b3f0f1f9853dc642dd2127b7bf48418de0cef0b82a7c8506420caecf90c32b4144a1ee97990824ac1536179b0f3d8241c1a720a39042e87df415fa1f190ef68358c198a091d278c9627cdfc5f3218b6d82794198a0ac53c8b78c86100216412ff389c0306436519244a7f4861322426f04d87748613020b93052985e4c2ca61f330525822b46dd2e12105ce85da43e727d4ac290c3004107e0a1f0b1f93dbcdfdea921a1379c30b924317ff049f6248684de60c304d88364c2cf22228f090c22b41302099305c9952ec6dd24deb06c985e4c155a0cb30b6582b2c168617e9060e8b5e3cc4308ad0f6982f4cca320d930b2985ccc17960dcb0bb482e74d2098a218bff87c8588420b390f5c82ae42f721dff05eb85a3c3d3e1edf053f85bfc165e0daf058685774ca327071318c94fec532a4f98e210c22b42ffed9c10f4085f243f920829050b87bdc2c1e1f0f044785a3c131e0d8f058087eb4937e1f5d0bf4832cc3d6609b306c98314c2ca608d30be9859cc2be61f4b05e58374c13960a0b22d182c342ce217ff04d89b61542827519060787bc43bc20af7068485a4411ee69052e338d98478c20cc50b828590c16c6167d42e0827942db6092b048385a1caf6185c18be28289410721776ece0c22b4a2fefcc10ef282f943f2e17ef0f2f8237c19be15df0eef878042e0209ad0bd69a2fc3eba0b0d04aa85fcc3fe60c0b05058364c2f260c530b2985f4c2e660bcb06998374c139609b322d1826c4e8ce0c99268985f0d058217e9040c87ce42ed182c18b3c826a3f98308ad0b11be304140616030f018340c19460aa30b5187f5c2bfe49bf0fae82c35f4827346fc60c22b42c46f5410b1e878f41a7a1ea304d185b5c13fe0dad24df87d743eeafa410586b1d05f682) (ReplayFast.packedGroup 6 0xac099cec831c39813980904e8831c43ed608eb0675824ac16561f2b0483821ac2cd633af06b1660279012092b0ff58ceab90131f6b11d562026144227c1069585cac16561f2b040d827ac160e09090bc483414675608ad0b1187ffc1ac60b6304e285b14125e6f390f378dfb4eb6e6059065982acc2d7a5a1706c985e4c13a24d1305d1835cc2f16162b04798352414fa08250f368333469560812f6f8c7ffdebe227c150f8827bbebe3f9f104f2a97c412561f6b1b55697c63ffe16eb12ab82423f3e316db04ed824ac3e5616eb06758c0ab93e30d055678627c63c56172b049587cac2db609eb1725687c63c56172b049587cac2db609eb2c6982793dde309f10682a73c4144227c105f0878ac2e56092b0f9587dac17d61e5b0b6d82c1d95e215dd0f068bfab95e3168505628314413ca0b890aee87ffd8ce2087104f7bf3c63c4a15f910028358b39e38cf10aeeab3c77ae23beb6338633c62bba1fff1ff287ffdb6e23c970562831443ed608eb0675896ac12560b2b0f9582a6c18b6173b0b5d85eec120e1e1b04ad82bec190e166b04ed827945712fb71043a830546e4e092f5e2087834ccb20a551b74834542c8615f4fdb8f2dc46e4e7de6edb8ff5c5df619b718495badc618d61f6b1c8b72dc72ae20d6306928789411320c7927ff85be419f20c4304347f5c677d6bd7184c987e4c14a60d9304298594c2d961fcb052587834db6d95718421a6d43cae37cb70fae8341562e20a2178b8ba5c4dfaebbb0f4b8c7ffc181a0a3f22878efabe2e358171a426c5c63ffe0a3f0fffabec4117e1eb56338a99c577621685062882b15ace2f6710495a8cc3ece31f6b4bd88f25bace31f611575b99c655ea1e2ad338d605d04e1c67184568588c181a547f332ca69c62fe60c0b06c98314c2f160bcb04e59344cd20a17c31c1487a0c717d8271846a8d2144f8208a10f15834ac2e5608ab0555824ac16561f2b065585aac3f560c6b0fb5836ec13f608870fed87aec13d60b07065d82dec75d2090904e8821c4e91eefb10528833142e9a08755ad085fd3df631e0d16f56bec669f2d7b1173082e14a7ce3240ebd8c7835b76197b1843889f042fa208ab3bca832add6a1bbb18fff97f5bb7632feb0b42a42c43e1a0c1573588331413cad9b15ed8831ac12561e2b0b7589f044ff1bdb1f6d8824ac3c5625b8f6d8c23541b7609fb044385d3551623f89048482284185a0b2517f696b247e720d62ecd8c235418a220130fb0a06c4182227c10f15824ac17d6099b06dd827eded6181b1846a829ac12d60b2b0b5585fac1b360bbb0bfdbdac617123ae305a687b8c3ff9e6b18fff824bd7882095504f7834542fa2a8b17158824ac3c5627c1060889fe42cd60c511c3078ac63f560c6b0fbd8221cf6f208d505628874413ca27c10f12834ac2e560b2b0f95834ec2c760b070faa8358c6b4a0cad2ea8828f410ba0cb4d458c5bac13d6092b0f95831ac2e562692c858c7ffd4662092b0fd5831ac3ed60dbb04fd8221d6e6209ef0be8821c418a27b78db98c2354198a09e54998821c418e20c51052889f041142174d0b958bfb47e721f2b04f582c1de1a20908c998c7ffc2fa209eed198c78ac4f823388c198c32b42ffe1fff0f188241547a20b490f72825942eca0ae569e8a7f442efe1f7f047f833fc15fe0927066b82b5c161e170f0b8f87c7c2ebe1f5f06df82efc13ce08c90564824242dd61eeb04f5857ac3bd6092b059587cac195616ab04cd827ec1a361f9b05ad87a1c1af61e9b0f83b7f44f96e1f5d051f87c84161a42ff17f5822fd3862bc3106b185ef4808e1ffcde18c5df4105a2314ce18c22b43ffe1f190497b494411725b155e2087abccbb24f990f58827bce632174106008b17416a2556b065987acc142a0d93062985e2c139652850f368590c153a15e931f377f463ffe8750cfe8c5ffc1b920ba704338319c16ce17670fb38239c2dce1ee70af38779c17ce17e70ff38261d17a273096da88339b17a349bf0faea274419cdd3d18fff8361c1b920d26d1e8c20042ffe1fff78e88210418820da10504858242f0e16470b6382f1c3c4e0d270f938229c154e09a706d391e749c0e1e9324df87d74104e89d18f90b4d43e3a316710bff87ffd9ea21f0104408320417420861067882bc4130e0b87052382b1c1b8e1627049382c9c2e4e0ca70b5387a9c120217b90f4985ed4cc7e1f5d456887c843f8d8ad1d8688303525a25edf0fe364b461932fa41045685ffc3eea1fc7060aafd44115a17ff061a87b348a16686b2df9933ac3e8e0b2d04268c9e415061e830f368843415661793048585d2c137a1fd4f868c2c941ac5b0d18fe382c34bdbe0c99045685ffc182a9f515fa8c309c3d6a53decfa8c7b348a164ceb0b9673d463ffe93510bbf833fc19ae0b0f0b8f85d7c1b7eab50c3a8c2ed4147e08bf6da8c7c8485fd9b5186a68778bd6a3165b063c6ad463ffef3510f90828fbe6a31fff7ca8828fba6a30b0d3c3f64d479aa2168d0bab8783c1a3e095f043f835fd5aa21f21061f6b547f2a20c3ee6a8f79442bca085705fb87fbc1abe0adf05efb054418bef9518aee83435f2c26d9f2ccf9bfbc18020d910f0a9536c13621ed306c9a5e449755c1518f908317b02a3092b0f95831ecb81dde518bffad1442f0a16450f228365c13ee1df7040f82c7c153e169f04cf85e7c3f3e1767288387a4c2f6ac25106069943c111a92510b0f7494611fa0938c928d5fec2bbaf9617a2870947f8a21f210b0f7f1467a72161f562885dbc190a4658d628c2c35f2c257fb7a28dc3e410ddb4518400832b42ffed36105e4830a4145216290f148585c122e15f70bfb8243c191e0a8f0f4782e3c2f1e17810bb6833b418ce7e070f4985ed48f6ee7910606acd84101e0c156e4885775ecc1979186269ee6bcf23f4114188b8c4416ee08b94e48a96456722092b2e07b0e4414f6621129586ce463f7609fb0f9687ff43dc64e98e1c8c5e6cb81e087b053d82cac1956095b05fd8200c3ffa1f5d065e96864b62acc6171f06964611aa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1623069e832fdfad21eb5060a82f5413aa1e61042682cb41b9a09511c086ada6115a16237ab4878f41a7a0cbf0f5ab8da6182afd6905ea879841021fd698f058242c1b26179304c985f4c13a634d5280f7d5a7aad27b490608755a6182ac4692adea6e25b2d20a213ca387ad416a9d969aef3a65a752d266073f816a5a669aa09930fc98364c10a60aef0b6587f2c3d6a5b82e0b4ff9a4d80e34ceff34d7774d14e4867286e679a62ffe1dff065382a9c17ae17d70b4787a3c3d3e099f0f6f829fc2cfe16ff05f3af0a4bec60c775f54830350352b268f934c362413c9b269858285ffc3eea170d049f8305588d255bd723482884432a64072dd5878ac9b36084d049585afc3f767fdaf234e0ea45682b068e234c5e2c10960a4b06c98214c2ca61ed304198294c8b4634d533776c1a6115a17ff2fcca6e2412120d097dd4b1ea42d7e1eb570d48d73c5ace0aad0f4182e4c6dd226e716bc85e4c15960b42e3d4c7b345b320b2cfdd4c5ffc109a09890b44825341b12327905088f08411060d8305358f94412569fa106b760ea6195a17ff0fae99544bf329b8905f683474123ae1a90b5f87b345b320b2d04268c9e41b060d6f1e20824ac3c5616eb062d82424a1ba168906c4829acb52a5416f0d4c22b43d6a333f052a606a62ffe1f050af76faa7154221954f54cad045b3258e2d754c32b50d5209ed0af685c0c3e06777f0ff379aa61b9ea6a9c198a3f25349186a98bff82b0d31520ba704338319c16ce1f6704738579c17ce17e704c3ae2a473aec2a98fdd831ec14f6092b0f95832ac3c561e7b044d82fec69c20c033bb38288494321fa7067382c14161a6e3adc54c299d0662ec28cc54c37342e5a1fbb043d831ec14f6092b059587cac19561e2b06ad830ec127616bb0483821ac1b36089b047d879ac17f6c9296294bf4a43c62ac29419882c1412ee094704e782b3c1a2e164f0f3b8253cdefe174f05a782c34e6f60a211a6a9ba4c8ba1fd298400832b42ffea5290514878a43d1e176d0676828f410060c034c709ede34a532bb94114714a610020cad0ff2820541a9e83310b5b827443be9c9298400832b51852c1290ff2820543bea0c310477704a610020cad0bff823543eaa50dd05e4830a41452162905238585c2bee17f704878323c3d1e0b8f0f1b9ae742c320b050fae82884101e0b0d32039366c141e7b79055a85df415fadbe0c114e6924126dfc29846a89223785317ff0f67ab0a5d853cec94d246b0a62ffe83310f67630a62d42251913686d0a63e5a172d06e6824242dd61deb049585aac3ef609fb050387c1c79f20a3d2c27823bdca2216e37af0640a613e20c5f0682a7f242bba1e0d284d9a03c185d9fc98f968262465ea092b2e0763f26195a17ff676482c0c2e060a630b318369c146e0d6d0fb687e8c17fe1fe70f49832353392d3c915dc8bf03a7932bb90b969605d739227c10f1585cac12561f2b0fd5831ac2db61f7b04fd8281c13d60c230484828f4e91e09490601adf8413c9b9c995a08fa644da199c9846aa07245772e5110f96824ac119a1e2b05dd89f0416560a6b06086072657721f2d04c4abb24750ae67113e06bb26110a0beee764c20042ffe8b490fc08368418c20a610b30828242c120d870bc38591c2d8e0bc70f1387c9c154e09a70ef89a71c3d26635f0635829ac2cd61e6b04b587d7412560b2b0f95832ac2d560c5b049d879ec120e0b6b06cd8256c17760ceb0aed829ec2ff6082706828323411aa1f2d2fed823359e920c150f06a6e243dc615e3051082b6412aa4ad9068aaae239e930cad046a823343dc615e30b71961543bda0d1d5da482214198dbb4984f2829c418e20d51057c857e418f18b498bffb0d2462021e930beb82f9ce43231d0e1a4c5ffd3a92cd4904cf906642ecd9d49846b87b9c577234cee6a4c5ffd6c920ba7043382d9c3ece16e70af382f9c2fce09874984926fc3eba1e0d67248341537129e49057387ad5229369cd332c785263ed60ceb049587cac2dd60907063d9c83b3c933b81053d9884499d5ce498b33822e41a0a4084db24c5ffc191aa64914d285f5b4c938aa113e0b6924671208851ddc769264a8a2b44cd24c5ffc11aa1637063b82edc196e16b70b3b82adc14ee08b7040b87edc1b6e0847060b87e9c3f0e1e93498485ed4937e1f5d64c48288597121e0d7d208341549121f7542c485c34182a9b8905aa825543d6a0d1504db87b348a164ceb0596bcc2492d6084d0b9b824ac64f20cc506b58796c1b761f7b0f9b8220c119a17050f2887b8c13f258550fd4828f3371308ad4d388588b57131ecd045a72e261a0a1e0d0656a92243ec208110635829ac12d6092b059585aac3cf6090706cd85fec75c61ffd0f0e85ef43bda0d63062eb51843c4a1f36c2c4c22b42c469f5104db830543d6a9a7105aa72627dd120d056f448783549121f610508831ac3cd6092b0655829ecb81dde898f0697e645dd1ee89860697e65f9120a050b32a92245dd21f6155848284412560a6b0f35825ac3cf609070b4382cac195616ab7b848366c14f617fb05968eb8c129a231506b17f2265dd20d05524487d8414220c6b24f0824ac18b61e7b048385c35ee12c488d244da03c1a6dc489865687d843d8a0a110535879ac12d60b2b065585aac1b36095b0ffd8576c14f617fb1d7182794165af3090ffe825342d1217370f0e8cf5c1ac5f7098f16832b4139a0d6326fb827143ec217bd4830828443bda096b164c9615356130c6b050887d849bedf3098fba915c3661309c906e487e9b26131eb7067385ffc719ebd09049f7f426668a1f2cde84c7a4c7d920b3f14d27b4262ffe1fff0bbf823fc19fe0aff04938349c19ae0ad7058785c7c3e3e175f0faf836fc177e09e70bdb87b250c120ce518808241c160e1f07049587cac2d560c6b0fb585cac3bd627c11857822fc147e15dd730487ad593e1e6098538831c4458e3c98c304c7ffdcae216b505da828fc117eeef10aee87ffd93e23fe576f8829951012cc09048485bac13d6092b0f9587dac2e56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcad0bffb7ce42bda0a630b3187a9c106e0a3706c782e7c3bbe097f04ff82ffd01720b3f605c832342cedc0b98f18a89630173d8390b3ba8964167ddf39cf34a7b64107e1fc70ffb8287c2cae0d3f042f8795c187e161f040797d8d82721eb6dd9cc7ffc19fe0aff04938335c15ae0b0f0b8785c7c3e3e175f06df82efc13ce5f63609c85edb7a731fff1880b1864120e0b07049587cac18d6172b629c82b5c2e1e50dd04f3714e62ffe1e930eff8329c17ae17d70b4787a3c3d3e099f0f6f829fc2cfe0be72fb1831dd82730b056f4c604e6100217ff0606abf656072963905208791c3d1e178f063387a4de07196398bffa28e417fe0aa70beb8267c13be167f05f397d8c18ee0b0d6490628e63d26d2390f068317ba47394390504858241b0e0da734e3831ac3cd6096b0495832ac2d561e7b0483829ec2ff634e11e7c650e6f13ef03905318598c146ed8390686859dbb07309850b50a30a457722b417e8482423e0739ed950ec6c0e63ffe0aff069382b5c2e1e1f1f0faf82efc13ce5f630bdb82c345d91afd98fffae765afb28b195becfb424199dd7d9d5ec87a4db7b217c7052b8307c16bef3d9047376f674d520a6706a3b176357b317ff05ff8277d7851f3d98656b17642bca0dc7042b82fdc3fde0adf05ef85f7c16da08ed06a7a0cc42d6e90295a1487eec125616eb0484a9766fd72ad58e2ece9aa41b9e9ed970ec6e766100217ff0fff829043c8e170f0f4785e3c18ce1e934f6c8203bc3b3a6a905a7687662c3e0c3f0f2b8203cbec60d0d0f5b67b662ce216234e6c85bc42f0a1f8506228265c172e15f70bf78347c1b3eead92fb1aab64161a08b6f56ce9aa42c9daad9afb1822dc160afe69626c82a143f5e1f7533f182e4482260d790fda9c0843ee59cd9c26c8315c2fee081f04afa9364bec6fe69626c87c143edda4d9d3548253b89b35ddd724c613662ce2a7590540858443c220911068882c442c2e0d970babb9d64bec60817058682c15fcd257bd0510bbd64569ee498f7acc2a14152e4609208987a2c3d4a179304e982ac3ceb3a6a9068b69d6610020cad5b2c82f2418520a2905238245c3bee090f06878323c171e176d0676878355cb209774198878dd3cb20a2146ac6756611aa1ee3043e6b5662f1209f157546356615860d050aeea1564141e1eb52a3fa6e24ccb18559ff2c8ee043f760c7b049587cac120e08fb051e8300c1006177d047e8358c3eee17bd0f9cbb963fcb30bfb0655829ec77019e598646a7aa3dcb3408505bb6b967ecb209850b5088b3becb3a2590f1b6d96794b20b8705638589d54b25f635d2c87c14118dba59a5ddba964425ee498f52cded25c931aa59d3548251b94b3c259535482b3c3cee1f4f20cca08a544b30b054a0c709663bd2f4590f0b827dc3c1e5f637f3497775c9321f05057b7d1663c1a8459782c85e5c163e2bf949cc832db08b3168d046b821fc699e725b056182814130ae81905db7c1662ce2162379cc82634171a1f570bdf879fcea265f630582bf9a42e7e1eb52eeeb52654f3253fd63cc85d0418fa65e6d3ccc2885f9d1c799b7c694ff43e2a1e35058585c2c1b2617930bf987e2d9631f399eecc97d8cbbbae398c9ccc2c158631e399fecc828143e0af3190f9b7f66681ba6dbb724c77666100217110f888275d33320c1704c285a84528217b10fb582bac12560cab0f3d8326c69c26ce6ccccc78c4160afe18d4cce266576321e3ec4ccc7ffdc332de99056bb5c643cade1998bff87ffc1b0e0d270553bcc64104dde998bff87ffded321f5f04efa9c6418bdf6998bff87ffd7532170f0f478319c2f6a0dc9618c8203b75331fff454cb5c642efedae8d54cc24244ed60d7ac54cc7ffd2532c9210f49828fb253317ff17648587db9320be706e48e33d3cd1dc99861f8339c1b9238cf7f3497775c9321f05067775266bbce558f10ca79266c9ba5ded508c9c96c81ba0cbd040183044432a0ca10f15834ac2e560aab2ac7824ac16561f2b0b5585b6c19f60adb0fed87bec160e0b7b3f7b8eba471aa30df229975c662ffea7190b7fb6ba34e33f3190af3b6ba30e33833105337ec6706624d08dd8cc5ffc3ffe1eff0fbfbcc643bcdcb19aade8d73b16331fff690c7cc661b9217b5618c74c661b8a2f78c98cc7ffc2efe17b50af370c66115a16230bff87ffdfc32086d0b1e878f41a7a1f2704eb8323c153e0adf043f85bfc13fe177f0af385ee43d2681190586bf9a4197e1eb5708c82d94150a1f054a7478467c6d2a11986359d01c4d618119c19882b3bfc3317ff0fffaf0642dca3101048382c1c12561f2b063585cadb4321f5f0f498277b8c3317ff0fff82ffc3d260afeed0cc7ffd24321e93069382b5c2e1e09e7286eb486706620ccec90cc5ffc154e17d70f4782f9ca1baac28de0cc5ffc3ffe941905ff8277c3dfe08ff05f3ab0a41b729e68ca0ce1065066209cf0586b6ba308330bb9056182c354fd283e9740cc22b42c461fff73f4b6ba4140616030f018340c134e0c3705c7835fc2bfe0cff0bf3bf9a43d7e1eb54bf487884d9ba1f5d248965fa69b467346f3f4c5e7db5d1a7e98fffb8fa43c1216450f2287b1c2f2e1df7060f87c7c2d3e1f9f0bb395fec144230a8f1f4f0fa42fcedae8e1f4ff7a507d30bdf6d747f7a7abd2b5e94b74adba575d25ddd151090e0ce80e09fadaf4c269db5d1d5e9840087ffd03d21f810420858241a4e08a706d39a71ce6f60c6b0b35825ac1442092b0f9585aac3cf6089b0bfd9b39b03d31fff47748235c1a1e0bbf063f82dfce4b634cec774eeba5add2b6e9861bb6ba3add3e6e94b74c2e3db5d1e6e986569f2dcc9ba173d23e19cdeb75d30a036d74c305588d255bd617497be469aa660704c096eac1b220c4d2fdf9706b85d340a72a5d8d353f9d334d504c987e4c14a60d9304298594c2fe616cb0fe58292cc48594e98fbab05a43ddeab690635829ac3cd6096b049582cac195616ab0f15879ec120e0b6b053d85fec432a34e12fed9945c18060cbd47b4b11a4ab7a9b894cb463da6115a) (ReplayFast.packedGroup 6 0x92b0f9585aac3f560c6b0fb585c6c2db609eb05bd831c4121234e10b2495443a38bfec50475833ac477e0b2b0f958b96bfd8b0c714762a90142e36092b0b758d6ac12118ec59beb8f6ac1af5b6c5ed628df5c3bfa09fd0f3d8f4fc12560a71063588b1bb58beb710495878ac2e7616bb0b7dab02411d60ceb057582cac3e560cab055d859ac19360d19048c88b1d498a087506568de6c113a1f1d0bf0826242ee9a4c5d60482bac19560c9b068c82465480a08010656859046f360821047485c742fea30df1e9f683163ffe17b74062c2c14161aa998dfa2c7ffc3e0a09eecfa2fe7e5c7f2b1455ea2bb514140a1f6570fca27e4ca12bb45672287e9c94e2fb18dda2c5ffd8bf21dff065382f5c2d1e1e8f0f4f8267c3dbe16ff7ea2831dc130ade450f677f5170352ac28dea2c5ffc13bec5f904737b5162ffee94505d38219c18ce0b670bb387d9c2dce1ee70af38779c17ce17e704c3bc91507f1e9458bffb17e43d1e099f0f7fa7c13628b17ff05ffb17e43fcde14585f385f9c130e83f8c0a2c20042ffe3ec50af777917ca0a82f90b7287d953e09ce458bff82e9c10ce0c6705b385d9c3ece08e70b7387b9c2bce1de705f385f9c3fce09870f4992c25e48b0c754822a0be43cca2f1104dc834142cceb4456f82b8c141442789f067385774de721ecd18dc6d11613e2df054c22824acf13eb8450638996fc19d5b8458510aa11419cd98458fb587eecff31a8458aee9bce4abb2e14904b38314410e190458b5a9cc24136a0ce70f0683055620a2f110533a061413e2df0555c28288494321e2b049587dac10e20c9106288259c3c0a0d830fba8dcddfe09ab858400831c43ed608eb067582bac477e092b059587cac19561e2b066d879ec120e086b0bf582bec13b60c7b0efd8326c69c20d1956fcaa6141a5ac18505448590413ca0d1314246a616195a08d515e0825341b1209e5048985ff42e3a087ce0c2c24b5dbf18185ef82bca1418e21f6b0475833ac15d623bf049582cac3e560cab0f1585bac3fd61e7b0b7d82bec13b60c7b0efd8326c69c2091966fc83463e50b4a190f15834ac2e5608ab0555824ac16561f2b065585aac1ad61f6b0b6d836ec3f7609fb0f5d87bec13d60b07065d82dec10e20909043a8d3841aa2a08504f2a27c412920b2506968358c3dc67ae70bfe68217f85216c512a0834b3fe0b55bd4dc482d53be0b17d106b367c162ffec5f90eff8329c17ae168f0f4f87b7c14fe167f0b7f831d597f2f905178887ae41a0ae5054582a2a844f818b05c18282354a04209092be885babc60b0c710fb5a054419d58305e682833ac3e56166b063d87cb413121fe0e682c29c473a20c89053d832ac3cd61fe0f282c5ad4e61238cf0f06b4413f20b17ff70fc85ad4e61238cf0f0683055220af1058f67ac4161a0ad1058aeeb27e3220b16a16102827c5fc0a9b710f157f8161002ac090fb5833ac15d6092b0f95832ac19b6166b04ed831ec193686055502824630c0b0801065687d74caa20d1d0b0caa8162c820ce9047485f843d12098904f2834b41a261724e102c2004195af7f94202824242dd6092b0fb585c6c18e2a4050fae995441a3a241b0b0c690161002241b048c610162ffe178922e887d74ab7a178b04258364c10a6168b04198a08463520d6f27f0823ac19d60aeb059587cac1956086b0b358326c42ae0d18fbfcc78ac2e56092b0f95831ac3ed61fbb04f5831c412121e490b2485f849f120d2ce5fcc5ffc18eeac290582834341b72de98f1fcc5ffc2faec5f90bd360fe63f4e8719058282ee4d13ea998f6fcf4c641711adf9846a823839bf30cad04849604484220d2d0ef6a75641aba17fce2fcc5ee42f6ae1f8fcfcd381c8f3ae1f8ecfcc7ffc8f3a0d26f4fcc316c1ab656a8e4fce6e25229189f98bff87ffc3dfe1f7f0bda8779bc3f30cad0bff87ffd05f20aed0b7687bb42c7a1e6304b185c9c114e1ed706eb8223c193e0cdf0fdf87bfc3efe1de70f4983724544209fb0495878adc5f216cf4198821dc4f822940f17cd7d8c10eec0b90f1f60be63ffe80f90f72b4f45f1f20aff056b85c3c3e3e1f5f05df8279d4af27cb71beb823241592aa98fc7cc5ffc1b9209c9598482e9c10ce0b670fb385b9c17ce17e704c38339c161a0b05538c603e70272a17952bcbc5e5d2f2f9790f49bade52ef21df7060fa9aa43c9d9779c3bcaede414ae8b79047361de6122e8b7906336ede74d52b8a9058ba2de3d6f30d0f05afa9aa4119d8b79dabc832b522f215e506e38215c17ee1fef056f82f7c16da08ed06a7bd5e4191a902914f0ad0a3eaf30c8d52ec6d5e78af2822941988353d22f1a579c58caa5e38af309774198878dbf2f308010420831054d520d46f4bcc5ffd12f1a9798fff85c3d6fb189798f47aaf63e2f30cad04f6857b5cd519179cf6c8203dc3b1a1798bff87ffd34f215e506e385f1c10ae0a5705fb87fbc183e0d5f05af87d7c13be0bdf0bef8239c3d26da790b50a7963b4f3c1390b5b669e6100217ff0fffbc1e410820da106c385e1c2c8e16c705e38789c1a4e1f2705538369cd38e1e930635859ac12d6092b0f9585aac3cf6089b0bfd8d38418060827543c82814130a941904236a1e6eecec0b90b508211be0f317ff5e9caece529720ba70bd38219c18ce0b670bb387d9c2dce1ee70af382f9c2fce1fe704c38339de9728cb9495c9286527721f5d041e8d3843cf60d7b6154824ac3e561f6b04f5832349f3d93b9ad73b96e4558e0c030401bd6e41256171b0fdd9dd9c1af61f2b0583b32e3eb731e7b04838a3858552ccb8f2dcc32b412dacab90495879ec2df6090764dc8de258552deb8e4dcc20043bf617fb0f9585aac19d6089b04b5824642c821fc114a4831c3bd7308d506018200cd5963cf93bb3836f471aa0cfd054687c6c11361e13048982cac3e560b2d05dd8276de4d208cce55cc32b42e3609fb068c85c74180592b98f1585cac1556092b0f9585aac3f7609fb058382dec69c2ccb986468f3e31973c0b90fd37d2e6140a09854a0c87e9b2973))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16ab0635835ac3ed6171b0ef582465e54abf2540527ca961002d8256952c8b1c483617b0f152f6094519274811594a5494d5a23e51565288b1c462daca58400b609412121ed10b1288944195ad8250b8d8226c12561f2b062d8356c3cf616fb74fc877ec10f20ae90fb485fe43bda30df04618c1842ff980a584848274472adbf25846ab60941a3209190bd4836a46f36092b0fd5831ac453597258fffb60943c560d2b0b9582aac12560b2b0f9585aac2e3609fb0f7d82c1c16f631011a7083464123209ef0656b60948da20ae90fb4877b42e3a0ba90bfe833f42f461e25139d65497b04a6ad11f2891b4462021f1b044d82cac3e56086b0bf58256c13b6812505628c14c18a209e505c4bf3c42f618125ec12824242c4a269b194d678962ffe1fff0eff8329c17ae168f0f4f87b7c14fe08ff1c67ba894191a8424fd12c5ffde209ba258bff87a3d8bf20c66f512c5ffdb04a97c5067285b9462021e9370fc8241c160e1dff065382f5c2d1e1e8f0f4f87b7c14fe0be7049587cac719e1f6b0b95a10944f8281450638610962ffe0c774062bec63b04b1fff5ea287d7bd04b17ff6012ac5141b9209c9328482e9c10ce0b670fb3b8513804b1fff067f82bfc124e0cd7058785c7c2ebe0dbf04f3a95e45d921ec9506265f162ffe1fff4fa287dfc11fe0cff057f8249c1a4e0cd7056b82c3c2e1e171f0f8f85d7c3ebe0dbf05df8279cb20ea5791764b87e4176abf45506285a856d8ad1c50f1585cac1556) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb3a505d38219c16ce1f670bf38261d53321fa6ca32c5ffc3ffeb3a555d2b0194174e086705b387d9c2dce09e705f385f9c130ef8f975128323507f1e065fd8c832350451c0658bfface95574abba552bcbe3e4e61265091c67b17e5d44a1dff065382f5c2d1e1e9f0f6f85bfc181afa24ddd2ece95174aaba57412a4e93574b1fff71fc82b5b174b1fff5d1285c3b674b1fff58a282bfb274b1fff4f12a4c658bf20bb5067f8249c19ae0b0f0b8f87c7c2ebe0dbf05df828fc117ea0c50b50878341002d8254b92b5a943eba0bfd1beb877f43fba09fd1e9f879ec1af630cf049587cac3f560c6b0b8d8266c13d6169b058385865ed4ad2a504847da97b04a09f1145775a97c54a3101048387c1c1256) (ReplayFast.packedGroup 2 0x15cca0ae50b728bc44b20e97c50ef4a0cc4b4be17ff573282b942dca2f112c83a5f143bd2833162fc98d435ccb8ba570fc85ad513f2d9f94a328281411ca0ce54be283035b4cae06552bc769963ffeb3a504c2b099419fe0927066b82c3c2e3e175f06dfaa6642f6dc2658bff9942538cac5f97ea2831db38cb))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [0, 12, 36] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 0 (by decide)), (m.bitC 6 0 1 (by decide))⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 23 0 0 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩, ⟨(m.bitC 25 0 3 (by decide)), ⟨(m.bitC 25 0 4 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩, ⟨(m.bitC 34 0 4 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 2 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩, ⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 1 1 (by decide)), (m.bitC 2 1 2 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩, ⟨(m.bitC 18 1 2 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 21 1 3 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 1 2 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩, ⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 34 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩, ⟨(m.bitC 38 1 3 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 61 1 3 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩, ⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b60 : f 60 = true) (b66 : f 66 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 54, 65, 77, 85, 121, 132, 142, 155, 193, 200, 215, 251] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 215 ||| 2 ^ 251).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h54, h65, h77, h85, h121, h132, h142, h155, h193, h200, h215, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b60 b66 b71 b77 b96 b100 b107 b125
