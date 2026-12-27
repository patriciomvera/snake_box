import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 88520417992845) (.fork (leaf 97316511015053) (leaf 114908697059469)))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520954929301) (leaf 101715094462613)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 12550660251)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (leaf 127548389367904913555996806)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128105521160359)) (.fork (leaf 128104984289445) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (leaf 59927477723179)) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 100617327796375) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 1630279) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 112713566560397) (leaf 121509793849485)))) (.fork (.fork (leaf 121510062301325) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 113813078204559)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 117112149942421)))) (.fork (.fork (leaf 121510599237781) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 119311441748119) (.fork (leaf 122610110881943) (leaf 122609976631447)))) (.fork (.fork (leaf 118211661586583) (leaf 135804116164759)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)))) (.fork (.fork (leaf 147498100659037338227769512) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 66528440279095) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 66528306077785) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 141304358985975) (.fork (leaf 140204578889967) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 154147487882384119948886206)) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (.fork (leaf 4227345) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211027) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))) (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4309359)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4456855) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4555241) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4407803) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4407807)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xaeae0da455b83b181dfe07a507a703f1c0fd20fd730e52295814ae052c0296815f4c3e8e21a02f3596b84a7a15d50ce2e0da455f83d380fc807ec30e52295814ae052c0296815f415ee07ca43e021ed9b7f805c902e502e581f9e87e6446b022f808ec87044382a1c191bdc06f8037d01cf8c1f68e3f038d044ba9244253d0aeae0da455b83b180ec80eff03c081e941e9c0fc703f201fa41fae07ec025a9872914ac0a570296014b40afa0af703e521f010f6cdbfc03cab6fe1156c04d5142196fd5c1da85e106f7166110e7c05c902e5044b82d88ba3ec1b48ab7076303bfc0f4a0f4e07e381f900fd20fd730b8a15380b0a0586303718369156e0ec603b203bfc0f0207a507a703f1c0fc807e907eb81fb0b7f085a830cf01ed9156c079542f316ee10b9205ca07e7a11240b420bce24ad38209d9ac140418dc610c306d21e550ab0055a07db23e990bd060da455b83b181dfe07a507e381fa41fae534307e7b85e10b920448306d21e941f8e0fd702d092569165e35c44396a22f80df407c043830ed4470c61f2ac1b48ab703d283f1c0fd20fd72d033c13b06d21e941f8e0fd7307216fe108dc60da455b83b180ec80eff03d283d381f8e07e403f483f5c0fd8613530ac81ed90892614cb7eb60da455b83b181dfe07a507a703f1c0fd20fd7309f01e550890614b42f0dbb8b06d22adc1d8c0764077f81e040f4a0f4e07e381f900fd20fd7063739aeb06d22adc1d8c0eff03d283f1c0fd20fd706372eb082bab83691d8c0eff03d283f1c1fae05c902e503f3dc20607b67092a10c4089060770f2b057542aa98430c1b48795426a817a00802e0da43b201e041e9c07e403f6016847376495a472ba1cb91bdc0df7037b01c28a70ab9b2094d05e6306d23b181dfe07a507e383f5c18dc5550c06560da43b203d380fc80fd703f601124179d6fd60802894f4338b83690ac0056203b201e041e9c07e4037b01c88082884f63f59094f4338a193417ee60da455f8158019ec067c6e1360da455b83b181dfe07a507a703f1c0fc807e907ebe06e8200a15d50c08e094441381358136c0eaf03ac81dd00eec07a603d401eb81ebc07b003d897d18ba0684ce026802bd80af81587478fa1ab91abe86b04693834b81a5e06b6035e01b100dd4069606c3037181aee609d305821122e275762cc146079d4533182a10c601812305307aa8ac18b2d2294582900b9ced120bc3497e2ac058731dfc0b2d01e7c85328a3b0ab602ad0445c0f3a87a2692faed8017fc23ab1e7d040144a7b800508240896044f0227c08a204b803aa01d601d8e0ece03b681dc00ee2081f2fa360818d17912e82baa11b8c0e28431303b2112008920756475b213400aa975ce0ed28b962d568a0b85b916dd6c0dc5bfe42d4606982baa133809a0057c2ec5da9d82bab80c5126c055602f316ec19b44555002e4817281dace038302da31bb019418110ce28eb64533011d90e0887054383237b80df006fa071701cd40e7c0e9e073381c680e5a0b2f02d8a16f916fc85a205ef82f9c0c2a8600467f2188017dc0a1e428622e39155e0c970a010630301903ad914cc112e48fb04768b0add0f83ab21354c02a86303003a17240b940475476b21c110e0a870646f701be00df40735039f0399c0e5a112e300d817a700cc18110b5ae0fa0c0885b045bf2168a9cbd80441d6c8a6630052daa82baa140418dc05553002a2e7808ea8706437d01cb5df7567010bc2f9621dac85ca16598efcdf39d7ff90f080fe6bb1322d002bab7e4cbfea852d02be97d19bb965f3b1fdf05756fdfa17240b940b9605cb97f14bfc25fea43c497f983cd415d5bfca8479077321342fef415d5bf865fde42685fc2875381db0be861daab09e84312fea215d51e2c07f103cd37f200aac5d731eed05756fe723c1c0f2c8fde42ab5f1daf9197f29bae60ee6bf855fc74b2d01126fe0c1ee51ddf7d0e0eea07adbecd5f441e1d5f430f3107f82fa18feeadbf1772cbf3c046e2fd8a3b5c0f1007f007f7a44010f32d8ac06df36af03dd42539bf58895e03aaa179add8425390ce0d84f6fd2a15700aba07e28cc35bb042f0943750bcc044903cb0f279f18c1001180e840d04d78136009b20eae077381dd40f4807acb6a509362fc1211e41d4e077503c003c1c0f145f462fc3a2e58ba281e1ab55a584f6ddc211200bc81e1a0aead84f421897de114ac0a570296014b40afa0af7b685040042baa301dbec6840d04d78136009b20eae077381e900f5807ad2fb316341133c099f02be5da082e502e5cbe883d5abeae876503f101fc00fe25f5a42e502e5cbe883f7ab55a5ba042f218a28237176d00890088f285912f3c982649852bff81ee1be460c6e2fa3a17240b945f1d1fdd5aad6a75057542bedc4a82e6815d50b6c5f1d42be17ce90f5807f007fddf23ac5607baaf9b21e900fc407eabe4705754603b7cb50c18076503c103f9cb56e05551edd05756f9397c8db7eed8ae02aa879c82bab613d0aaa05563e01057542aa81558b09ec9850f5bda2caedd1613d08625e4e42d401124089004450bffa11040dec8def437ca37b80df006fa0382038780e2a0e3e072b839981d1e0e260717839180e6c070c038e8564cbda25efa03cc81d540f2d7b3a129c867042f317bb917ac0bd7076b81e200f5807f007fd961483dd41001bdd25ec6420503b7af7441d96f38c1001129cdec6444b81130089a075a6ee7831b8ab9c54d805072141909bc09de2f52014481d6ed87103aea2358505edd8a149f07a403ca2179ac3dd7b190bc222b902f303c780ee41f6d46375d7082002301d0ce0deb1460b832bc0cb00f1707bba3cd90cdc8c6e0378237991bce8d27069781a641a4c06b80356a2c8af4a97a481e3c1f6d463715738a9b00a0e42832137813bc5ea04299022f83db05dd742b41dfd828901e4509c009bf2ee88527c0f248f274298023580ae2293e080088172aac3e7682002253dbcee079c2aac136f8127e893e447f95540bd02040e42488247c0f68c65f6e9b158e84a72253d09000906025823d9d098804ba4a7e017d0aa7c1001180edd7344d78136009b362ae08008575420403db918dc0b2f2eb881448bc9e8bce02d087b65bcb084c40235174d80bf40fb745c7a15b413be0c8e028321ad91a4f538e129e86044326812e929f805f405bfa187419fe191aba663e5ab5fe5e4943f6a2e580bc96436bc2a85010f6d2223c08804d19037b237bd0df2d0dd260992f3cbb7850b22ee5964091bdc06f8037d136f8aab04da226d7859610e080e1e071301c30127e893e4ac9823fc123c5e2044a7215d50988046a0258377183ed376fe129c894f42baa12e929f8097602fa012c1130eddca0563057e91681304c979e5dbc285917838930a1ee2129e8c6e14171743c1e5e84d50443821fc3d9286f646f7a1be51bdc06f8037d01c101c1e0e1e038a838f81c4c0e2f072301c300e3a5de742f0975c40a240f866e9981f31a5a207dd42ac174d8125c04ba42440947aae715360141c850644ef175c40a240f864270026fc293e07dd6ee881f312d3205713f5904450bffa11040dec8dee03823b948278013c4a2fc14c80a600eb76c38875d85cb5b7f82baa131015bc14fc766d094f42baa25d80acc04ba47c3211aaeb9415f90c00856c457d07a945cb5bf782baa2678133e04d02ed9a1e65ba296bfebb5c87e203f501e51ba2942cabb408c074338232bc0cb00ede078b842bd0d5c8d2703781613d0cda8c6e3e01094e6c27a10c4bb208448044792f3c982604b043572349c0d6c29102d56a2e5817fd3492b6fc8f1e03aa81dc80f2c0bfea4bf0ae629f9057542c501d981e0c0f4f07e301fc80fea5d7c4268015f41e5cda00b7f55c4a2dfd368050aea85562c27a10c408920f6f46375d0f829919d4aea6894fae8a975a91fcc0f2e422401355a3fc253db09e84311a9d21120088204450bffa17240f30879a037b237bd0df28dee037c01be80e080e1e038a838f81c4c0e2f072301c300e3a15932ea3891710a6408be0cea2a0e508d45bfb0975094f42baa289c0a245d3303c934b441e4edd36025d253f012ec05f42e95a9b901e4c8ac776eb05fa0235012611744a0bd0a6008d60a7e217e815cc497c424c3b9284a725678ba3e04b043572357d1a4e0d2e035b037180a0cdd13141d094f42baa131015bc04ba4a7e015f90be80ac713720f26877321122c27c1001180e84f00278d69c820021798aab055ce2a6c024fd127c85064507220dc0852554b081d040142baa181109ac09b604db8137009ba0eaf03ac81dd00eec07a603d403d780c200c262e3701e75b9545c4e42d4031b80aaa046e2e5f1734c1e3e84d52e70a17a0a6860f5745cf5cdf879f214cae594253d165e164346f70385871be3b84025d21e81a5a20f4742b93b64975821798aa8885c902e5136f8aab04da226d7834b81eae8dd724ad3552c920296150299014c0127c8f3e6e3d87a084a7210c476a80f1f42f3136f8aab04da226d7824f9aada3b8e09615cae29a183d5d173d3d5e0bc259a95df481726e32c15380b0a0586057f81608b94407aa4637bb9782d417270b35285e111cc224dad03c17240b940f5767aba10c476a80f1f6e4203cf98a3abb8b44bb025390aea8c6e02f3136f8aab055444258224f91a5c0ade04c73b168637017989b7c555826d1136bc127cdc7b05e75c7684a73614c779a84c62ab684b0832681e81769e872246f70395c1d0e0c763db35c4e42d4171910b0a5abd2cd4a17240b94171b27ab8f5784a7a5c6c14cc0a17438c21c691bdc06fa070b01c182b265c5242e48172811de8f5742350e51425d566a50bc205e62e268f1fa4c287aa826a8223c8a0e285e0802857543022295814ae052c029682bdcb84a84d604db026dc09b80eaf03ac81dd00eec07a603d403d780f3a87a0479f304d4b85a07aa45cb16dd5156d14a20b500449050ba1618156c5abd2dd9a172a28ed70811d8e07e203dab62b2859570710eb0079c6c575bb1ae0ba1d941d9c0f6e6d5a5bb78200a253db7fa8412044b02278113e075403b883ad90ebc875c6e0016ff980028449026a89680b30885c9023b21c1122625c620b0c400124c28769ac27a10c6da1417d137241fb9172d68aa930a1f9a1d5c07a4b1cd094f6df9225bac27c253d0aea86716c27a12e4156e0abf02b0015881d8c0eff03d283f1c0fd20cf6033e16f090b940b9607e7a1f9914cc5bd3452b814b00f9487c05fe682358b576c0022d29064d05fb94930b3e6872d647e08014b3f886fa2468136bd1cac0ea602f301a480f2a84d50b135bb842f2017980fcc87954533013547376112e1cf62f49acc259ee876701ea01f8e5ab2b7415bb06cc259a9875758e68200215d5b74a8816044b01da1b750852db74f5ba62c56075a8280bc6a82bab6e750a02052d1e3523b380f0407f1b2295b98476701e080fe259021edd5b936cc221d501ddcd8ac0f0b5a2a2dc0b6e3d0ea9672e0800894e6dc13671908f2047a047b01e240f1807726465a1538aab156a21ddd64b20ed20785b24505a8b6eb05754268015f40eaa0f2e078f01e500f320f1fb55b5b51286e96da0b6d45b4d03c823db80f380eee03ad01ed6ca2413580f5126160aea852d2dafa13581d5e077403d301ea0ad363c7eb21a04004603b6455135e04d8026c83ab80eb00ee703ba81e901e9e07adb1a107ac03f807c34b57c1e66a1ba5b4a43f150b2a5e796398930a858a076701e080fe258f4b56f5afb42d402e58b6645b27426b03abc0ee807a603d401eb80f60079d6cc22223c0bca3c7e156e0ec6077f81e941f8e07e907eb81ed9b308888f02f28795ad7f2223cb6345b2247ff5b10ad88217a80ed8078903d681fa00fe25b110f35089603aa01d601d8e0ece03b681dc00eac85e5b30905e5b2770c07433834374b5fe5b0446578196019de0ede078b83cd951ca19ba979e4c13285b142c8b1cd640a1ff7308e1edc079c07bbc98593e496b701ede0f6e03ce01e740f6c0eee03ad01ee80f708f6643d923ad81dde0f7603da87db9089017ff437b21be51bdc06fa038201c302b2605e62c9da17283db01ee6080284490b31011000888088f0b2d05c6c0ed00fef03f301da40fca07f803c283e190f520414437b21be51bdc06fa038201c302b265ac1286ed92282e505a6433a83fba0bcb196e156c8e621a5cad3a2f429705038c367c8b8056ac8b5685aadb2290b962c5607edad58017983cb5613d0bc8044a0fdb040042baa1338133c099f0268015f0b53a8ece03c103f1c080a040803cb3613d086243e2129e86716d2db6a110ac00562077f8561d0d5c8d5f6c398349c1a5c07c04375037180a6415601dfc05a6159680fcf464701f2911ac9bb60802894f6d2f8561d0d5c8d5f6c398349c1a5c06b6037501a581b8c15600b4c2195959680c8e031e8afd908621a122c27a2278113e045003b4a1d790eb88a5e09d6a1c110e0a8dee037c01c881c7e594e0ea807726c27a11225e3d694508f20754077f81e240f180eee43b922ad892db2f162b0e86ae46afa349c1a5c06ea06e3168dd0ec8078103f601ed90f2a8ab605330223ca4be91172787017840bc8158307e7a1f990f809142a6bb49852d1627adcb09e877103b4a3ad9222e0a66165a0560e000c1d583edb613e0aea858a076783c180f0807e407f316835099c04d002be0561d0d5c8d5f4693834b80d6c06ea06e311971b0e615601dfc019550cacacb406470afd9086313c6b3dc85e12cffa1404b40a05e629a182f1a95c41794512a8f2e4218bfb287972112272a567f5126d19720bcc3cba0aeac7d6100291ddc91f807ca47db21f01739e3e9a0b996162192c09ee06f701c88294415d5b39687812c7e0f1a90f2a8501055b12614b1fa87e643181224c222e844a0370a37193d4a8d270697017a40d9406dd06af8301955029e9f42a882a9c0e5c8fb647d3237dc125c09162f273c6a64c2967190ed2d9c4b381584f6c9121128b38258fcb26b58fc0ead040144a7b613d0822089e0228963f078d485012c7ea18c091261117476b21b853cde0d27059781b74180c8bdf0f6421731551c10050c0889b604db81d640eec0f4e07af1663078d4c98503d522998b1f80f1f455b01354142e8718438d238d91bdc06fa06fb838580e0c070a02e7017a0836410c4b30a079d6b4d8a0b81e3e84480f5549852e37040142baa181114ac0a570296014b4b2d689b604db813700eb2077607a703d780f40879d479f304d4b2da971b44479651078fc14310c6163aeb25c59432cb323b3c0fc9613eb298584f43c081fb00f6c879543e021f29b28807e66ca921618b1d68630244983f3d179c08be05cf02cbc848d63ad0c60489323eb03f3d179c801a0eacd94403b4a174088bed262031802f39582caa6e32dc10c4b268593b475b21d59089229cd6c978769ac96364d5539a8c9f232d81126c9141e6ac8141ed90f2a844914e6a1f99193f196e126c4985b2570f76b21904014f5b9648d0824077103b4a3ad909ab0006b24363ae0ff164520c60584f43c081f900fd807e643db21f01156c04d50f3d9224c7e7c31be32dc15d5b204590c47b7214b40aaa0c6e348958f50ce1498502baaf1a90a58052d03dc358a1b1d684311d9b9f6eac7a15c89b1f249852c7e16588f314e9b82baa15588ef8bac2b1ec85a81d07cd1a822487ed9d07cbc082baa295c0a580af72b91210c4b1d858e9b1d70449a1b705d029315263831b0327c539a5962080085754603a103409ac09af026c013640eb00ee703ba81e941e9e07ad040781828b1a0852d03ce36328b09e8431b18158c56c6501e71b09e843106372731ac27b631c0bcc3c7a089405e40f5358ab2c27a15d53dd8a7cb5c69057543382295c15ee1eec5472811244f962e2954e6a1ea5872086dd46df2349c1a5c06ae0369288d85cb01ea50893613e129c85754280814b4b0fa85c902e502e581eac87a96c27a10c4089004410bffa3c790dec86f942aa037b80df42910438201c300d6c8d6f435c2564c1a4e0d2e069781ab81afc06da06cb836f80d58093e6aa6812c1098804c60262853f0148e282f1e7f057542aa9fdc82baa1d881dfc07e203f501ed50a5a585e2f1f0d5f55ea158382bab61b10dc28d27035e39da82baa5580b0ca8576032081465230b6152180ed4df0306b58690d7a869506cb585583652365d1a4e0d2e037085582aa242d9d16cc8598929938ef0aeb3bae194f0ace0aeb571f430025540ab04253d0ce2d72242f5017b00bda05ee05ef01db00f120f1603d681fa00fe20fe607ff03ffc0cf457ff6c0183dd9179c581e42f301e69156c582b42baa295814ae052c07cf21f1509aa39bb0897450182bab5ff9afd485510553844b91f7e8faf439f224b8122c0dee070784a4a92f96061156c05d0293115f107fbc15d50f3485562bff214b00f8a85d0293103fdd117c0b9e0597816f91ccc8e6746f701be00dec073e0396044b8b87415d50a5a0c6e02aad75da4c287f8abe4218c018dc1117431b03dd91b8c87f846970357c2b0e0bce02e815fa80f3485e623b9349880b9257711fef0ab602d095f8d1bdc37fd459b15dfc2d9418111c1e0718072b816c90b340b362bea81855af9a4932428722458161e129a08028e7e43a0a1be00dfa0e76037e0604c5df410050c0884f903170599c20a55d741eecd7622b9d5778830222cbcaefe57906bce016c9168e05a42bd4a2c3caf608dee039f0dff50c2a848a027501759143c95e80e710604438c039bc1d2c0a1e42eaaef54ea2c181173762d62430aa12286ffab54306f704ed00e300e6f24a3218842eac44b97376912e42d701cf91cfc8dee037c039bc1cec05d642500bbe8200a19340b608b6742d2044b90c72073e43a0a37b80dfa0e66074781bf00b7c85bd4e708646872ba1cb11bdc06f81bfea1ce00914175aa4be3be91e09a3fdd0b920b9603fc22998165e05a124ad2395d0e588dee037c01cd40e7c0e6702e2a44b80b7c8472766b05e1292f8f04d172c0bce0ff105012b9d9497c77d255581dcb8f1a91fee87f842e482f380c08d73c6aa805854127e8b2f047f817591cde8738439ca37b80df006fa037b01cf80e58073402d825c390b7a8c57a72f57360f3505e102f3017900f3487f8423701354ae5c39ae4ac3aefe02b0642410f8b05c902e503fdd92b48b2f072ba1cb11bdc06f81bfea399c08b816fa0ce0d2850673d71b82baa1340aa8895430c01094e42baa19c1ad34855c02ae81578157c0762077f01e000f4807e207e301fa81fac09560256819d80f6ad0b24296831b80aaa05a813e201e51ad6804d52b5a83f390b9405e902e715b6d0dc286e243722349c0d2a0699035b01ba80d400d7f06e781a6020ca065547bfa14c8adc6855802ad01f69ad641f4a0800953a4af0a1888a8a28649420a86149dc0c301d780c56cc0a9d2578577f8062202d1151451efe860d61502105418fc05907d6d0c07457f815600ab407da43e935a9c0cac8655463f032380c1a86220a5f04ebd0f928704446b037b81cbe07350ce3216d4acfc2e7ab59c2e5d3dc417a2968410010dc286e243722349c0d2a0699035b01b101b1c0698303b04004375237591bae8d27034a834b81a4c06c60362835bcc0ec80e8306cecf965b48b40080085754603b59390b140b1602c6018300eca0782078381fd0080a040807b7214b418dc05552b3d81fb5172c05e414e8a1b450da48d27069701ab81b7c1587341d05a82b28217840bcc079642baa11b809aa566907ef359a1133c099f0802a349c0dd43e49083287c185cf52d087ef21728acc83e490f8305754832a19080dd48dd74376276791a4e0d2e0697822b81a6e0d6f0366036fc200a843c1cd8028390a2c15faab843be91fbd040042baa301dac5089af026c03ab81dce077507a781e710a5a0c6e02aa8efe90d6c8d6f435c2349c1a5c0d2f0357036f81bae0de60ac3958b019bec3a342e481728172c0f566aae07a982f201ea5771855c21ead05756b0c23a9c0ecc075a65e7a14b418dc561d2ae10f8a43b5417240b94555c0ed504e0063f85188200225390aead5a6423c811e811ec0f0603c60201c101c0eee65e3a14b418dc055502d4157750bc20bc602f301dc9abf255fd078734ae10b934b420b6c05ca1659811b9f55415d5099c04d102ff02ff8ab8685b62ae82375dabda8d2e069b843c8375237591bae8d27034a834b81b4e0d9e036b035bc141c85b41f2481de10c8404e030010575652895560ab5007726ae0a133809a2043c2ae7017a0ab8685b608328f9243bc4301d1bae8d2e06b781bc8141c8506466fa3379186c0c4f31a10f0e45cf555c9e35217240b940f0e426a81005165e05e91ea0b4e785e9485b045a301688a76004145402a2c180b0a053029e78a0800ef4877d5da88ef782baa134024f415d5a55054e842f30155808dc558e6abd23bbd0a5a0c6e2aa2336889b5e55581df4834b81bae554b0b0a824f9aada421a45f73b3384a7215d5930a07b84637014b4aa88cda226d7936f8aab00d2e06db8375caa961615049f224fdaada3b8e3e8905a82a7c0f1a99b444daf26df153840b9205ca2aac1556caaced55e6aa2234b81b6e0dd72aa6b552cb0ac25390960d55e6aa2234b81bae554b0b0a8ee3849f43dbc0f728b2faa870c6e07b781ef2aa141aa91aae86ad4693834b80d3206e106ebd54586932349c0dd5552e129c84a83eed0d26434c2349c0d3206f00372496986f3c969834b27bb85e752c9820021005129c894f42baa18c0222e8c6e032805c450dc286e4469381a640d5406982a8601ec953088e57439621cb592028dee037c01be8161e0b06037b038581c3e07062a8a2114808b8045e020a212e9108e04c42472010390960893f44178159828d41005129e84754235011a00974841442fa16c98299022f83f9cc90110ac0a0144ff810414382a1be01bfc0e670200a1811165e05b145a3016880828d4dc0c2b0575452b014b41ede07bc2a76a18c00ca405d0244982f395e9c1740a4c4445f43dca17267abd4d54a9ca85d0a4c554d345e754d9869f835fa2bc41af1a7381af609e206480a9f3b9997d52321c0ba82dfe930a792e0d6c86b84693834bc0dc329260aead4c61e35229580a5a3bf7477781ee50ba0445f4318018d83f9c1ee20b920b9605cb952641ede07bc077781ee10f2087b9426a952e10b3205a1a76f040142bab4e59a958854e02a882a9c0f688f675bb7a1254121e5e7208028575459794e78394a1c8a5dfb81ec9168c4daf020a2a015160c05852279b4f3c779c07b45ce78f6782baa14b418dc055526d7936f8a6de4e542a1503fb91ff40798426a951c509140b362a40152150b0a47af339704786a3a822d80fbc855870af0705438321be00df40738038481cb40e8a376744a3217702d84e18c08f087cd445bd4618200b51185eaad45142ac01f79a8c00414437b237b80e0808ef5c31811a80f9aa62f29688f87830222d1808d008ef438221c191bdc06fa072f81cb40b6a05b05bb5216680c544e660802860448398105108d010784a71a37b80c540e5f02dab76a8200a16000b0a0530029911ebc0f9a8f8757a534b440fbcd43945a352cf8200a18110b60859a09cca18b018ac542c020a21bd94f608dee048b4f08823401254a73c1811a8048b0f026a81350134c15934797a3cdc41ac0e16470ba8560500a0dee037c05c390e080e66039b150303914859802cc818554c64862a02340171916ec11da0802860442d102d18273284144a7e018742b208b8708ed52d003fd03cbda79453f342c282bfc2082a80512d401c110e0c8dee037d01c25806c1005129ed3e90820aa0144b500706420a21be80e1275660802894f4583014c00a6407cc47c334b440fbad3cf020a211a0092a53804252a37b80e128e16038903a780df40706023aa117809748cff953706f669be237b86ede8e1ea5e9045c024514f18a60a11e20e0887054383237b80df006fa070b0387c0e12094644a7a125093a604ba4eaa8f8682d82d71d0e5c858506fb8d7050e14bd320c08845c024514e9027328c3f19c62ddb11bfc8585037c01c14820c18110c9a0c1e0cf1231d967621ce2920285858f5f0d27034a81b841bac06f192d3061d27330401430234df008288b46023414e011bdc0700039f14e150b0a3b356480929d80b608c3e0c2b04a54385237dc0e5c537816cd07040707841050b0a12960deca80546f7016149f3410050c0885b0461f016640c2a84144316011a0a73c1005129e8826023e011f411fc078e077321e191e1e84d504a32383d0e148dee06fb81ce80e5d4d720a64ee360c0885a10e45a2efd3d908c3e062b13998200a253d0bc205e405e314d0508f8047d0777a3b990f0cd3430787a2cbc391684d50397258b04a3416d80b954cee9ca8532842db01728a67653340f7105754296831b84e64acaf165985835f58c15d508dc532d452b014b40f2084d5a6593c9e734b057542968efdd0f78f9220aead32142968efdd0f708790537507b984a7b4ae10b920b972979943751fdc84d529828e831500a1041457f816080e0887054383237b80df006fa070b0387c0e12300d424501170128c84943a8f094f42c002c180b0a49910c3e2383d0e10870946f701be00df40e16070f81c1872f604ba422f1d5482bab4b400f72971107fd091790aaa04d5295ba1684a5c485850ceeb1ebc30f88b361a118b6695f6b4b6d66988b3606f70d711116ccbb6668eb42312d402bfc0ab0342d43ef237b8a5a207045cff3b51774d0b2fa5930414437b237b81c1e04a6627a04a58200a253d39168e57439621cb592028dee037c01be8161e0580058301bd81c2c0e1f03833b349e4f3e23a95714ac81f0e8ffa1f25245ea95781e450a653d5e8f5f256a0b0a05861b2d03e1d1ff43e4848bd05754267013400af8057d0ac3b497d0d5c8d5f42f08179017fc0d27069701ba81b8c1117278705600596816984647113c4a5142c7b03c8a3cbd48bc8792452f397083c703bbd1dcc8f0f4eb087798200a253d0a02525b4413011e408f8047d075381dd40f000f0703c501e340f1c527424c2878682d4149a50bc205e6077322ad809488e0f46f701cf8225cbacaa4be0a6602e8149881e1ed24ca237445f89d105ca24499117cf31415d50af8057d26df158782bab3f3914ac0a570296014b80afa0aef02bd02bdca3c485c902e502e58a3f1490a225c873e46f70395e4ad41811139c04600286228fd13dc745ea47c0f8647c71349c7c3c1811a40607a903b401fe80f0a07ed03e623fb92d3207f9045f125584280280511b0811d90e0887054383237b80df006fa0380038580e38073506ff0387c0e8a1593290703cbda1ba5213290a22bfc0b0451ff56fca2858192c698aa4205c62082a09ce02ce4cbe8200b2a4c20a41005129e8ab6142cb266445e00414488f12a000974ca7b53df520167ab8ffaa8d08ef963bfc10050c08841456fca13d8192c17a70a1904014302219c50b1a0b1e03e123e5d1fbe87ee446b022f89b588476438221c151bdc06f8070b0399c2b260b7e4687c513a802147490b140766078303d3c1f8c07f2272a217980ba0445f4318018d80fdcce488eff511a42d41467d0bc205e628e2347241f1c4fd00f2351c242c3013542b268f37508707d027e8079283022a1850c720638046b146eca34018560c08867145fb81968196e0679079ba2ad89322187c4707a1c210e128dee037c01be81c2c0e1f039c01cf40e0c49760b8a0babd0bec0b5e0bab05867fa93b820e7d04004603b461d162c058c030601d940f0407e203f801fd0080a04080607018240f828f96671b944d50ab20fa768c4100487ef5401e158546010f581100436ea349c0dc21117a0c3040068b914581102e078c03bc21de90ba0445f643e81dc9156c04d502f4d14f820022539081408970227020180ba0445f43180319c0ca211174370a349c0d9c06d502cb016e688dd44eca2ac8f5f07eb03cdd0ba0445f56f4818c09c90ac3ea296511f43cf23cfd1e3c8ab6026abfba88e9045082f4291582efb094e433821578157c07a404ab012b40f928f7f43ca22ad809aa426513d3814390bd2474a38f85134288fa3d7c0f3c8f3f5fea402f85579447d08008c07426c013680808080f07a328324a2428d27034d01aa80dba043d030128b0c52689cce0d5c06c62fe905d0222fa18c09c900bce55fb094e44a7b2f3c98264c23286ca16180b040ab602ac9436ca16450dd287203cbd0f5207fa07c321f55927850e546338327c222e966154e6a1b851b8c8dc745ef8349c1a5c0d2f06b381b100dba0d5f06c3860cc2d4c0fee64b7022f82248a6010382a1be01c3e418f23c6223fc097a0987925305d086c104004603b26150c6c09af026d12e983d0c17900bcc3cbe0fda85e4a16d50c342f0817900bcc0f2f43fd01f311f0c84d5142cb264430f88e0f438421c251bdc06f8037d038581c3e070624bb44fba85b142fd1fac5058a16750ba285da3d7c930a1feaa0af42cea16ec98547afd0ad83fd50ad83f6a9f30a09ea746a16087a424c287e5a85683c78930a3cbe08008c0743383419109b004da03d4a1e791e7e8636283f03d59117c5095060321809a1348d27037842a5835701b180db429e702e6ae8f836ea1b791b7c8dbf469381a541a5c0d2f035701b181b4e0dce037701a780d6406bd0362836780dac0d3706ab81b480de54196a00e0cdf61d1a1b750dbc8dbe46dfa349c0d2a0d2e069781ab80d8c0da706e701bb80d3c06b2035e81b141b3c06d6069b8355c0da406ec54fb498507c3341800ba1117e0c6011174b7985be00dc28d27036e85a98b5ec24d808008c07682322c58162e07ed53e6016a50da286d246d32349c1a5c0d2f06e7037988602337a08008c07430221354a03a05d02811326150c6c09af026d01010101e0f5643cf23cfd117c28596816089600f4284e616f4248290c3a09ee8769067061c821b791b7c86950697036781a6e06d21cfc44cf83d481f311f0cc45f43182859a80c218c00c6c07cc542c8f8682e801001180ec45f42020203c0c1407a94b5321b751b7c8d2706970367c1a6e06d2043ba1958379234b81b7c5a9a180e8670460b0305c195c0caf032c0196419dc0cef076f03c5c0fea060607cfa1f199faa066e437821bc50de48de7469381a541a5c0699069301ab80d8c06b40362836f80d5a27c6030121f610ab204e627eb01fe550440f36426a8482913bc04f5303f3fd4802705e102f2017980ff28f365fdb82ada4334301d0ce0cd2542d413e3d182c0c170657032bc0cb006590677033bc1dbc0f1703fa818200cea4f9227dc22ad814cd3c2a0aea8f364268017980aac182750d1a19b90c6006f043792a3951a4e0d2e069301ab80d8c0dbe0b028301914cc4f9804a721738929e07fc42f9012c1131c187e14c2280143f0425390aea8aaf03f029f902fb612c20b9205ca270b87fc8200269649ef64f7d27c2220581dbe4f7942e4817289c2e1daa08008575660f93d590818078c27b2496d875703b9e7ab41d981e0d3d5a0800894e67b4a225c089c4f71455b017a67ae415d50eaa84d002f3122190c600bce22852b0f82bab307c9eac878c2465a1538156c055903b923bdd09a005e6249e418ea7ac9307c9eb13d5a1dbef9720f19232e9203256a0aeacc1f2786a1338133c099f0268013440af00af602be0561d0d5c8d5e46afa349c0d2a0d2e034e81af00dd406a006bf837189e7085c902e502ff89ca44f289b7d4f202798a16280fe8079647ef2173a710d3ca09b7c85e105331395072e28ab62734b3c2e4b6c3d3c1ebe0f1e4f4f01e791eac8ab605333fb882002301d9e1e4f0e426c013641e9e0f5f040783c793d3c079e423282ad814cc0a4720178f3f82e74e52888b9883a71b0173a783c17307fd417a47f6f219a1c1e129a0ba04ee147a783d7c9df04ef9431802f38558c8e5746f70385814cc15935eab1e629de505e102f303c797f6e0ab623d7aac687ab33ba8348885e102f303c797f6e0ab6929b057542a701558154e0f1e43d0b2535122c4e49436f05754603b39e89dae8c0e0304939490bcc0556271f9a448603a19c19d1c2eb0274da17849ca84e6903cc23cdc165e495a6465a395d0e58854e02c2816080ab2165646f701be01e4c86f6070b038fc1cce1d53431e93a7c9d60060d4371237190ce43caf434a834b81b6c6b420802894f430b031fc0f22cea6051fa2dfd139c05f49d45040144a7a118008c20414425d224bd829c19c10ce40cbf0dcb3caf8200215d5180e86706274ab324782696240f2722bb80af205511e150c0683180445d8f0406e146e32349c1a5c06ca036e8357c9cf60c0643012aa050a9c4e542465a3cdd929a3fea0bc2ac3e0b6c4e4527291394d0bc24e542735a18c09cdc8ab602d091ebc5b343cdc919685855d7f2cb324c53eb1855b1232d080286044338a32d8196e47af02d0926440b608b36128c210511bdc0496070782efd30f88e764bd697b59fd90f2ea7241e6282c501fd00f2c8ab602f491ebc558ca1b763500269dde9c18c418ce4e3f912705e60f31217c40c620c670b30a1001180e858a058b016300fe804050204018c1d7ec17240b940b972717a16280fe84e171fbd4e1e232e138a10b0a0ab603cc23cde693d197092c08f3747fd2299809aa05e874192114055b0299a4a7c15d50bcc05562708a3d3c1ebe0f56508a0299892022140140282f38b87425390aea86706528936889b464daf26df137110950191526eea15d8099004c6056f015b80c0086810683123ad1a5c0d3e035f01ba01bae4ded4370a1b891a4e069503780ec6d1bbc066e43188ccf8603a445c92d28ca74378b37350c928695249e124b5120c0605035a01b14127c84587645094e42baa19c10afc86840341015940c00c8eb44c7034b81bae4dcd24b4a1b851a4eec4a080086f146f3a1a540d320d4e035681279501424fa129c86704258219c817cc4db70c0106ae46afa349c1a5c06ea03780371a4b4d36c0306e06ea03780337d19bc9f6692cd1f66222f06ca46cbb367c366410050c08858d058f03f7d0f8488be1bfca581c2df535926ccc1b751b7c8dbf4693834b81a5e06e1037901bb24b4c19c10ce405f0065f123a091d68d2e06bb01b001b2e0db706df01ba01bae05100300335fd0c6211174370a1b891a4e0695037803778199eaa420800894e42baa301d0ce08cdf648fa1bc10de28d27034a836b81b3c06d905cf817e1345c05d244c7815f908300d0702caa10f5194e860502133fb38200219c19a8e067202f8032f891d68cdf648fa34b80de086f146db836f81a4e06950300236b80db20b9f02fc268b80ba48ba642480106009083b7d4213043d83280445d0dc286e246e3b24a11a4e0695069781aa80d8806d8037801bd01b1c0d8706d7934b014ce057542f8032f8919a857605cf90a908cc82e9a0cc20484033721279150e5e1a9202214653094d199a09057542be0561d0d5c8d5f4693834b80dd406f006e34cefa5e0c9858603a19c1182c0c170657032bc0cb006590677033bc1dbc0f1703fa818200cea07f945cb018d80bc822b86350866ca5e79304c98464c1f2623932040aea86706676a15f02b0e86ae46afa349c1a5c06ea03780371819beccef45cb448a83d481fb64b4c15d50ce2cc9303d481fe80fdc07ed1df483fb9995885c905cb829984280219c1402932f50a9c0586057f82ad80ab20aaf0820a3cbd0faa87dd438221c150aca0dee037c033fc922a0722074f037f82d3207cc467f2325c5bf2852a420a8167008b80a0f258f0846a659932e5977c893694e94c5b54038365d0faa8d2e065f9a3082baa15580aa20aa7253a01f7591b61f560aea867051720ed0489cc9e4e5e09a560c2c662e9d0f2583cbd144e0d2702a702bb80aa24a4024c8835f80ddc4bd80ac021f310ce47982172c22e42647868224c2c1001180e840d04d7813641e9e4c8625e58798a5d3c15d50af21e6225d3a19048c3c18c04f981f0e02baa445d0dc28dc64693834b80d9406dd037a0357c2b0e498503fd01fb898ca0c06430125a9855028fee42a701544154e07dd544907d582e4817280ca00fee45330850043382805262da153a629415d52fca1e730fd98a01c0f988f8643eeae73c3eac25390aea8559055781f550fba8cbf02b281a150afc8be691a505e12608930810c6027cc04a7215d5180e85e402f3018c418ce0cd7066b01ea40ff407ee0797a1835156c49910370a371997b04bd00693834b80f988f86436501bd01abe158705670f1d191d815fa0f5807f024c28fefa60f23f1a34fc15d5981884ce02680561d0bc807ee0797aefe02b060ab693370400440bcbc785cb01fb80bcc0f2f455b49c882baa17900bcc07a903fd01fb80fda0f2f455b12644979a4bd007c32560c2c662e9d24252786d912a0fee65ec01f312b00c9820375237591a4e0695069f81af48fae8551055381f750faaacc40497024582bac84a445878383d0e108dee037c126bd1bfc041502ce013a02c648452108d47ad0c3e25ed51c2c870c46f701be80e31244e0a6325ee0800840a979305e403d4cbc48d2181904bd5c2058930a1da20800840c24c2878583fd01fb80fdb298634101fb653a2a2e20da5057565d821d940f0407e203f801fb50f2c85e405cb0a7450aac06d14fec06d2a5d2a3ab81dce07a403d603c790f5285e605cb2e359744879e865fa258a4c2815d50ce28fef03b401f940ff407ee03c283cbd5d6085e602ab017240b940b9707f722998500a219c25bf2161815fe0559055781424224887d543eea1c111bdc0cff02b281c881d3c0cfe648a81f312d32784a0802cb01440f010540b38045c258f12d4996d8858104d30564d1c2c8e1746f701be00dfc0e0e9617094f430221934224887044382a1c191bdc06f8037d038580e6a0dfe070f81ce01d2e074519c6021190c7484e8062b818a894c0c9db42ed4a5d82baa18110ce2864d2595044910e0887054383237b80df006fa038e01c881c8e0728074f037f80e8a338c0423218e90a1009ce0274031580c540f86428901f550a6a054c056381f7519fe4915067f21f312d320ae70a5305810ac9a38591c2e8dee037c01bf80e080e870394811d9962c5a66080088ff024712c15928487d54212924f049fc15d50c9a338c0423218e9139c04e81df403e190faacac20fbb091e024d32c14108c8508027427a1847f81238093cc93c0fab040142baa18110c9a0414423412b050b020b070ac9a38591c2e870c46f701be00df40704038a81c981cde0e870380839180e5207360392011d9117c0f866567018e994ac862c062b0315c0c544a76450ba14a8171e85c643e622dd816ee4ad0453b82a5c0fba8ace922b0bb605db85d682baa1811187e061e050ba27bc09ec053603eea1f310a7a07d54563c9158200a253d0c0886714326844914b5007044382a1c191bdc06f8037d01c000e24071c039a81d241d3c0e1f038b038fc1cce0745254981448953004ba6524129ec0c748c3f050ba10b810be4a9b433c01931035c19c519fcbb69307b060442fa011784dc814fe94ad094f430221934117c4a80031d218b094ecca7b050ba2478097484e602fa015a80faa8987649e023fc24f41811187e16e8450ba48cc5134253d0c088c570315129780c08862c936105754797b2985099c057c24c20561d77f006ae46afa349c1a5c06ea03780371892d285e105ff0560e4cdc9cf6523c12e909940997171f094f4338a12c40be805d850fe21a18332c18110c9a063a4277018b050bc1a691a6e869c4693834b81a5e06e106eb8379a4b4c13d9dbfd26e01f0cc9c80ac18ba742c661658020021005129c857564252786d912a0fee64c8927e50b020b0f0bdaa269c1c2c8e1746f701be00dfc0e0f074381c049428041464cb0bfe0108e07cc42522103993041580448b022980dd48dd643eab26801a4e06950553812c11a7e06bd8f4b040042baa10540914059c0207212910848092e03eea154493f807cc6501a114811bec6d41a8d060443268211967180508031d218a8f44c15d50ada183972fb040044a72253d30f88e0f4384237b80df00e160389126bd1bfc0e1f039c03a5c082a048a02ce01039084849d324ed812e9098805fa0258325f008a807cc64c108df8338a22fc0be8154f19c60261d0bb28d0e0ccb094f4497012500fba84ba44bb022fc0be810ab4aa791ed43eac1005129e85c902e503fb92cb00a66026a841cc224887044383237b80df40e160384bb438513814c4936485ca07f7259621f34596008dd267618ae10c208008401420a2211c169c0496020721058933e89760855b26800f9884f602362a8da4c12a8e830232669829c13546b46354e30f9060e6a7309ce023001670a8dc10050828aff805a7013d97fa41bd90df28dee037d0383c0e1817b530f92cb3165791c6c3cc4864091810b968d0f05754268165886a321a951a4e0699037081bb565a42b98e97c5bcc2f6a3ec14c3a113f0707c1005129ea2f0045f05b9559fa84ba424520fc82e68fee82d41232d0b9205ca92c128cd488b8337d180e8670432f01a000c1a8624194f48d1489729eb81cfe86fa03864958859782f38e45c29982b26ef960e30871a46f701be80dec0e16038347898200b2448302417a63d8418110b440b46030ab24d02a781cfa0802955e420a29bb8717c1001081c8d26469381a680d5460120d5486ad469381a640dc20de7088b832fd714c1005925618120e2a07180287214350a6213ba0de0a0360de3059902cc120e942384ba8370a37190dc88d27069701a640d540d5f034c1e239714b23ad0de08de746970349c0d320d5f069301ab4f11c15d591ea72a21cfe5f964280280510ce1242d0a1c859902cc13188200a18114280280510ce02879920205b142d102d18b2e41cb541ac86fa026a01c19ca2c395d1cbc8dee037e81bd80e7c0e37500f0c0743652365d1a4e0d2e037081bc891d6c0ac519b0ade2c8b0dc603790445d714cac9878e8ae29494706f48200225391b8c86e4469701a641abe06981da7040e93b909d912b260718438d237b80df406f6038339f282b704b08224c77f82baa2a9c0aa21f46197c05f00d0b474b23b712245912885e12461011240bcc0a665d7f044a05334866832b21ba91bac8dd74376a349c0d2a0d2e034c835981b4e06ee06cf01b580dea06f20352816d07902040044a7215d5180e9e06420721094084c0424046fa11540960b9b00264a17f017de0b6f42cb218140cbc068542bc8159476fa5b368de8786e8bfa96a6494706dd82002253990d0847a047b03c3990e0487a2441922089108857542ab3c13a3d80772a43fa17980ee4c7af3d9147a603b9215d50aac0c6790e305754603a17840bd2077242ab0603978268c2e03189e93821885e650aea855602f3024fd7826928e0d5547b3175848519d0e210050c088b0f0bdaa38591c2e870c53b90bb411bdc06f8037d01c601c5e06f9073f85f940a1c885f062f0500a423b20dc0892484a554d2feed46c834de7c62b81c44bb3de9a27421784907e844a23d791a050a621ec81f0f079843c8a14c4907097d2437b237b9dc551dde3bc4786d5d3a15830b19810c4179c04004200a2539129e8575640401e618ef08e574396239791bdc06f8037e81bd80e000e16039f037f81c6e17e503c9256010dd48dd64376a349c0d2a0699069f81af40d4a47d74553815441e4c8f276371a114808a808a68d5b040044a7215d5180ec7d04ac021ba91bac86ed469381a540d320d3f06bf01b840d7a06a523eba2bb80af20aa702a891a058f820b06164f861f11c1e8dee037b01c005228c7d86371a114808a808a6046f012c1081c84c40423810988f36852645ef89bac0c90d32a0b981f7a8f4ae5f61cae8e5e46f701bf40dec073e8f6947c54bdaa38590e188dee037d01c601cae06f9073f85f963b7cb27c8ede8a5f1fe23a1b858785ed5134e0e164386237b80df40718072b81be41cfe2807598f3b8f0aeb0e372fcb4788449b0112a3c7c78711cae9ce0593f0e0f4385237b81bee06f6039f038d8bf2c299a3c6c1001129c857542540159808a82cbd42bf2237d0a431a9e0802894f4c3e2383d0e108dee037c01bd81c2c0e1f020a25b2425d429984e7aab3a09aae83a0aea853a565c8a768ac9b9f2a3bfa5f490dec8dee072b91e050bcd1dfa0f308bce3db30bce561f057542ab0445d1b8c8d2e06afaa898f0e0798872ba39791bdc06fd037b2eac82baa15580bccaa263c381f36129c8575426702678133e04d002be011248ebac76002582357d1a5c0dc6222f07724533017a155f51d690ee48a66743b094e42582efe00d5c95830693829980dd406f0032b31d35584685e1743907985fdc079182baa18c00c720638089729eb80e7c8e7f43a0a37b80df406fd037f01c601c7c0726072b83a3c0e18071d037e11a8c8e6084d003b90efe0428c1e620aeac72b43b9215580bccf04e5d600bce1f18b1a998e34c6a544a72b2cc8e36188446938369c0b6839b0025821155f12c6214357419c18ddac6f603c8b1a95595e4711469381ba8c52410010d5c18834376a78190d3206a523828237d6b428424020c040e820021005129c894f4229012f8082c04b0420721310108e04ba420a24848166c49663c36c6a54200241950c84045617f9a1ba908311b528dd4853123728791a369b1b940f2285105bb6c6bc8f0db1b6a352c10052c6488df420a82318082885a4024c827bc2184100120ca84560aa621ba9105e0d272c6546a4122f31b3c8cc01e460aea864d0c41a1bb11a5e06cc02bf22a9c0aa20f264793a13980ad00a17427a87e71144c0cc70322851c82baa1b280dd4057e432b22a9c0aa2063d079323c9d09cc0568050ba147109ea289a0960840e42620211c097495d908293fbe2aa71e6203cc21731081c24d84e7afede77fa561e091086de129c8670455b815700aba055e055f03b1c0f4807a603f101fa81fac04ad2340119888d12c68853d709ee80f2885e87f6f468603f2a1792331c29984f7407944225017a00b42bb7e0aea85c902e502e584f580fce43f2a11240b420a6610ac08670500a280903e922a9c8ccc2777450f21439099c04d5026f027780f28a786262d058605e73b358483843d831b465b855b09ee83ca411589cec25390eb40eee096107848b63040044a7215d58992854e057b815f015dc05792308a2258112e044d02270257812be0ea7075783b180ecc076c076f82018095805d01e35215580aa20aa703aaa1d811d7c8916231b114288c2646190c050616227b01da9179e092e0f7a01811598804a44707a1c211bdc06f8070b01ca00e7c0e1f0bda8185509f006690fc8a153545e00580075ba285d18fe04de230f4617230b06569e968670833823418180c8dbe48f0c4da8200225390aeac5bf423c812b80ea80774077f83c180f12080704ab918080aac1dca0aea855507772223c8bf8acb32d4d0c074787317590c0a45e9437521bb11a4e0d2f0377036fc180c85754338215440ce4063e03408333cbd8c15d50cac8c7f03bc21544154e053103bea3bdd179e091604970b3100ad004e602522285d09ea09ef5a59067062e7819590ba044e406831136860341ba91bac8dd743762349c0d2a0d2e069781bb81b3c06d206df830190ba00b2e139e05a98338315dc19ce067062caa19d00ce0c5544b198578043480c064301316c0cf7d13fc79742539180e86ea46eb2375d3c420d27034a834b81a7e06b906bf01b840be206bd06cf01b480c1aa1c8227d216a50c503fbe4312814450a4c898f72e745930e3e45548338219d02c6615e0060328afd08008c07433821ba91bac8dd74f108349c0d2a0d2e0370817c40d7a0d9e03690183589f485ac420e820d81a0c146a08ca149a129c8c074338218148aa622d70880030190c04c55f463f914bd0cac8abe06eb2375d3c3406950697017c40d3c06bd0369114ec2d642539180e86706298212b40cec1f8c032b218600b5898370da31e6289d14537463f819590dd48dd646eba1bb11a4e06950697034bc1a4c0d9f034f01af40da40dbf10d203019129c8c0742f8887440b528c3705930146912fc116235cc86ec4697836fc22000c064e3e017c62744301d18fe065648c3a375d186e0d2e3f2d04014302226d8136e04dc03ac81dd81ebc0f3e43d02223e09b410050c0889b604db813701ebc0f3e47aba1e8111aced360ce28fe603fb03f7d1f2ec4f15ce0a325c38fa1c120be206400b320c06838c238d91bdc0df7070b01c29f60ce70923125e861d9e0fe622018f6f888c39c28ce93ec0820021039165c0b3f0b530c7e02c89d9e8244376f8533014c07b3410050c08858e058f03f7d0f848f97452f3ed0917244e691720bac22674bac05d1aba3a0ce086d143692349c1a5c0dbe06eb8195989a00d0617ff06dd436f236fd1a4e0695069781b841b3c06ec21e08655836d211e843b85ac96fd0ba391e5c0f1f07732e898200225390ba0445f22492225c089c08062257833790de086f14379237991a4e06950697034bc0dc20d9e06eb836980cac86554320018fa1e0d12690dd48dd646eba349c0d2a0d2e0370836780dac06d203790337d180e8670434001a040cbc05ba0306a2cb9fca4301d0ce08656432aa18900d00063e0a560cdfa23f8337d34b23c1342baa19c1133c448903400656833821ba90dd88d27069781b681b7e0672033821a04d10425390ce086f04378a1bc91bcc8d27034a834b81a5e06ae06cf81b841b3c0dbe06eb836980cac86555e09b11a117ac0bd717ff0670433a01001180e86400ac3a201c8782860586210575452b0295c0a58052d0297015f415de057a057b90ab487c444382219a11e41d4e078003c501e191ddec2af61db0349c19bc8d26035701bc91bce8d2e034c836f80d5a0c0643012a08885a005f107732223d6fa422580ea80ec703b690cac3b4d0ed808028604466f21bc10de48de646f3a349c1a5c0d2f034c834980d5c0dce06df0375c1b4c06ad0880030190c04c40b2201226d8136e04dc075781dd00f4c0f5e03d523cf90f4085f1141103d5d1e3e88d6026abb4d83b303c181f8c0fe603f723dbd50440f2e4447bfb28e3e10f9587ee076803fc01e140f988f8661a7a10c451ca596287aa0c074338217c41a0c0ca661f6a10c416ae8625839f43dd03bc01f141f0ec2d0141110d883c8c1355d0641d681ddc43290f710ab7076303bfc0fd2432b0fcd1c7c21ea90e890d5a869906f383379875e337e0800880603b430ed819bc86f04378a1bc91bcc8d27034a834b81a5e06e106e7036781b7c0dd706d310f0060350ee8603c301d0ce085f1068303299876e060d4597018942d4d0740603d0ebc86a8337e0c08864d0b8021855272a18ea180e867061d1a1b751b7e8d27069781b840dd80680032f09f1465350e4033841001129cc37a423d023d811ee078903bd30639156c04d521c430d5019be867061c7a349c0dba0681180d06c6065f83bdd09cc120a44ef013d4bd6433790de086f1469381a540d8c06c502a401df509ea120a426f0139814dc3bde0ce2c360433e81ff80ff4c2d02157a349c1a4c06ae06cf81b841b9c430d066f21bc91a5c0dbe060321809504405f1079ba3fe909aa0bcf34a50c07619683fbc0ff007cc61a7b0abd1a4e06e121aa0337d816300560de086f24693834b81b9d0c06180e8670466f21bc10de286f2469381a541a5c06c10363037380d6806c506df0375c180c860242f883fb94338433543409073d0c0a41c4838b0a6703eaa156409cc0a1744ef013d4151e1f7685a042fd2157a349c180e867046cf81b841b9c430d066f21bc50de48de6434a834b81a5e0d9e06df0375c1b4c0c0642f883418839e8ca643028189473802d5e0c3005a950e885ac82002301d86028d2e036901bc819bec0b10306a18680b52a1d00b590dbe06eb8301982ec180a0bd407ce488021b750dbc8dbe469381a541a5c0d2606cf01b480de40cde466fa197485ae0799426a90b801f7c84f5090521398139e125847d7218880cc09f760a800cce13eea1980179e0fae4c3e215a0122c9bd20800a191171ba24fd42cc05ac420e39f8820022ad80ab20aaf2157a349c1a4c06ae0363037388578a191049fa24f9857c8fbe47d7212461574a1b4510ca7360f321656479330ac10de48d2e06df0375c180c860260bb107120e7c32fc66fd0aa033842418207419c10b50429f4370a349c0dba06f0060321a0466fc10010922093e42130a8e9aec85b08d2c905a50de086f14379237991bce8d27034a834b81a5e0699069301ad40d8206c60373037380d6806c506cf01b581b7c0dd7034e01ab4180c860245ef82fb884f0427143ac81dd81e9c0f5e079f217c484d23d5e08621f6e422406450089207b503ad28e5a13383ad81eec0eef03db01ec90be207b942d082cbe123d07f88423099213bc4e4e08028604612ca16340b1c0ecf03c203f980f8485f121238fdfa12801de40eb807c507c7017c41f0e85ce05e739748338b09190cfa077103c7017c41ff4a0d702d082f39070508e0800205f1210d108ed129e867145ef03fdd0b9c0b2f6ff30bce156721739df2c269809a805f1211981d7a0f141005129e85f1210d10899113e0451076b22f380b9c05a1059787e5ce454253d0ce2a8431fea25b152d880bde05cf02cbc0b7c88d60d0c84768200a253d08fa08fe0787a2f380b420b2f0f121c8a84a7a1d900f0207e403f6012d40f9487c042f88a10c2d880fcf45cf02cbc0b4208d605e7011d920f4722a0b0c0aff02c102ad80ab20aaf20c7107d582e01f0282ec040143023062483d4858d058f01f090be20fdf45cf37f9a0ee900040be241e260ea01de40f8a41df1f0f0ef607cf01f35179c214655fb0671433e81dc40f1c05f107fd2835c173c0bce584b0c0760009063c839686050338219c81a0c0649194d0c074306a1888838cc1bd838907d1429a27c684a72301d0ce096474683026385856329a0800894e4302219c5112e044e075381db0100c0406075f21d810eaa89c702cb010f44f8cbf76449f223fc123c0a8605e704eb50e08870546f701be00e7c074c20cba37f8225c0615433525d180b342faa767f073a039f01781225c0b3e157ea18a5193c16e60d0219c20800894e423d023d8093c1dca0800894e4603a19c10abc0762077f01f490fb487944547a15210922040e427a224180c0a0a6e4c19893f833821a28180e86704683046a0653417c41f9e8b2f05cf022f80b420bce6b89094f4603a19c519bc8cdf4333019748288856002b083d380fc807ec03db21f290f80844920a9a1564155e0fa6555e8fb68603b04601f4c86600306a33381f6c84f5054ba1ca10e528dee037c01c601cfcfed2080286046094a26d8136e04dc03ac81dd81ebc0f3e43cea1e810892412e050ba1c610e328dee037c0edfd1c7e056a47350c0742ac82abc0f44aabd1e8f040144a7a301d821e8826023f01e381dde87794b2d104690ab20aaf03be2aaf43bf50460197e1df23dae84e60393239391bdc06f8039f01c64225c54fe180ec0ab03da81d681ddc0f6f03de03ad81eec07b247b3303fd08621f6e54e6a189200ac301d0c08c0ad03da215c4815e0cbf07b3b02c40c1a8616206c8173811ac40e70ac984eb50e088dee039101cf80c2a89f6064b052a83022385d0e18870d437c01be81bee0736073f81cc80c2a85b502d1032582e341005165e0b9e045f103292b268e164386237b80df406fe038201be408ec88cf81730401430224ec56bb207044382a37b80df006f6039101ca00e7c0dfe030aa27d80a9ac0b7020a21239e5bc10050c0888cf042f014a90c5416c6180e86247fa30cbf05570f678603a333a00ac301d8116876e07f303ffc0f8a8f9e4224902790ab20aaf07d7aaaf47dfd0270197e3ebe080284e602b4100a10ae204f5050ba1c610e328dee037c01bd80e500e4e02a6a29fd091c9bda0c0886716034219700ee20f8e43e82112480ee07d942ac813980ad0053d4393239391bdc06f8070b01c1547e4301d0cc0060d466701f85155e0571027a82a5d0e50872946f701be00e080e1751f94048476781f091f2e96622030832fc3ea4156409cc0568202a04eb52b268e164386237b80df40718039301c92025c1c110e0a870646f701be00df40e47072701c680a7a8a17427a85369ff590004801804491fe6900a4806c07bd45e7017385eaa912e439f21d051bdc06fd038201bf1cb14301d805e07be433001835199c3fc71efd13ad4f3d240d50c720638028412588e3e401a8200a18113f160a174bd0a18b009ec112e480901cf908288dee024701c9880d5005d0ebac0141d6f0c07600801978306c1398206a4eb6179c214641030c07431205a947f80ff460ab20aaf200421126002c301d1f1eaabd0f910bce09d6abd5522621c120802894f444f0227c08a0075c43af2112408e887044382a37b80df00722039f038fc225c1718457f81608149e8a0f146f040144a7a16040b0c3fd3444b0227c08a00754076381d7908923fd14603a32380c4805294306a39190cc006f80f62a39f88974a10cac9c11247f9a564e0ce08681034005ab4653438590e18a84306f701be8507c1ef60ae204f51dc117d582f4011287f6e2cc42efd07785fdc0f0e8200220bc082c28ba2ca210020bd0333f2f4521463cf7333f489724968bdac44b8bbf4291c324c10050aea860442c5016340b1c0b1e058f818500ecc0f0607a781fd8183e06121fb60fd8114ac0a570296014b40afa057a057b83e5d0f848f6f455b01354179efe4e189c16a67f148630088ba18d82ee406e143f72349c75bc9ba60c9a08d61fba0da14275a07ee42f20fdd51bdc0e0f038c03a1c094c863a047f82458143c87d4426f032fc3a88337e1c2cfbc608ba0474438221c191bdc06fa070b01c25f60c17240b940b9607efa1fb90bd004d51f96a16c10b0a20d6422f35c485e7815d57ea484ce02be0561d0d5c8d271a3fa1ba80de0063602f20b08c32b4fd0d0c600c6e031b03dbd0fdc8ab602d92395d0e5c8dee06fb838580e1417b57d833f2042db0fcfc09aafcea0a9c0ab61662ae2ec0bc8f88e7e6e85e41f9687ee82baaf04d5baa85510af001f710c04892e05f70de70252c253d391485cc039621cb96b8286f806fb8399c0e1404a64b26813042df4253d0ce28fdf56578b2cc7d6e3eb15f66a1fb9156c3ee81f77a37b81c2c0e47039d03a787d8287084384a1c290df006fa06fb81ce01d2e0e560397016c97de2848802eb22ebd17be05f504c30180519fc866545f7017796f3c068e068f814d80b12850a6905094f4e983ed48707839bc0e7804a64244024587d961f522f6a89a7070b2385d1bdc06f8073781cf01cec074d1842819c517ee0bbe42ef224b80940066a42eb219e02fb4253d1c2c073a1b5204ba846b017347670ee361ede960d4e63057545fb833fc0c8005f102b2817d80cac9792432e85d5887e094f8200a181108288b4e023401258551a97140316320182f23be9832b2bfcd1bac88af434a869e9f40224d87cb03eac4c81353a84a7af9a508008575423c81dd01dfe0f0603c481e30100e080e03c2a13547d2607784299017384c023e7342a70155420e60eee48a139628832a375d1a5c0d3702e7010f00aea85a11f4403bb90aaafa1a14cc333f557d050111d083bdd0ab41ebb5c713bf48200225397c62aeb0423d023d87cf08642301d057542ab3e738218811243ee43bba129ebc1342f0817980bc83e315f2c0f9643d6e3e651c3ea259c096809a77197047903ba03bfc1e0c078903c603bb90f0a8ab6053301354667ee8720a02f952129e875404b30d4e9c3ecf8f508f20774077f83c180f12078c03c2a1de1089004d502990253d0b4205ce17aaa97896da004b1024a011a8668e8aff7651094f5a9d0e1f509640967025a0269c68fe3e2a1cd701fe86b46c9961e5e875603b903b981e3e0f2e1a9d39ae83d8a3a3820022539112e044e0320017c4ed6c1001129c85755e5fa15547a6e3dbe1f0422258112e044d075383abc1d8c076603b601d550ed487685e61a2cbc1bac9ca7034a8f2bc1d6e86bd73b33de84b120ba742b0606014200225390aeabcaf056702f980cac857e46eba34b8337a8d3702188f7c8096088070407043c84a72253d12ae3d495c3ea12c812cc0967025a0269dcaa425390aea8c0743382f5046a743d495c3ea25d8798686ea46eb2375d0dd88d27034a834b81a5e06721e57834980d5c06c1037701ad01ade06f20366036fc09608601434081a102f82857e42b7014d02d9a988203028313c305c60ae129c85754603a19c17b2e0656432aa345c7b4606411ea08d4e87a92b87d44bb0341c0d00063e1e5b2349c0d9406f002bf219b5099006240eb104b0844b03a9c1d5e0ec603b301db00eaa876a43b422cbc394e06411d6f04004375237591bae86ec469381a541a5c0d2f069301b040d8c06da037081bb80d6806e5069b835bc0de406cc1eb3222581d4e0eaf076301d980ed80806020301d550ed48768421e01354165e04480e5381419141c8eb744df013801d7c98d042ad013c4740c85300ebb094e42baa301d0ce0bd4244ab82fbc0990273142bf2eb0c0d040d0705670299c0cdabd520c15a1835189e60ba08008c07430285b3576f684f20281010f1083018721e5e8756077301e540f340f1f07973bed9e950670823c81d500ee80eff078301e241e1c878543b928d383bc41001129c86705e882f4647984880702548255c7a5286ea469381b680ce417e20cac86555e8d07f3d1a4e069d0fbc236d90db88695069781b880d4426eb0ac03cc48fe80d4684a7212b078148d464352a349c0d3206da0376a11e9e86af0292c1ef30e0800894e42baa301d0ce0bcc2423c811e811ee075403ba03bfc1e0c07890403812a412ae0f0e43c2a1dc9165e3cc34375237591bae86ec4376a349c0d2a0d2e069781a640ce43caf069f81b840ddc069e0362836780dca06f20366036fc0d4a05940300a1a040d08066d429c015f91dee855a048b066f508623ccb0306a33380efa892e02d08173045de17b533bb05754603a18140c3896cd4270015b408b4b2f6795e195a4e6299da1753160d877783dbc0f3a0eb603ad03bb80f70846e781709d6108d0c07436d01b840c1a86240d1706824336c301d0ce08d060340018f80c0286dd46df236fd1a4e0d2e069781b840de406ec0306a4b40336c31b8222e8631066b833581eec0eef03db03dbc0f3a0eb603ad01ee81ddc079043dc21b850dc48dc6469381a541a5c06ca036a81ba80de80dcf06af81b51e404a118bda419c10ce43c794320017c40b68178a2ce307b945978f1cc78e81ca70f652b220aeb094e42baa19c117cc0d060342012c10ca899c20afd05755e1f218c018dc1117431b03dd81dde07b607b781e741d6c075a03dd03bb80dc28dc64f52a1ee11a4e0d2e036501b741abe0c064b530aa050f72854e02ab01544154e07904f3801ed11ece892e0f6ca24580e5ca2ef06fb85ed40e14251e080085754603a19c134b23c134577015e40aac055102aa82a9c0eb40eee03c82efa45bf496240603279391a4e06b906bf01bb82b008dd646eba1a541a5c06b4035e81bc80ce406810683079800cd885110667a1465230e8605020d04e483382b8f4180c99f3033821b840d0215633cdd1f6e735d040044a72225c0898237e180e8532029803dfd0f9294be0306a31fc09c0461e23021aba277886224f67057542aaa06d9df8958782baa14b00a5a1eca0bd2bd2e0b94162477d706ae469381ba9dc6417a1003cad7d0bc2e69677d285e1605705ca3cc506044316031582a6c1005129e912e439f239fd0e828dee037d01bf40e08070c037e023bd08f084680235127d8200a4904302417a4593e04a65563244c4707ca0803dcc10010aea8c0742aa815f90d948d9646cba1b311a4e06950697034bc1a4c0d7e037081af41ade06ec1dd9818350c9004f10283260b82aa6149a09c00c7f02822329d0a4028be180e86480523014880c1a84e00517a4f64282415d50ada09df1dcca349c1a4c06c103630299c76f68d6f46970365dc77c15d50d94e3be172c283f4cfc2ea6838a838f941cca72d0a528c9613ff056e7363098e766705cd276105ca31073b8976a10e573db3094f471f28d851bdc046a2fb905301dbfa49549d6c141972e6291e129e8e1624cf06c10363283a820021419305c0a8e4d0901095ad041b291b2c8d97469381a541a5c0d26035c81b040d7a06c506b7bb6084a7a19c51c2c0e9e0eab04ba84a7a38580e5038620975040044df0141130400a0e4207220b8082c3a0d4517214d113be144608620448141707aa9da30575845f0a37846b1fac824004b084a7a22f83db087044910237b8096245fa0ada09df2add0a665de504a54c3204a683f283fbd758434796fcc15d52ac085541479a1b91293058566fa6171a193ea736505e1f326b8edf4a72f6ec12129cbb2a4263012c11abea8034697024dc0d2c8b2e7610a7be762d094f4477a1c111bdc0e160e981f95834a01ae80d8416150288814d00a329f1a0ce086dd0378018010d02b8a60aea867046cb836f8fa3410010aea86a6035501b28127c849e42bf220b80aca121a0aea8670436501b74fa3412e908bc05f4023aa261d08d0048c082905755d12a1340179c3a5a1d75229580a5a052e064f8e8e51edca9cd421ea34dd1a5c0dbe0603217c957ec15d50ba00556063703db975ba2b0f5d6f2349c200a85f21d148c06836e96a684a7215d50ce0bac00802a12c11a4e0d5e435301aa80d9406dd037801a54180c86024354836d875840486024f212493e8a867042a301a0554845e902bac15d53ede5e923ef4894e42baa1b750dbc8dbe46dfa1b811a4e06950697034bc0d3206a8035c81ad00d7a06c5036b01bd41aae06f2035201b3474c83a79024f223fc097a09770240812f00b7008df47d3a13900afc8fde45978ea0c1f6eba9403e0a7df0f4b418110a620568027309d910e308719471ba37b80df006fd039f039381cbc0a7f42d921990b80c15d50a80056d07cb2144414be1e9603e0a15a03f085e860aea849242a00e9981f4e84e41d3882b3c2bf415d50ada054607cb2144455208a5f0f4b019740f829f8b2f43057542b23a5c82baa1564155e0fa747dba12040ac8049e42bf215053ecc253909503a3902e80e8f50dba86de46df21b811a4e0695069701a640ddc0d4e06ab81bc80d9a126b02baa19c10ce417fc15482333d0920056e024f25e902434301918dc0f6e42f8ab0f82baa29580a58052d029701944193e0f6e54e6a10f51a6c8695034f01b58115e05b955fb0dbe4697034dc087aa64e0f2c979f1d10231b814cc3dba18dc0f6e426a817a04fc02edf4c3e21690168e0e0f438525f3c1bdc0df70717038d80a00143a0b509f32173c5786137c29ba129e85cd08922da150962045e729939f64d2923b181dfe07a507e38561d1abe95834697018c01b8c39ec0c0907e68603a18685974e7d11f8e6d4a73e287a534a52106080339e143180e7a573d806360fcd0401500322e79bb8c61f141020709437d01c1818dc06361aa387b88338a58cc2bc039db1cec219f8d2943b18d2941904159c1466129e867142e68e7110ac20eff1cd42a0fc739c1eda0adae6c60aea9ed34553815441f4c8fb6448b024b8094c9e473d0510414c8c187c9cdf840182e693ac90e405a99755238d91bee070a73690401439f21d051bdc06fd070781bf0094c84a5424518138bd9857584a7213218424253d0b5039a81cd2a12d070aa1e6a129e89671c2a87959cb683cdc73308b0f0ac9a38591bdc0e571ccca16d8596635245d7f21040f31396f1cca01e450a64e5ca2bc01583174e81e61173c094e42baae5d00f2085551cb9214c00f24958043752349c0db4397d4254015980afc8adf0b239a7884a72e3c425841005129e84b10235017e83f2aa09508eb2114561f2a920801396f03cc22e79b2d416d85966e32e129e84d51c1e212c412ec39541cb08e5740b9c395f1c6f8f8782992eaf82db0b2cdcadc14c808bae5320b0a0ab672b534a8650f3957166eab28d3f0c16d859663524650f094e4af00560c2c6604b0574e8e258718ae51208f08706437d01c24094c84a5424b2cad822f16be9c6cae3c90b6c06420832a1ba91bac8d27034a8369c0dac05b41c8f21220094c8e0f438421c250e148dee037c01be81bee06f6039f01ce00e0c072e1c808ca1d724039230897391f84a7a1811720c19c614cc14f55d39094f4302219c5650e848802532383d0e1087094385237b80df006fa06fb81bd80e7c0dfe039c01c180e5c39011c7ea2998225c865a065b82eb90b9c04c208f104014302216340b1c8f265d3884004200a9cc9508c040e5a95a211c09bc0414445b15479c6fb8ee82baa2b78159c15fa1fbe0488164f8129971ce8a661c7220079c70a1404578485ce02d08cdb1a11c1ee56c4eabf608bc048802fa06471094c8b062d9107ee0244012991c1e87084384a37b80df006fa070b0387c0e0c38ca42db0d68d943c3fb908bc05f404c3a2c18b5ec15d50a9c058502c102ad80ab405581c5c81f7571741f56178cad7e158e5e7671648b9e022f011e10e0a848802fa1e839c5781f796af61f5a0c841065581121ba91bac8d27034a81b041b4e06d602da0e2881edeccfa0800857553992a118081cb52b59d50109809c007d14533815b890bc10050c0889b604db8137009ba061003d52e1a4091004a6438421c250df006fa070f81c1870fc0f5745cf011780be804784583098782db348b83022e1550eb2077607a703d780c200c2603d52135470de0f5756598d491a9e42e7870c8386b0fe88f3e9c348d705003415380ab4055803d12d5ec7a3c2cbdc30c14c09d6c249c54b4e15d0a9c055a02ac0d8890f448f47445f0754d0c823cfa0b4235c10b61040144a7ae0f10824089e044f811440ee20769426a8173808ea87044383237b80df40735039f01cb4400e860442d0816c10b8c8c3e22ff040144a7ae071104c047c023e823f812dc096f03c701e1909aa09464707a1c210e148dee037c037dc0e7c0738039701d1870420f0f56598d18d7a9c2e78165e200645d7a44b8e85c253d0ce2b76442f6017b40bdc0bde07f303ffc0cf40cf703fc213546fd40ff745cf0dfd00c08864d05978b589091437f91bfea37b81cae0e66074782d9d0b7a861d0c8d0401437b01ce82be810520a6413b1445f01c152df416fa0a9c055a02ac03ebd1f7e9d53431e81904165e1a1f0f8b040142db017386f9e854e02c282ad80ab4055807bb23ebd1f7ea73258e281f150b4236d01be92def40828846802e2a23bd24aa1cd608029df80b140b668200a15d53cc485a11bcf03efd0aa237b103e2a14c86da037725bde8105120f0846806f701cd42e2c18110c9a06f646f7a37b80df00704039b01d28275a05c44315064c84a72289c2c66106543210bea50dd48dd64376212a01a4e06950697835f81b4e06e1036b01b300b68de6a2768892e0707a5c185df4de046ee4b78f07bb24508225c8478439f237b81c0c334c08c50c074302214044e64a84619d50d4ad1f5e84e0048b018355ac48622061f13998200215d514cc053007bb29c891f3ca846056f010396a56857e4212010980a28291e5e001006213e108a2c5104950493a632869386b9822e01228825c10050dec07352b43048a059b0742c5d7c253d0ce2b6bb455f815800ac2056203f201fb019ec067c03f3213546e0c05ce0200210056e5604a54707a1c210e148dee037c037dc0dec073e072701cb86e68881e020a8dc5114cc053203db21f014e64a3651ad0210980aea855517cd0141109140fa6426f053c8200a1811082885a402d822d99187c06154316252582baa1258125c0fb65b8a229980a64053003db21f010f948a9f11b28277c0ada15790ac0214110afc86ea4270014501a4e9d9e0b4204015b85a37b80dec0414424502cd833b8129a0c9a0bf7039501d480d241626080286044326815380b0a0ab602ad015600f6c8fa647db29cc96d8685b616598c714604487c042e7016846da034231b7221258082886f646f701c541c7c0e570747816c1187c06452c8906044326825196dae8dee038a838f81cae0e8f1652816c10a388c3e0c8b0401437b01c001cbe0735020a216d5b67422dc166cd7120800884702340567d6b4084304647020bc13bc06554abe050487e7a754d173c0b2f032081f01117c05a16b89040144a7a181109aa36a342c681638163e07ee42e7016c11cae872d5ae0a37b80df40585070b01ce80e0c08ef425d2133009282efa6b22b66403fd0d68c1fdc85cd07f72d9b86d0a367e44a7a105408b80478423aa29980a6407b847c329cc908d404ba470b237b81c1e04a54f5d824b80faa99d06755094f438221c191bdc06fa070b01c24b2041005129eaff80252a383d0e128dee037d01bd81c2c0706020a212e9211e88ce02c0236282a702ad80ab4055803dc21f550fba9d534320875ad66ecd68c6c4a362745cf0d8ec5ff03647199f8d9650b0a0b2f584b040144a7a18116b8204a54707a37b80dec0700070b01051097485a40467016c108608c3e031613998302219c5196c0cb7060f018440f78b61e455b029980b48342420f10604422e016646c628c1e030881ef16c440a660245191c83022ccfc6c5035c102d822d1c27328c3f0ded187c82c2ac2587fd0ccfc3dcc14044e6485a16c2d05851ac9211e12f341d160802aff8020a21bd91bdc0e0f07438d648252c1005129e86045affa15386b82359d45cf016c1187c059917fc012951c1e8dee037b01c001c2c0414425d223380860862c6859040144a7a18116b7435d217fc0d7b4094a8e0f46f701bd80e000e16020a212e9119c04304316353982c282bfc0ab4055802e70d7992c3c58fa0c0887d643ef2754d0c820f875aec816c1187c1399582ea971d08d4c1921cae872d46f701be80dec0e1603832eaf820a8d70d0b0a055a1ae381f5967540f87459b022dc0b9cd712173c0599022e0b26c23c4d704166c8f26129e8e574397237b81bee0e1603851640820021811183c061107fd22e786858841502cc8d6810b60a68f021301cb91cbc8f8e46fb81bf45f34070a074701f656b247aee0b6c2cb36a030da73c3b040042072475c21e410050b4205ce1976a37b81c1e0e570252a12990b6084215ff1064d6925358643fd2d62c1ff4a0815650200682db01684400e85ce19770e579ab8215380b0a0ab602ad015606af4a0811a9e01ee5595caf4e0c82754e0f7087d543eead5c50b6c2c974ea9a190438f63e1a6ada3fba457a356c42db0b2cd943c1005129e857547f7261f11c1e87084384a37b80df006fa037b038581bfc0706025d212506a9ca3650b198d51c0f7085551aa601051108e08ce18ed22778169caa361f0c853236af0400420a8122808b8059c6a8d0a662249040e442321378c10410051c1e870a46f7037dc0dec072e2df305b61659b04e98282cb88200a253d0dec0e16038901ce80e980414425d217e830c485e042ba015c8335410010dd48dd74693834b81a4c0d6f3b5d040144a7a18116a028b0f026a81350134c0f2f479703b981e3e0f37025d217380b420e17438621c3541ac06f8037d037dc0b608736037c839fc0e640c3e059b044b80b6a1399420a218a937ac10050c08b4a80797a3cb81dcc0f1f079b817380b4234ec1a64230f80b608e574396a83591bdc06fa037b01c19209410010aea8c074533014c80a60079043c8a1e494e64906543210bea50dd48dd646eba2b781a4e06950697035f81b4e06e1036b034dc0b682846021e21090084c052642f881920159c060d432f17929a60a2cd80b60872d506b21be8116c47960802860452d40d2d51bdc06f6072f81cd40e7c041442da88bc430ac253d0e080e570477a11e10b60846a0229016400974aff3422e819083c8c10050c08864d1a3f8d18d136c09b7026e013740eec0610061301ea90b9c05a11a458cbb51bdc0e0f038c03a1c69228ab618ed04a6448b01e896906079d45330a1782440d2080f44b48303cea2ad814cc104e094d30384e65055a02b4877ec253410050c08858d02c702c78163e078403fb0307c0fdc85ce02d82395d0e58872e46f701be01bee20e1439c03a5c0e14048802eb21299175e85f502ad06658200a253d0c08864d1a24a11f008fa08fe03c701e19128c85ce02d08383d0e148dee06fb81ce80e7c072e03a302efd225c05b0462b030f863b4253d667c850113992cfb8681885ce02d08d08c30f8854e02c282bfc0b042f8c12d4016c10b20342d46f701c101c3c08ef423c211a80974848802612ff7837b300d8302219c50c9a0c7649cca3a1d196c0cb706f725188200a18110c9a0e0f4384a37b80df406f603800397c0e6a07490383010510b6a04960234010c12b3e85c54477a18b00bf2819608028604432681fe867e833fa0c3e2383d0e148dee06fb81bd80e000746020a2125808d02c310861060442a70c2b10c1c061618f8b2428200a1934169c05a6020a29ec837b4253d0c08841502450cdb00ff433ce42d30cf5030e8187c430aa383d0e10870946f701be00df40e16074f037f81c3e070619c62ce2c672649f20a9c055a09cca1f55677033aa1f0d064d19d3a1538161c0aff02c1015680faab3aa07c3222dc6770063c49ccacec11d0e874446f701be01d3c0e1f180a09878302219340c1c0c3e17d5231dd1bfc86f80e89094f4326818f127328e874dcbb1478200258cc43f0be6a129e98740c3e2383d0e1087094385237b80df006fa06fb838581d3c0dfe070f81c180e8c338b19c98ce3c25d4131008d42fa9196399e38326822d80c78b2a80c09040044a7a15d5180e860442c401600160c0532029803e190f9896330832abea5081c86ea426202b78084804260693812e91afc06e1045b0261d0a4cb01403240448030ac17380b420b360ceea18110c9a058502c10cd311bdc0e5f039a816d441c288b60487011e10e0a8706437c01be81c3e072d03a28261d0b608bdf061f0180518ec8bee031505c48200a1c101cae0478441f85b08200a181120e60414424b011a029c6862c29cf0ab6454f040144a7a181165c0331d03fd01ee1156c0a660c3e261d01c1e87084384a37b80df006fa037b01ce00e0c0414424b02d3808d014e7423a218b00c2ab201430f030f8091004c20bb3094f42baa17380b4232f242588cc210a9c0585055b015680ab0262f07b3a1ed10f64906557d4a2b1c0dd8856e24d304014302261f130e819dd4707a1c250b340dee037d01bd81cbe07350383010510b6a04680acfa23bd0c540a6603de061597fc0cbac30f88e0f46f70397c0b6a8386129e8585057f82ad80ab025a8182ea1ef0097484681832321282450cb1865ae85ce02d082cd80b6099dd42c2a0d684a7a1ee1156c0a660c3e2383d0e128dee037d038580e0c04ba4262011a85f520474445b8f8684a7a1811096208b6194721be01bfc0716039c039f8653407fa03dc22ad814cc187c48e90383d0e128dee037d01ce80e0c04784cf1a17042d3285c2195301855187e0c3e108d05754302218b018ac0a1742f02273809d0092e07c321f5564d01f760c0885ce02d082cd833c408464ceea44b8187e058502ad0978827641c140e10187c42c282ad808f085ce0f710575582701e180fdc07aa03b481f981e5e87fa026a8c14064ca07b8455b0299830f8987408e90383d143c850e46f701bd841521fb30bf2889541f0c87dd43e621f5520ca855102b6aeb184a7a15d50c088501139921554632a860e030b0c7c46484841502450167864988dee070b012e90988049417d4825191f0c870849cd2faa837f0383c5f54187c47c3215680ab007d543eea527d7cd4253d0ce2aff81900a37b81c0c0704070781d4030f88585058702bfc0b040558182ea2d3808d0047442312c84809748e174386a1c390df00df7037e81c041c5e0736073b01d340e640e9f0218213f90b6a321545f7017e40c028cfe45ef83318fb5417210bc08c970cd5067142fd061891c4c8e27438a21be00df40df70398039dc0e9c0e6e02da817810b908d1e0cd5040144a7a19340dec0e1603890397c0e6a0749020a212e90b6a0b4e0234017e84286618a0802894f425881220637431d7020a2211c092c0b4e0234025191c1e870946f701be81c2c2a8d43830277863b40f8642991714820028d942c664efa0dec86f946f701be80e080e0f071f01c7430f8858502c1015680ab007d543eeac70d08ba0f8657cd227997d0c181108e888d60b4ca289813be2f9a07c32be6d1cd41005103c041502cf022d8635286fe46ff237b80df00e16038e01c2030f8855818d12527c3eec10015f54084647c32137846ca16333b5d058502c1015680faaaf9a07c32275c5f54973546ff228990df007054fc5040144a7a18116158881e02450c5fd0b4c0615439f239fd30e88dee037d015601c1e070c03eea2519092804ba445b30c884a7a181162703173030aa1cf91cfe8dee037d0383c0e1813d0128d040144a7a19c50c9a062218a3a1250125c04ba470b2385d0e1a8dee037c037dc0e080e0f071f039bc1d1e0e2f074301c7830f8858502c1015680faaafa107c3222dc4c028474446b02e1809fa0a26062fa28dd0a3c85dd0211019150d0c2ebe129e860444a32383d1bdc0e16072f81cd40e7404ba42da811a80bf405c8431685e08302222d8622009464707a1c210e128dee037c01be81c5c0e5f039a81ce80e7c0742074f01d441c3e070602da818556236098745ef8c3d10c02866905f705e08338a2c180b080afe056b8678d08f08cfe42e102e180cd01a460c088671449701f7561908dee071701c701cbe0735039f01d081d3c075102da8185561e830f742c202bf815ae0cfe42fc819a00c941a4661d209874b63987c8338a2f7c0bea0601467f22fb80cd0064a062fa172111ac13f60ce28585058702bfc0ab4301403eaa261d1c3e87104388a1be00df40df7038281ce40e4219e3423c22358170c1699427e8289813be0c5f57cd017740cd00f8645d7233f90d0c55020aea864d03820383c1c3c0e3e0747861f10b0a058202ad0678d130e87d5446305a650bea09df02b6819145f340f864aa0228fd143e04de0523a614c282410050c08b0571841a122061268496020a21bd90df88dee037e8383c1c3c0e8f03a0861f10c2a858502c1015680c4407d557cf0be847c3410050c0889464707a37b80dec073a039f010510c2a84681546a18b80bc08bee02f8860184a7a18115ff0305346f7038180e080e0f038a838f81d1e187c42c282bfc0b04055a02768c17508d0047442312c1a4097485fa183205d5030ac19340e1aa58506fb81c797c7c18110bf418624713a1be80e040e775ff50401420a298c91bde846a02fd17108200a1811169c05a6241d0401437b0b2c1803c10c44e647ade5e1a304a421889cc8fb7410050c08b02b44db013700eb2077607a7018401e3e879d426a89cc9607007a242ad024584578129a0800857542a90c0b146ca16330321026f83040040e420c010597f9c774479f41005129eb022444f0227c0eac84d502e70a16823ac18115e922ff0461381e380f788f37539921354400eac9f42a702bfc0b04be320ce28bdf02fa8180519fc8bee03342a918200a253d0828849604a321220e98c1005129e8604437b01c001c2c073a039f0105109748615446b817e80860862e0bc1049656c109874229019017f9c11b0218419593b3c96760dd5040042baa301d5f940f2e03c82bafd4e648532029801e450f2496330832a19085f528ade0375237591a4e069506bf0369c0dc206d6037a816d0508c040e4212010980a4c85f1032402dbd159c060d430d06858200a253d0c0884d517a98bead0b1a058e058f816c90b9c0e57439621cb91bdc06f806fb838580e70070a17d7a16140a6404a643e1212202e24bea6129e9091506b21300aa6cbd397aac22dd31a425392b0610654321012c10dd485f20457210291b2826f83040be620ce2864d022ea5888310051e91b2826f8282410010aea90654321026f8158e145f46eb21058aa4428980a388cff0c8b040144a72253d1cae872c4397237b80df00df7037b038581bfc0e1f03850bda00828884702d201258128c8488025d21310119c2a8d4fcaa277817dc060142f9012c10d5c8d27034d01ad8305c10f20800894f420a82cd809140946424a012e9116c084644c3a137817be2caf0300a103930408d6f5319a1268200a17395aac1005129e847c023e88af04a3416145d64bd2e121c129a593e05ce558d040144a7a19c517ee078103f201fb012ce0cf6033e01e5509aa05ce15632395d0e58872d4397237b80df006fa06fb81bd81cbe073503a48381c0e70073d074b81c180e1405b502fb0bc7d0b0a053202532122808288462023404758200a18110c9a1df809d681051166c1094084fa1765128c85d642ad017700cca8bb70307019302e2410052cb02efd43b201e041e9c07e403f601e55156c0a66026a817383bf0109f0b142ac68200a18115dd089b603ac81dd81e3e8ab60533013540b9c153f438c21c691c6c8dee037d037dc1c2c07060385106c8200a253d5d80889f03ab2299809aa05ce142d08ef976805ed430e8187c4707a1c210e148dee037c037dc0dec0716071b01cb85d54bb1a1c2c870c4b79837b80df40715038c0395c0df20e7f050f214390b64a25502cd02cd82774299975ec10051dccab2e3cc4aeb9479722ad8bb9410055d680ee602d08173946cc2ad84f8ea2bc2eef0ac724d505e6596d094f423c28404b42c1cf81c6e0401430221439414a287a1a4c8694434b2349c0d2a0d2e0375036d81abe7dee2bbe1b32080285b402e7016840b608590059782cd80f7284144321011a05042767a2e307b1a5bf41e465d128f4f165b0b7e87974ba150eb02cb616fd075682990b8a05c6c2e65430b0b2d973f44eb43e6c1e540f340f3703cc2b98d0a022e724218879391a4e06e103772e4b82baa181156beacc902a8815381e4c8f2742730850043380615427c0a1797310b2d8592e1e420a022e5f565b079582baa301d5c7a0c06515fa1ba91a4e06b9037081bb8348685100306a153815dc2e4e565b079a9725210c4596c27493edb0575565b0b3240aa20798479323c9d433804e6050ba277809ea11750f2506dd46dfa349c1a5e06e103761e6e90c88b57878f215d55c6405563c0f067046df236fd1a5c0d2f037901bb00cac8680139f057582002301d0ce0893616fd226bc09b007a503d6818281eacadfd1700214043dd804d5045f0b8451b7e8d2f033901bb05c16195a0aea8bcf167ea24583c0e8aa70f4305754338234180d000c06436ea36f91a4e0d2e037701bc8b69415d50f3885550a09054e055b014103ce42f3d6eac10050dec0722020a213d829541005129e847c023e83c3d0ef28ef6426a814c83db09918094505e90ff5060442b401398122c2a49451fa38f91c7e872046f701be00df406f6038401c641c9e0a1753af018b080d41005129eada916caa227808a00451076b21d71598a2dc7421889cc8111e3ada0aeaadb142988ad7d59920551075fa1d850ad009160273028dd1c7e8720437c01be80e100719072781291142e854a0a790eb6567381da5165e04d5029902e796b5c135481541005129e847c023e811f80ef2acc516cc012910e1086f807270b66c592e3bbe5992077c42b41e27821889cc8111e3bbe5b0a2d7843e2a3fdd598a2d8c421889cc8111e3dda09aa0532045f0b3241f5e891602e6991a96bd8b3145b022c970f6d04d5166483e99122c04a64bcdaa99821889cc8111e1eda0802860456aea1634163c0fdf43e12b5810a62088f026a822f80b9a04784382a1be01cce0b7e42df218f417be16ad0cad04a6516d05d687b7ab39c4dd21fba080286045698a26d8136e04dc03d883d5d1e7cad3416628253d09aa0532045f0b4f1142e8718438ca1c691c6c8dee037c01be81bee0e16071f81c180e1416e5451ba1295099469620aea879d5673877f10f5485520c8e224583d1410c44e64088f0f3b2cc916710b3a5156c0a665a4304014707a1c211bdc06f8037b01c701c7e041445130118051bc135423a42d1c07c3a68583df410050aeaad0603eb224580ad004e602532285d56be85510707a1c210fbc8dee037c0414409ea06f6038e038fc144c49ee0aea88be167ea245856be855103e8a173459c69b8a0802894f42532383d0e10870946f701be00df406f6070b037f81c3e07061178011d1097488ce020a2273921ecb25c598ab36a0ce0a83f46932349cf26c11a8c87c10c44e64088f03dca135564ac3e191f0e84d55947040144a7a1ec90f7285cd026a814c82082a601083981c150e0c86f8037d0387c0e1222f0435305754553ab5f83eb286dcf0e415395afc1c611c6c8dee06fb81bd81c2c070a45bd0400446fa11c50848119a153c14d2086227323edb057542ab2b5f9651065686dfa34bc0dd8620e169c1052310a349a178cb25e0802894f423c241cc0e08841446f702438bee4100559321812173cb2864dd61956165eb2760b0a072e4b162bee9612a1614e4641c1920f216c2187e042009db057542aaab5f8218811203d9286f6437ca37b80df40e0f070f01c3059129f6c4e63094f43d927add3ed822f0025d21250590005e456bf057542a70251d122c0aa71ecf0575426702678133e04d102be0561d0d5c8d5f4693834b80d6c06dd037501bc00d2c0dc61610a18c00caa86564ac0032384dd62c5a42188afd80f7287b247b321734117c28fa3d932c4b03dca1f3557ec8530046b068481fdc93ad4382237b81cbe073502da81684b424253d0c08864d16168b0c00f648f6642e6822f80a642601046b0a0bd0e0887054383237b80df006fa03910387c0e8a22f0025d22b980a54862c18ef2bf303fd075847c342e785854b08a0c4c152646a01d6103dea2cbc0a6005a113f285b08af80670937507b2960381ee558208431022407b253dd406f6432aa19592b000dee137581ec90e080f6642991ed883382445c0cac958003d9214c8416e07b842f215f08ab0019550cac958013758afd908621a1202e80afe557e40f8643fd071eccfb43fb91f0e853257db0c07450726b28addc6848e6ac2cbc394a2bed429807bd8f4c84a68200a253d0c08ab0515540ad3057a6858d02c702c7c1fbe85b245cf0395d0e5a8dee037d038580e7407060ac9811e111de845e155504ba8ce0156082baa82040ed407fc07ef03d580f728fce078703fd80a5a2bb815e12172456ae84d4106b2ac695de015d518dc055515afa9f1d22f415d5099c04d01119879882a701618161c0aff02c10ad5c5746958743572357d1a4e0d2e0b8881ba81b8c16984ac1819594dd60f87543087cd8603a19c156ba079842ad015602e2207d643ef29cc53aa6863d15c4a349c0db406e10339034180d00063e0306a33380cda86f24697036f8d9cc1a680d4c06b6036201b280dba06ea03780a60d191c05754338233fc0c820565068301a001f0e857e4300a19b517dc066602a28150839c885044c17014e11bdc04de0242a10f111fe0e0f071f028fd12ec084704a3222dc092898ca4e969a432cbf093615a7234b81b7c245e15510c068200a1724558c9df8072ba1cb541ac8dee037d28d1834b0371955241005129e8575423c811f008fa08fe075381dd41e0e0eef4787a14b4165e2006439621cb50e5c86f8037d037dc0e7007060385080ad175e8bdf032e8ac850a9c058609d8825180ef28ee65593031b80bcc337e0aea86f1434a81bd4159c7a5e080085754bbba13400aa80c6e02f30337d0de08de646f3a349c1a5e0699069301ae00d5a16154591050105330ac1455fa84014302226d8136e0f57554e050c8200a253d113c089f076b22e78400c907a08ed040144a7aaaa0559c8826023e011f411fc04100787a2cbc400c8e57439621cb51cbc8dee037c01be80dfa0e2e039d01cf80e700e970383038dc40568baf45f38ab550c088586055781564275a06654307018840a0014320c088a1e4287218840c2a862e02d10bbf8200aaaf01fbe05ce15632395d0e5aa8d541ad0401430222d9d16cc8b3602cd01688168c483a156c9f1e0cc0484e0802894f430222e784102a00642c702c7c1cae872d46f701be81c2c073a03830564c11de9eb54266013285df41811184e078e10408ffa8ab02a938b0505be82baa155051e69a434b0aa5264ab045e5d00341795545417853aac253d0ce28abf02b081f013c4e3e9a2c2a9cc6084811960c9473920aea85560cdd046411bf0401437b01c00c10caa0d442c5985222e86e14f52a349c0d94aa06302494994323094e42baa19c117cc75a208008c074206826bc09b004d9026d01d601ebe040404078303c0c142a131527aa9b014cca9920aea854e0557815641e8c87a14bfa21590c00ca8340f3c857542ab011b80c6c07a9421e81124539a893f4b7985be00c9c159309d883d590be205b40aad2a128457ca8485454867043390a83454801e7a3d9c8e3e471fa37b80df006f6039f01c643db482a60aea867042ab0337919be8cbf032e81a000f42865642ac813980a5c0ccf5500215002fe89f8b050f210c4127e85b4509507a9550baa860541a079e42baa155819bc8cdf4667a1974197e054003d0a156409cc1f8b02248a1e94f6067082baaa7350caa852e087b0630541f0a56029888bf032b4a7c054163d5a0aea852c3cf9057543382155819bc8cdf4c8a81a000cac852e1500085183d4c15d50ce08ccf434081a00197c06820bfa21959165c052c0577816b108b20a8e449b897f94f716a5892c0a1783382a7a90d12273f0aeb05754324a295cf314181142b008d610ce0173408ec870446f701c8853ae0f4642b8813d4142e852a461f917f84a7219c12fe88a8f425401a282fc41001180e8b16058b85a982baa15594e2c37bd0df286f8037d039180e3a9d5a505828bb14728a424537e07ed51f729bc426b01ea147cc15d553428630032aa295814ae052d14d621d600eea07a507a781eb41ebe291054d18f3f947ca16281d9c0f0707e381fc40fe80f6e47cb29eb8520444ba08dc295e42c503b381e0e0fc703f881fd053060f6e422481738532605a152fd094e436ea36f91a4e0d2e03570355c127ca98607dba1240096085a153010aaf100282f39003c15d50a5a0c6e0cab097605e7209a84a7219c1180c860254ba824f94e66898e0339185d84a7215d50ce086aa46aba349c1a5c06ae06cb82f3816cca09a4396a25d809a806fa025821c18432805f1034205ac914ac15fa08008c075496830190c04a8f9426c013680eb0077503d283d3c0f5a0f5f04078a4410b9c0a6602248a500127c86aa4693816840d5c06c6149c05fd052348aaf1e8d094e44c7025390b42293802582357952689f5a12ec05f2106b056887ab419c11abc985d434a81a280d1a0d8e151f06dd469381ab80d8c28f943ac01dd40f4a0f4f03d683d7c522085010224817380b42291a45578832548ac2f3841348b6644bb080142fe83d1a08028b6645b3a1690bef410010aea8c0744d7813600f38852d140f06b646b7a1ae11a4e0d2e069781ab9434c1cf91cfe8dee037d01c100e181593275b07a951f31119505f06705478a1b751a4e06e1088ba89794662a38cf52c30190c04a8c8147589ccd2d941aaa0ce08d5f4c2ea34b80d140dc6519b06f04c0f286782baa14b4519895e70370a37191a4e0d2e03550357d399c2d9941348e574396a13501bdc06fa0efc01bd80e0c0414445b0478888b8cde82baa14040a5a15604e63094e433828b0d131c0d27049f21b841aae8d2e06df030191a0c1117194d0400544d21ab91abc8d5f469381a541a5c06aa036701b440dba06d0034b024fd127ca89106032a28c510a05ac45aba10700854103a08008c0742020203c181e060a02d0016a90ba2a24e0ce0a867031b0337d0d00329a0aea852d505b05f1165d0a66434304004603a2c58162e16aa0ce08b57543e818090dba8d2706cf85a09441a18d00c647cf6180e867042d622d5d0c4a2877468b819251b9c8d27035501b75399c1001180e86024f52866fd0dba860d42150349c164c53be0da48da64697034bc1b7c06ac504706f246f3a34b80d320dbe0356a8238200a1738275a9d794efc01c11166c589e20f4801e08029e7a0b7985e850e308dee037b06748082888cf027b011d12e28120a451b117e84a7217c812ee16ea098812c208008416020c05b9838625bcd0df40e7f225d1a12505d0718037c839fc225c5f9614ce2a3a33a888be0f6c011a8144c26324aa0215a847348c8709db053047370b960637a73283752375d0dd88d270697034bc0d5c0d5706df89ccc30148645399c114823ac1811165e05e9048b012991c1e87084385237b80df00df7037b01cf81c9c072e03a305c390b609d0b062b84e65187e29fe105c121a428c055902872895450f41bd942ac1be60d5c8d5f4693834b80d5406960b0a893f8200a18112b2684d4070b21c310e1aa0d606f701be81bee0704071f01be40e3c0476423405a85082889d702cc818550b4416c634a21cb6129c84a8459908d62e2905ce4c5f04014bde09f549da4301d0fe011004aa8060d8b23832fc3d2e9f1a0d2a809e125c070a46fb838d80a1c8a1e44f7813e04f1c10520c6c1fb60f3884493e1d07f942248f77826aa2338c1884008312060d82baa13400bcc178f43652365d1a4e0d2e069305855165c15d509a09e220aea84d10bc7a9cc533941b2a0bd054ea1bdc0e8718ef0def4bec8df6889724830be9417240b940b9607e7284503f2c18e4225c8638039f249601bdc44ca0c08864d070b2385d0e188dee037c01be80e300e87039481c901cfe0a17429a844b8187e0a97462b063a8200a181109d40420030aa45e0251417984f04857542ab0445d2ac25e3e0aea8c0742ab05e3d25c08d974366234b81a5e06f20376118382e502e5c1f9ca19c13b4050e8200a18111c2c870c46f701be80e3006f9073f87ebc50f42778b46c301d0dc2127822ed0604450f214392bac84e9027c120d8200a1398142e89ef020a2122433cc854a09450512149f1a5902baa79391a4e06e1037709d244e96855605e71e4b8f372690cb56c8b7d1bae86ec4b56a34b81a5e06d206df82d5d4e78683a0aac337a0aac337e0bd0792e0ce08672068301a040aea8c074bd8a1544189c333e3da2253a0a020670517da17840ce82317117388da04df0a6fe03cd29c890ab40faf44a729c782bac25390aeaa70c07d7a15482bce239f025821001129ca6580300a132048800a0e428326b15315284e104f3834b80d2c103a129c8575448b015540bc815e70b1488e7c0ff087c5425829ab80a641e2a1fef094e42baa15502bce239f134684b091e0853d536cc126420a411a02e34383d0e108dee037c0391c1c9c5dfe0df037be3db0a34d0a531612180f0b2f394b04014302216340b1c26e30f85048d2a9f268f1fbf05cd13008449120e607064c2d81be80fa28709434b040044a72301d0ce095e70b1488e7c096084c4122ea9a984d5c268d0339099600c0284c80c54a34b80d2c0d6f0369037181bbe06f20507214193160862804f3813c413cc040e420e8138420c207d54797a1da40f0c07e603eea15691adc626908009acf4693834981b4e05b4132c267a8200a18114ca4858d02c703b3c0f0807e41349277e84ce0245b0299017381e5c8f97426a8112011ac1df60b610fdf534683cb90a64044841c1040044a72301d178e26580300a26380990244011d6862a5141c8506424e234b8106e069606a783718ccdc1805461086400697076b51ade0a0e42832106813ce103a4cb0040044a721805131c04c80c4d28eb40c8018a94d67a12710cac8d2e0693837591ade0da7034a828390b68069e041b822bced6c15d50ce08d06034208b3c24d4195a129e867142990940d0b6c263042b0015880ec8078102e70916c0f9488d6131d21c891c8c8dee037c01c101bde17ff0477a1355268c14a53f588c8e04ef019552af8141a13ae211a1a5c8c2208029039129f25134bf90401430229789168c05a2130aa13502b26a0d6070b21c310e1a8dee037d037dc0e080e3e037c81c78082888b7059b011d916ce9643461f96a18200a253d0c9a255f1300812e908ba0478438221c151bdc06f8037b037f808288b360246075e5108c89d718ed0e1652d4237b8116e070408f125f5426a811204b3e877102e7016852e3c253d4b4005ce02d08916c4bc497ff437b21be51bdc06fa038201c3009749593022e823b911ac05e60f2504014302219344b8e84d40ac9a83581c2c8e17438621c350b608b6646f701be00df40df702cd02cd81d0e0736037c81cc818ec84144315011a12d4c957c4b8005b04396a83590df4045d23cb040144a7a18110c9a059a059b096a00974845d023c21c110e0c8dee037d01bd81cbe073503968105116cc8468063b218a80b6a171a08028e164386237b80df40704037c8903c477c17983ab41005129e860443268135408902589444f0114020548705438321be00df40e3f039681d1441ce989a5003a1888187e31da0b9c95de318c8987468786458200a18111c2e870c437c01be80e0206f9073f810510c2a84960467827dc21841005129ea566459b095584ad88dee072b8947d16cc84884a73094f437b038580974845d024424a384a7a95051bdc0e16025d211744aac4246129e8e8743a2a37b80df40e160383012e908ba11e2129ea53812a0a37b81c2c04ba422e8122008f08705438321be00df40738038481cb40e8a094642d82742c0bb82ebe0802894f43820395c08f085b0422e822dc0b4840e6129e860442cd02cd80b5a1399462b018b04a4a8dee07078947d30f8848805d38128409748bbf4b328e178200a1bd80e000414424b011a021841005129e87040707811e1128c845d30eb0401437b01ce808288496177f040144a7a11f008fa05e6077321354089009464384a1be80e0c05ce122d823bd11ac3bda129ea4fb425b025b80f1c0f0f42f307584773419c549e6867e03b883fe90bcc0f37506b9ca78200a253d0c08a4da444f0227c08a00ed645cf017980eac84d5022402cbc11dc9091438221c151bdc06f80d62a1cf81c7e06220b74061584a7a19c54986856207e7a22f8173c0b2f1268017983cac1354089013b14848a1c150e0c86f8037d038fc0e5a16e802d822d1d07dc9269126c04d50224015d53bf824b54b62238591bdc0e0f0c3e215680ab092660802894f42e70168408f087044383237b80df406f6070b01c240e5a04ba42d821220166c1813128d0401423c242450e0c8b36037d010510e120496128d247b492307d643ef215b848800a0e42832138809c2527e0c08a45e445f07f39165e20e0462b84e65187e0c87124184ec5160e1ce52b27094f438221c151bdc06f8070b038fc23d612ea129e84450bffa1bd90df28dee037d01c101c3c0715071f039980e18071d0ac9812e92d88056a122f22cbc173c05f405bfa261d190e048d0f6c013b4144c839e0bcc1e6248a805e60f230575456f062a531348d2e0278835bc283490fc0f840f8e11cf840750eb807c003bc813100bc80f86426a815d548788558120723df909bc056e050728eb06b7c56d51a4e73560b38211a089005ce0200a253d30f88e0f4384a1c291bdc06fa06fb81bd81c2c0e5f039a81d240e0c072e025d2904d0a602422023aa168408d017de0b6104014302219c50c9a08b6022f02398082885b502d20567d400e85c5431501a403264100511de8478445b011a020a410050b0a055a02ac08f200f84239f080ea1d700ef204c402f203e19089005ce11ef2122047de0478438221c150e0c8dee037c01be80dec0dfe038482519092c154708290401445b0168447c88dee037b01051092c046804a326460477c395c400e85b042cd04e650c446b16129e84ba470b21c311bdc06fa070301c101cae06f9023c21005479a881e02d201189173c58fa08028414459b016840b9c16c246ca23a10507214190fa284e004df949f8200a1811104e09b604db813740eb2077607a701ec44754854e11d783cf92c5623a1078fa15683d14289c47568e621aae8d2e315309364745057551cc81e890aa42398449b08e841e7c9dfc3beb09be11b28a0e83572349c0dd4231c0cad08d611dd0532472f239602f30f1f822e8a3791ca017903d548e0d092823904250236e84a7a2458470a8dee070b012e90ad2053c472721be00e108e121c1e0448094d057542aa8579c122c236e04a3a8da90e108dee037c01ca01c9c053c457f015a0152c0f3e47a3a8d940a0c89e6358b0b070bdaa14f13c40385a1c1e0448094b094e4254053d51a6435bd1a5c0dd72b0105fa3f2b0e3e471fa37b80df00e160382a06c87f723e1933b007cc43f70173411ac04d50cea2643d3daa1c121f1ca0d7394b0b2f394f11700e0915e702baa19c146448d2e034b035bc1b8c0a0e428328ccc0cac86ea46eb21bb11a4e0695069781ab80d9006b2036602f980ce40acf351b04004603a19c10c32060d43130279c0caa840e46eb21068106e06950359034180aea8acf12ff0db706eb819550caca31c4693a319833826b3c0ce46a962c8e1f780c0304004603a1358135e04d803ac01dd40f4a0f4f03d6814151ade8d2e06eb88c1832b42539099062a60aea855502f3017901e3c87a9517f062847ab42cbc394e06410f3d04004603a8bd5135e04d811720505833828b9c0ce814f545bb062a2b4104613aab0e164386237b80df40e0f037c85744252415c8266c15d5220085552bcf067046b7a34b81b7c0dd733f322dc458117b5434b15e73da50c07516ba2d8838421be039c47844306c301d1b7c8dbf4697034bc0da406ec3c930ce60ce1057542bb066f515fc25d90a9410011aae0d6f049fa24f9141c8506441b982484a721aa80dba576e180c99c30cad0bee099b187c4385237dc0e5c801e0bcc3cda1eeea1a3079b22ad83e00226d42f088a99455297b5438621be81cfe112e02f207f982f201fe530e844ba45020bc60c3e261d01c1e870a46f7037dc0dec0e36053301005129c8575450f2143909bc09de112a81f61154e066d437821bc51a4e06950363035380d8a0a6f429ca15d8097804854547810542ba41f820aea8b0f0bdaa38590e1896f306f701be80f8c8718037c839fc143c850e426f089540fb08ac7055384774336c15d544362232512b22c3c2f6a8e16438625bcc1bdc06fa03e321c600df20e7f050f2143909bc225503ec22b1c0aea8aa723bd22530cd90401498d060484a721bc10de48de64693834b81a5e0d2603570367c1b7c0dd706d3030190c048655432b22f7c17dc0c8e031e888dc0960897602f901ff1179e0a66438d04c410e88299843c2887a0b9c578609aa21cf4262019b10de086f246f32349c1a5c0d2f06cf836f81bae0da606032195917be063d05330880c0ff285ce02f415e190e7a131043f204d510fba349c1b3e0a66033621bc91bcc8d2e0697836f81bae0da606032195917be063d110181fe5225c85e830e90b5742d6216810b200b6e042381ff129f8112442e69a1a853321f68213040e8378066c833621bc10de48de64693834b81a5e0d2606cf836f81bae0da606032195917be063d10e8887840ff2912e42f41a4c8200286900b52859005b70106009aa07fc48ed21734224888470382a53f00df00e6716ff0400442705a0833621bc10de48d27069701b681b7c49ba08008418165d094f4892217340e0887064839837b80df40e16039a81c24097484a54afe013285c7c1005129e912e42f481cf91cfe874146f701be80dfa0e0f038601bf02f6a04ba4252a1299124c5036320c10063c1010020aea8556432d060450ac086702a7e9e1f0a1d0718438d237b80df40e16038316ba90b6a19082d00b5784a721320098c66fe24da10020800894e42baa17980cda9827437821bc91bce8d27069701a641a4c06ae035c835f81b9c0d9706eb81ab4215e8655432b21320131c098f0324a15f9127c849e441701039084c0a47428a851084a7212a012ec046e10a92179442c4337e0800893e42d6210a8c0a410010de086f246f3a349c1a5c06990693036f80d5a60a20e7c8e7f46f701be80e08070c2d750c074338283550c6021454657819600cea057542f3015584142337e173c8452426a07a940430ae602ba019302e441cf91cfe874146f701be80dfa0704038601bf02b261eda224904004603a808509ac09af026c01d600eea07a507a781eb41ebe211d07ab21798f3141ad91ade8d27069701b681b7c0dd70300a7de032ac15d5173c211403ce215500a088d6f4697036f8fe44100514cc0449089721cf91cfe874146f701be80dfa0704038601bf02b2604784847a0d885cf02cbcce5c59d8ed6c10050a6404784477a22dc119c1052129e86044338a2afc0ac40f4e03f201fb00f808fcf430aa14c8117c073e46f7038f8146e851e426f018f4abf415d5146e958a4563018f44070195a407e253e173c05b0472ba1cb51bdc06fa070b01c18b5fc117020a42cbc7fd482244a7c82c90a9c04004603a1798419889af026c07f71064c301d0ce0a0ac4043040042baa301d135e04da02020203c0f38855903d0a12040ac80a6e4362a1a541a6c0d56036f1ff0900322cbc173c161e422e109182baa301d0ce0a03942a80827d195e0658033aa0a38200a18112a7e850e44e78273898c417980cdc98274c1b86f0904e28085179c1ea640ec20944043040144a7a1738400ea05040c7045c3045094f43ac01dd40f4a07ad03d4a1e7108920a6602e70801d1cae872d46f701be81c2c0706025d2564ceb748019173c0e574396a37b80df40e1603830564c08f0845c2c3d04004603a8191135e04d80fe4236f91a5c0d6f063705048ac999d484a7a38580e6a04ba42fd011a85c7c14c0326417990134395d0e5a8dee037d038580e240e5f039a81c180974959302fd011a80b8a88ef423aa16d50b00045c3047094f437b237bd0df28dee037c01be81cae0736038601cc416be84ba4597817e808d405b50b8b0e16039a812e908d405fa0b8b09c6081d2032404906ec4cde9269869381a540d8206c53efb057542f081558179c07f903d488098fff41005129e847c047f1e2683548492863707eacf66c807d195c0f5f02f305b30feac15d5180e86704ff3214043ffc8caf032c01dc00f1a07b003fa81fe50fc0844902f301558400a066e500301bc90ff88d2e02f919d182e71ec785cf163f872ba39791bdc06fd037b01cf81c6e7ece0aea85e602ab05b303faa840042020203c3fde0c064b23a349c0d3406aa021e964a836ea36f91a4e0d2e0354034dc1aae0492021e893e82002301d3f8e126b02f305b303faa89af026c01e7118dc0504435b235bd1a4e0d2e06df1a0e8fe421b751a4e06e13ef305323f9d0d27036d1f7885cf02cbc117c0b674848a581872bc1798fbd415d5180e8670460b832bc0cb00f7742f3015580cdc86f043792379d1a4e0d2e034c834981b7c06ad0b0a964a8200a181114cc153f4287213e013de59720a60293e2c2a8d26434a21a590d308d27034a834b80d3206dd0375036d81abe06e40ab01f7b8200a142013de0a7f424704148af185c5836905ac84a7a38580e2404cd0975094f470b01ca0097485720a9b18370dd50718438ca37b80df00e470727014d8f6bc1c610e328dee037c0391c1c9c05363c4f05340a7105210a231c720cad0be6180d11173cdd0670468b85f884a7215d50ce09f40127f057543b921550c8a47298338411202cb01e423e0e0c6e3ecf0c860d11094e42fe96488fb29f118c1a86e28fb1a18d83fcc7d850c6c1da23e1c094e42baa19c10c6c07ed07f781e140bcc111742ab01b850dc48dc6469381a541a5c06aa036501b741b6c0d5f049fa24f93e88898e0263018010d0815fa129c85754338242ad097a04bc0f8486008c0921b850dc48dc64f52a349c0d2a0d2e035301aa80d9c06d1036e81aa40da00d5f0603217c00800894e42baa7c75095005f2025e85929093a855002492100808540b2e0b55040044a7215d50960898e049f21275154c04864201010700b4016aa3e1e06360f7106362cb106360f5307f007f7a44012aa0604a0afc868d0bf1057544cf0267c09a01ee10f7607bf91e6c888f1eef094e4f7b81ed40f74075a077705850f71c7bd03de6888f0ee5088f0eab1eea46e3234b81abe088f03ca01e64ac3c1e71111e3c7a08009ee34b2c26049080a0408087c079683dc23db8c09418d418cc0c6f03fc81da00f5207853acb1803080305cc3d9708d633a905680273053d86f701bd8f64c17903486301a127c964a04c704b0845f0a3f82baa14b4f1441684165e2d7e302210060b9805a116cd08d608ed040144a7a227808a00eb6475fa1d710a6204e602b4171a8252a12990928049630c11658022407b88200a253d0c08858d02c703b3c0f0807ee47efa3dbd0b648a6605cf042451cae845e286706e146e32349c1a5c06dd06af96ae8f0e0fcf82002301d135e04d9020211d5824501220b1ec1904342c15d50acc0454145d040044a72301d102e040c023d023d80c1a849e4b4706e1870ba1c350df00df7072301c78c12c5b184c3c383d0e148dee06fb81bd81c6c575a0c825e822df04ec60e08870646f701be80dec073e038d17e58b7985be02b2641060bd21e420bd21d5a180e8670432b219551a0c063e0340030190c1a8dbe4312034b8f25419002d5e195a129c8c0743382375d0dd896ad4b66234b81a5e06810379036fc0cd886024667a263c0c900c4f0a4d0670436e81ba8cfcc2f3c797c1bc8336416b10c30195a0c08864d05330223c09aa04a24707a1c210e148dee037c037dc0e50073e0727038d80e8c112e0f1801531142e8c560274863a83022193409f00508031d2187853f422f809aa64722bce781e09cc14f20bac8b2f1e1f17dd177d094e4af795f682f816ad86f707268274813e030ac16d0ecfc2cbcce4456010800894e437521bb51a4e0699069301ab8add4325c2954301d0ce08656432aa189416ae8d0603692550c603410e0b27c684460341001129c86ea4376a349c0d320d26035701a94ecc4289851bc1404eb5c5e6c29e467583a3e620e168c046820f9107a11df04014302226d809b8077603d301ea01eae87ae0308013543bcc8c6f03d5217a4ecb477440f54988342002301d0dd48dd74693834b81a4c06e106b781b48342405064d768183513ce0628020721648830c767108a4040044a72301d0a64044802e7011740c8006564375237591bae8d27034a834b81a4c06ae035c835f81b4e06e1036b035bc0a2005b402dca16e90be404b04ed601835186e0b270c10040e8bd1865684a7a15d5098804ba470b237b80e0808ef4463023580f408648056f05258320019592f2816e60c9a0532022401738ec1c11c53ada11c20c9a06300637855810f5486e146e32349c1a5c06d5036a013540a64044802e7016d03af285900ebd811e10e0a86f8071f81d20146e958a456b06458229019002dcc253d16ce9091472ba1cb508ba0dee037d038580e0c04ba423508ef8bda01154aa9416d8179e0c6e3ac304b04342013202bf4301d0fda10ab4b09860d8d27a696438f68b2f0e3e0750d1e0e07a8394f04a64252a12208a5415d067f415a80910751a0cac86ea43762349c1a5e06cc02baa1594197e057e4bc9215b8b23c12e90be8261e0c42199623b829da080286044e93213382b0e86ae469381b740dd40656431e8735508621d2e0e53a26d809b8053239b31bd942fd04ba823684cd8200a253d08f8047d047f074140a6408be3239040144a7a73b908f8047d047f01120e8b41ba91bae8d270697034981ade0a0e4cb48506864386158e82812910e10870a437c037dc0e70072e03a302ebd173c06044326816c116ce8c57030f0c768302216140b0c058202ad025190e10870a437c037dc1c7e0738074b81cb80bac8baf45f3819950c3c0621064382d9d0b7828fe39a88d27036e81ba80cac863d0e6aa10c439be729e33bc28fe0ce28e9e03a897478230041488b597b58200a1811136c04dc029901354117c13b1428ea5950382c6b3cd62c10050c0886ae0e53a26d8136e04dc04a72253d0aea8532026a822f8089013b14e44a1c110e0a87064910237b80df006fa0262015d00e440e3f0384812c1159e051d451ba18f40b0406564252a1bb1124e04ca069783d1d149e06cc03d0215b42bf41120e52c1a34d17418110c9a0532026a822f8173c13b1438221c150e0c8dee037c01be80dec0e16071f81c240e5a07450b01216c116ce8582062b8686063b41684ceec16840b9816c20ce2853209d8a720d0e08864438fb0671429904ec5343e870445f3837b8bc3c19d033846c28369c9b530dc7819590caa863d064701790e38419c12b0e6cee0800840144a7a15d5180e860443f281ea80f0c1c31426702bd82b0e86ae46afa14c8117c0d27069701a680d6c06c4034b03718224887044382a37b80df006f6038001c700e44073e038b038fc386a89de0281010980c4c040e4306a1054105c06160617810512b4e8a76030aa11a0169e0a2643eaa14a90860855a04cb185b8282260b809bc1a4d37a50c074338270000d00063e06838341838121c1f469381b840c1a86260312014110d708d2f06f3066d8200225390aea8c07435881ad80d9406dd0282260800afc86014313010390990060d4417010581b8c897f06970357c2584301d1a4c8698469381a640d6c06e4028221898306c1001180e84de041781864180e8670433901a001a0e0d060df5818050dba8dbe4693834b80dc206f20306a1890336c1354080084014603a6edc3794060d43240189033b019c1469383498081c88470dab86da4a074122882541005129e86f6070b01c480828986209750401423706d5c0b9a043c4253241cc108e5036129c86e146e321b911a4e0d2e034c81a740d620d5f0c54a1a600990160d0258211640a641b570aee097f84a72253d0aea8c0742c2816080ab0055a03eea1f55372c060d4370a37191a4e0d2e036201bc01abe18a94336a15b80a8404b0429c225d8117c1b57047f828fd128c8e3e424a14338667019b50de086f24693834b80db46b42080084014375237591bae8d27034a834b81a4c06c1037081b140dca0d6f0d0901f940f540786029901354117c1b570db3a1378105e040e442386da40828848a02ce021190dfc8dfe46f701be01c2c07052d7b06f64b7106f982002301d0a0898200207220b808301b550306a27980a6807dd4bc0815600faa8916094d0e0f4b6b0709831f0197830e417903f6c61f10e1286fa038316b282002301d0ce09b38458b02c5c0fc407ed4830a1b450da48d27069701ab80db40dbe06eb8561c0cac86720683069e0c54c19c12bce1b2e0d62a6b3d1a4e06ae036d019d02b0e6bc60dd48dd74693834b81a4c0d6f0369028390a0c9ac542002301d0c44062804f38279809e2040e42708107420c219d803d501f750faa84d5045f01560122c04a64707a1c211bdc06f8039f038fcd3bc1001180e84310d8106b950f4c07a80d7e87aa82002301d0f000f0703c32579c358a9aca0d67a349c1a4c06da0d78a375d1a5c0d6f03691a608603a19c10cac9ad70cab06ea46eba349c1a5c0d2606b781b48d2dc18f832b41001180e9ad8458b02c5c0fc4060903f6a41850da28d2703570561cc80c579cd6143418191e06260300a14191ade8d2e0d1718a98603a1ad80dd40506431306558603a561d2d3086ae431319cd8338219c80ce86aca080286704299022f810fe0887020a21bd90df88dee037e838f80e820672033a06a30354a065643752375d1a4e0d2e069301b840ddc0d6f0379028393160141a0aea8c074338218f81a0e0d060306a1b850dc48dc643722349c0d2a0d2e034c81ac40d6c06ca03648357c0d300a0e42832561c32e415fa0aea8c0743382188834ee0656432aa341c1a0c0626028321ad91ade8d27069701ab80db40d970ac3815f9345c180608008c07430221ba91bae8d270697034981ade06d205072141909bc062804f38103909c2041d083081f550ad0061546438a3f8bbe214190c5009e70d0990618bbe2695c2834339c338415a825d41001180e89c6061b855e820746850c3e41be80e0c44920ce08ce734910582147f0e7f4c3a21be80e185ed60ce08672033a068b4346e894e42baa19c11a0c0684032b21bb12d988d2f0366036fc30fe15fa0ce08c064b56836f90cac8d2e034001bc866fc47d472bc55fc4a7415d50ce0899e0ac3a5b300d5c8d5e432b2349c0d2a0d06036e836d80bf02ffe0a6404d5045f02e7827628b7f4b7d07058643830fc51fc2458094c99182249041d081d1838080106704d072349ccf8425390ce08c064301267b8b23c5538c54c1001180e8670458b02c5c0fc405a94368a1b491a4e0d2e0357036f81bae15870b1306568af3a21d8cf5419c1215686ae469381ba80de057c60dd40d060cad04c80340862a52a9c337e080086dd4af3a349ccedc15a00ab409d60a79088708e906044338a1968196e2ebe338e385a30f8962d0b61043629df06dd4ce515e783e6229787c34351923be571e0b9a08be11dd088723db0dbe180d057542a902a7c3e8c349c0d6c141a0b4216c21a4e0d262c1b05cc16cf0dee1c7d0e2e0391027fc2954341833842b78324c1bc0336c34b86e3424f9301e180a08008c07433821ba91bac8dd743762349c0d2a0d2e0697834980d5006ae036401b840ddc0d4e035901b581aae0d6f0379036fc141c85064880026bc322a193f0ccc0645032e4996632fb0486420721388ad442539180e99614cb4065f908f2075403ba03c180f1809570bc18634109c00619061b01de12f248bdf02f883c3909aa08be0299065580bc81e1632e485754603a19c12c8e868102b7065d50c0a5b36180e860d4627866d8200225390c0284c8025825e98081c8837020d097f8cb204008603a19c1195e06580cdb0471423821068c28c2539180e86704301213202f06195946578cdf8603a6341186c337e0c08864d05cf02cbc089005e9023c21c110e0a870646f701be00df406f6039f0399c0e5a074505bfa5c390b608c87062b8c76820022539180e8409044b811381dbc08060203012a8095817830306a13800c320c370271030d81d6e85b90bc923af90a64076a42f8022f8090c191703aaa1354122c055a066fa178432068b9e02240129908f0979a0e13049c42a204928339067082002253908f408f6024e07728200a41cc11de87044383237b80df40e1603848129527d60495082905e40ed104480f0b04004603a19c131a498e10c74a1ba91bae98d04693834b8181e0d260377035bc0de40a0e428322718186c040e427905b351a2c19b6129c8670432b219550d1818490c2804400c6a41001129c8c07433822c58162e07f00c61819590caa868c0c24861401a0c157f0c030670433918c082002301d0dd48dd74693834b80dc20d6f0306a26bc50741c541c7c04ed147f0dd7469701b48c51c1001180e98a9469701a581ade06d206e30377c0de40a0e4283226b831608b16058b98a382002301d0c1a89c6061b0103909e45b360aea867046cb8375c0afc8d070cad1061022407ed82002301d135e0a0e46b7a34b81bae620e180e95e70880062180c1a8c7e032b21ba91bac8dd7469381a541a5c0da7036b035bc0b680a0e42f8830dc5b7c1b851a4e06ea032006568200235380d8a60f20990180a0aea856e0a91040144a7a1299094a848a024401250092c40e60802894f439f239fd0e828dee037d01bf41c1e070c037e01299094a8494024b0617825d4122809105822124c08d7099b04014a1a894f848704148357249c86af4253d0e08870646f701be81c2c07090aee84ba88b886b68278040e8214040e836d21b711a4e0d2f035b01ba80dd261020dba8dbe46dfa349c1a5c0d2f06e7035bc0dd80506432aa2918324c2fd8266c29bd0a708837090b05660afd04362ef10d27036d05f8834a836d82fc41001105e271e14de8538441b89c7820021419105e14120800840e427298208936964a82f305b3c33741448294410a420741335125e1052086010522a841002151e1f821a4e1aba303284e10507220b853741001081c94a8427901388282416482074125820a45bf0603c221c10fe10522a86355e0aea85e602ab012790d548d574693834b80dc20dd72fe3043d127f04440220041482408a6e82cb0b6f8200a111408821052129c8575433821a08197c0cbf02bf21218bf9415d50aa05fc2098c127a222e195a0800894e42baa301d09b004da03d201eb00960856e02480a8e8200a181114be0a1e4287227b809ec5972166c10522e0c395e1c2c12ea0adc04900a9106f806fb81ca40e4a5f4e1c8e0728029a8a978200a2238110c105208028e0f438525d791bdc0df702cd01bd81c6c072e02d9228790b4804ea082905754637015540cac95620cdb06f6437ca37b80df40e0f038604ed12bfc253e114e11c6153c0ac70afd05e4031b019592ac419b20df0385e151c1df60bc8063606032551832b4273c30ac13c809e015c20aca15fa2f2816ea23a4111f2ce9164e0aeb0ab606370f6e82b7057e8bca84a68af90e4e837d070683b921128777439790dfa38de2c4e383e2ab6375a0e1412921bac8695037a868584a7215d50ce0855c02ae857e820022dbd106c16ea1d3c33fa0aea866202b2853884f3013c42b8415d50aca29ba0a6c14fa14be5d56234e44ba08008a0e42822109810ec103a0802894f423e011f409483b9a0802894f4302216340b1c0ecf03c201f900fdc8fe602d9217981cae872e4797237b81bee04d5070b01c2887e418111c1e870a46f7037dc0e7c0e36030aa27b8287413d42874253d0e7c8e7e473fa37b80df006fa0382038980e181714025d224bc266c1a4467f410050c0888cf0234848482e56050c452705ced166c059a241d173546f7038f81cae0a3744738b678200a253d0dec0e16020a212e9116e048c051ba488842341005129e8604438c21c651bdc06f8037b038580e7c0dfe020a212e90c2a88b7059b9259822487aa850f257a451bc1c192dbc86fa04f715e28ac98117423a4131025d431b83dcc1be01c4c133608028604483182d9d16cc861542cc8169420a437b839d4321c139e0a1e4af4851c85a386158302218552cf696e40e7d06340319060d837c0e678b1285b2838325b792d0486fa027c95e28302238590e1896b946f701be80e300e7f050f21439139e44be0c088c87061f851d845f165986f7013d88c5437b80df40704038616bd830221c110e0c8dee037d01cf80e3416ce0c2b0dee037d038580e0c5af60cd88cdf42a88ccf8aa2060284e78a1e8667866d837525ab51a4e591e0918261e130e8708437c0e1f8b60894f84a7a22f808ba0ff707e784ba8ac993b185cf047887f721fe00fcc159322490401470b21c311bdc06fa038c01be4b2ec3f1c0fe211241fbd05f12d5b15870c0506ea43762349c1a5e06ae06df8561c603417c4603417c40c800c064aa30ca684a7a19c511ac05ce023c22c1c146e8562144d08d60f99057542be8561d2d0c19560b9205ca023b223bd117c0fcf2b270d270d55094e4338215700abc0abe04ab04b309bd44ed43574117425d43fb90b9c171a080287044383237b80df406f6038d165d8302248480c2a8a1e48c4073e82da2349c6d3c28790a1c89ee24251117463381b851a4e06ce036a81b7416de8c0645e3059686f7a17790df039da0b74955b0dbd04490fdd111742f301b8526b4301a2b101052082884ea0c2b04490f0d159308e9044904478f2f855b02abc793c1be071fc147915fc14a610fc8402087d0867081d0ace145f094f44d38130025342539180c84bd127f094e435702f98258413b428e419341cae0e872bf113d0094b0b2f16cf0b2f0b61040144a7a395d0e5c8dee06fb81bd81c2c070a08a584148ac10d26820023498081c9580421216108397237dc385415d50aa815822b6b0e57488c041486830c0682d20414836ea36fd1a4e0d2f037081bb0afbc10051cae872d46f701be80dec0e1603830423c20a44e80200412c1203c371a0c90063e0c1b08df4376a1a64352c100110cc086f081d0e67437c072c88a504148733245acac9c100110dc0432081d094f42f4816c12bf884d204d384ba8200a1295094c885e281b0c7616cf11172b0104b04241093f824b016905df41be0384419590d00337e08008bc7049fa24f9120e091f081d0e3f437c0719836ea349c0dc215602b9d153b0e6b071a0a1d108a2b1b0dbf469781bb0ac04243c253423fc253424f9131c180a0b3204e8048b88468200a28790a1c84e804f784148200a111808841052180e8dbe46dfa34b81a5e0d6f037615c08603a351d0d4a8d2e034c835bc0dda05064507219590caa8626030c860d8352811c108e288a6022a155282002301d1a4c06e10ac02375d1a5c0d6f050721419137e04e002072279c306c22f80a64051d428f215a0276c2cbc2d8c105108d00b460b8d0c07469321a611a4e0699035b01b90141c85064270013c4306c253d134c04d409750599022e0b7e84bb04ba8200a41cc213e1052147c8b060a3b09ce143d094e42baa2678133e12c20d5c8d2703750190432b413202fc41959141c8dd746970d6f842b10618603a1b290d98956a4693834bc09c006e10376018350c9019560aea8ac704df015f90d948d974693834b80dc20d6f0ab00504866fa55386ebc477c3654301d18cc5082143c850d452f8500834a86d6836ea1b791a4e069506d381b580b6816ea0848103a096088c7081d135a0dc30569130f0d2e0de504c20bad06420832a11581bac92420a350b36108d06ec46978dbf8379234b86df41411084c283a0ad4147a14cc287a1a4e0d7e0a4d0b6746f70e5784a7215d50ce0855c02ae81578157c0762076383bf80f0007a403d301f881f8c07ea07eb02558095a141f0a5fa18c029aa07b54296853e00aaa04014302254682a1612960914211a0802891e0a86812990914041449cd81f692a1e07c94298114384ef850c8547410050c088e0f4384237b80df006f6039f037f8082886154971030fc187c14fa108d061d061f0b7f8200a40ec4a7c10050dec5036108e14f5023414f482aa85758a75214c00f9294ee05a314e78693040e848f012540fb489df297514e342d701258094a84304707a37b8380410050c0890784477a37b80e0c873e037d018550e12072d061f0129510bc16c20802894f453304508225c873e473fa469d1bdc06fa040f0383c20f0870c08b501295173c0468049303f3908e894bd097514bb295704f122eb0452022e93b28a591179820022a390d8c8d8e469381a540d6c0694277d0e0f46f701c0008d0049602d2043088f006f08200a525c22864f960800949f05472485d1a4e069a035b01419084a10f208008c0744f3013c80c1a840e437221a6434c415d514ac05300299029980f928f7f43daa514909e204f00a4501554a374100108028c07431a849e1140c060d469381b890dc886bc034a81a64145c8a2f46bf81a6008a406420327010391f9c8525420a82e78118c0414488c84758200a181128be8415020a21bd90df88dee037e8395c0e820615483183f390b944ef208008c074207234990d308d27034c81a680d6c06e4021e0183509c0283a080286044a222383d0e148dee06fb81bd80e7c072e020a21855166e05ce16cf04a5425322478287a1432054704ed03ed41005129e8575454f815480fb487d244938243c091240e622d612ea08008c074363236391b1e8d27034a834b80d6c06e2035081b00148e85244232a10900c900506431a860d8200a253d13bc140c09f8a14c014cc09fe4717238bd1bdc06f80707837bc1c2e04a549e904a682532122820a410050aea860442170217c094a8e0f4385237b81bee0e2e039f01cb80c2a93f1452b014c014cc04fe43daa4fc90c600c3e02d8215540b924f3e0b9c2d9a0aea939303daa14b40aaa0c6e27c7094f4252a1299124e090e09750e0f094b041442e7109f89d581e51276c87044383237b80df406f6070b01c249ec449086b7417a00802894f4252a1299085c041444870125025d41001180e86044423813f009f4061543e4a185822ea060d4370a1b911a4e0699035b01a600a0c939e0a090c07432104195230e86ea427011e082e7132a869386ea8497017a0252c4e747bfc2e78117c11e20c9007c942e702358477c10010aea84d002bf21b291b2e8d270697034981ade0506421a010e4207420bc2074190824864196125c12960df037fa0c08864d030aa31d90e7c8dee1d0f040142baa18112598137a4284018b0225c9035039f21d051bdc06fd037e04ccd14ae052c03e4a3dfd09ec0414445b811d108d20a4e24cb0575496784d6526d6136c03e924dc0143c927902ab079489b5213a41bdc070426710aa70aeb13640aeb0575430221bd80e7c1362030aa13e00aa21f6a080285754275013a4082887d244f782a783ed4349c36ec100525f484de098b01e5126361123099921858267089ee027c81f25247e883e020a21bd90df28dee037d0383c0e18134007bfa31fc8c3c253d09cc045d03e9212e923c885e1024a04a58302218550e8286fd037e01738973c4ca022de121207bfa461d0c840fce45cf04b9d0bd241ce08008c074311027b809f0060d43e4a1f690dc486950350035fc1b1c4ab60bd2450a09d204e8030aa13e420a415d5180e84d002f3015f90d948d9646cba349c0d2a0d2e06bf01b840d7a06f2066fa337925fc060d490b818900fb48524027a87c98603a4790185e12af0fa50575481a828792246071846f701bd825ce8b9e07e7249e40f2884d00970215f918fc06cc432b234bc3764100511de8478421601051116e12461eff05754603a13400bcc057e43652365d0d988d270697034bc0dc206f203760183519bc86240cab040144a7a4b1c2bac1005129e8575431804ac914ae052c03e4a3dfd09ec09ee0909040d4143c8718438ca37b80df006f6070b038fc082888b7023a211a4149c4866253007c9463392aa8517813987bfc291d151c884f08cb1278469381af0222e86e2434a81a801afe0d8e0523a23180b9c08ef4382240d51bdc04de039f11b982baa13d409ec07da494601e5109a0055002bf21b291a4e06e1222f0575463381544222e921743712349c0d2a069d035e01b100d400d7f06c7017a08e8c1051116c12ea082888b7146f05e823a50c0746bf01b840c1a8c4606238524869381a540dba0db602fc0602821a810e8207415582bac1bb10afc8d2f0d9904ba4234917e84a7a18110e300e3e050f21475146e861d02b501855097490361cff048c108d0604430aa47d892a437b83824253d0c0886154909239f91cfe88cf037c01be808e88e46038601174146c45ee08a4045c08fd914988c28519834a86bd8274013a4907411d108f088c60523a35f91afe8d27034a81ba80dc40655489586568200a18110c9a04f604f7010510dec8dee038201c601c7c0e87023a228790c748a4e030e851d839021be86ffc253d0e08870546f701be01c2c0e3f025d215a851bc301d0d8c06e10547a3338306c10050c0889ce04e7810510c2a86fc437e87418200a253d142e8718438d237b80df406f60380038580e44070608f681051119e47d21f9c8dd6432101a540d7a14660e088dee0e7d04744477a47a908ba04ba449301700218422dc11ac11d20ad428fe129e847442952117415cc12ea0e0c11e20aea8aa7033011de869706d28306a349c370c337d14de86f1434a86c582002103910ee8d264693869a8517228bd0c84116222da466e0800857543022466c234e0a1e426f046e40f9289ee027a818550fb489cf027483dfd0fa4852c0517228bd153c064205372106422c410010aea8604452b8291d0a48846543270213c145e0f7f44e7813980c2a87d2427c0462c3ed41890324c1005129e873e473fa1d051bdc06fa037e81c101c1e070c037e118f8200a253d0e30871a471b237b80df40df7037b038580e0c070a020a21295094c841e23010a9e151d07180a1d06f646f707188517a19590d7a86951bad065646178cdf869386f0848711028315061584a7a38580e4404ba45730a4f824b04a5839f237b8707c18350c900655429221ba91a4e35fa1bdc1c8a08d005ce11df0718482fa37b870b410050aea8604452b814b00f928f7f488a04560082886fc437e81d04225c0a1e42872273c13dc1856129e84f604678143908e8912e422e81cf91cfe8dee037d0383c0e1804a5449304ba82baa22dc08b80f7f47e7214b0832c1738839c10050e088706481aa37b80df406f6039f01c240e34112e0252a12990a1c842002170414838c0a1786f701cf8897413e430ac18110c7206380c2b0c0742e6823581f9c87c9463f01920306c1734820c17240b9410411f9d06160c1b04f60a1d0401446b013d808e884144382237b837b4301d0c620c670c1b040144a7a1c610e348e3646f701be81bee06f6070b01c180e14105f0252a12990828890e045b812e9099411d2129c867045eb02f5c300c1295094c8494024404ba8200215d5180e888f0224040990a5a10a80867010391a4c8694434b21a611a4e0695069701a641ace06b6036881ba80da00d5f0372042ad215e0b960637819550cac90d54302818600b4041860aea8c074306a18980a0a850642a904e582002301d111e04480813242a0081c8d26434b21a611a4e0d2e034c81b380da206ea06af81b9021568b960637819550cac9065063f842bc0c1a86250830a2d5d0bc42cba129c86704677033bc258425391fde07e5096104004603a2c58162e07e203f6a401520c28d270da30401484a012990e12870a437d037dc0e0c072e023c220fc5b3c1005083c0421023c241e85b3c253d08f088ef422f0233825d4100520fe04a54384a1c290df40df7038301cb811de842d16cd0401442b8217811de8b66438321be8396c10050e080e0f0477a215c252c1bd90df28dee037d01c101c1e070c0252a1299129e84784477a1300099412ea0b9406420cad0b9e02cc0b6785cb031bc5ab41005129e871a471b21be81bee0706038501295094c88570493011d1098012ea092a09ef0252a285d0e148df71c6d04a643022383d0e108dee037c01cf81bfc061542ce88468200a253d11de84784234011a808b8045e020a212e90df286fa0e190604438221c191bdc06fa039f01c68143c8a174316018e430ac1005129e889e044f84748200225390f6a0f6e03dd010390960869646970d5f84a723dfc0f8812c20c088a7f429e218780a6c86154392a37dc3a0418110dec8df6437e237b81bee06fd039301c940e820536030aa187829ec1001129c8d260357010390fe012c2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21038 25133 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21038 25133 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 121, 125, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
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
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b103 b106 b107 b117 b124
