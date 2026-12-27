import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863536647) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (.fork (leaf 44531361898505) (leaf 44532435656719))))) (.fork (.fork (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 97316511015053))) (.fork (leaf 88520417992841) (.fork (leaf 97316511015049) (leaf 97316510998665)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48930482233365)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119307280507017)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 119309428007049)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 18143888236557) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 130572843752768134553338000)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953443865)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933703852103)) (.fork (leaf 44535120453641) (.fork (leaf 48933166964745) (leaf 48933703852101)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 48933703852041) (leaf 57729796874249))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 44535388872717)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028331806791) (leaf 52232238784527))) (.fork (leaf 61029271330891) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532717255) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933972254741) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 65426915254343))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 48934106505241) (leaf 103972048137830297449857048))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136904298930391)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 105785658228184424664121374)))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65428391780451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4292897))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4243773))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325717) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349))) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4407775)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 9664421904)))))) (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 12080341044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcb254897b074b01dd81e5c07a147a383d3ac2dc12591ffe59204475012780e900eeb03c4a3c5c0f1d616e1ffe5902428f01d481d4e077e03cc03e681f360fa603ea23eac0fac07d803ec95fd81f3e8cf604f791c000978590542a49641c8cbc3b5e941c8b6b6ef9540545b5828ee57ed636116d658fe43a558ae87ff963d90eac075e43b003b1c16f6585a0eb10fff2c7521e040f14878c078f016f81e0e8c1e2be9b283809f01d9a1ffe58df2c72a319cb0b63fea1ffe0b7e07fb81f84b0b405bc1faf0fff030903f1c1ffc07fc6c2d02dec7ed42eed0ca08fff2c31162c50bdc0bde0309030b8185e0cbf033001d841e340fc707ff01ff1097858be427c1616895d20fda6506a722919ec9ffa1dccd85a07ed2110013de57d3460b828ec19ec472a0d8b048401bd74b76b15e87a0b0b358ac479b03d3ec2bc3ffcb144878103c521e301e3c04bc2c2d03c1d19ecb6de1ffe589007fb83fe81ff607e103f1162540ee2d85a07ff94ba108803f5e1ffe04f82be9a3078a94c3f5eb0e6587d2c4523f381db484f8b0a30bbb43283616d18ce0c6e031c032f80ffc0774427c15f4d183c52750fdd041203ab01d801d8e076429fb23a3909f00c1e2a710758ac36a10480eac53f6460f152e43ac561ad1f9d616e1776d85b45ef8319c0ffc09ef2be9a3078a9721fba1ffe0442074781d281d768ebf0763027bec28c27bebfd43fbc13df615a0f4940161ffe0eba03c403fa91fec5847475b83c381e7c0fbe03f003fb80ff457d3460f532f8200360f5102c0749077501e681e8c07a62a4f1538879bc2ee9b05685e503ed03f3cb05a0fdb467b012f016fc0a3b232ea2ce8166e0ee758f18fe6856f859cebd941001b0448408075303aac1d7c57d3460f15fd8757c2ee9b02485e407d701f9009785813456f833d816fc0a3b2373a2ce8166e372f0ee554aa0fd9580b477d81f381f3c57d3460f152bc3e855fe515be57fc2bfd210011774854e054f02a7c0aa00807020301780178c0c1eafdd040042050307abe9d5fd50f000f0642df5261aa5e95fc81f6f501219ec0b7b025e028edbcac3edd19ec0b762bec03b6912f40a3b26cbb5f84aa76854018f191a92bee51a900a7c0a2f03e335f681f748b3757e71216446fb77ba35202ce809780a3b206dc48487ff91a90add256ea2bdea23a808f0047904a30251c1d1e077603c523c681e3e07666a2b83c1d16743f2003c2a28eea45c3ffcaf608f2f03cd03cf80f428f4707a7152781e6e85be2944212f0f6d42eed0ca08fff2bcba2f6c0bdc06160617832fc0cc00ebf078b81ff11dccd79c2a0823f6916d60b3a025e4470856f952b00fe485be067b54a287ff95df01ff60ebb03c483ea80fc40fea03b8b52981ffe46a407ebb36e916740a77053d829f80a8013ac4a83036dd1b74867c067f01a700cfd41460ca0d74542e2017140b8c0b8e075b83c380fc00ff603b835db516d65410456fd4b785ddb1a90a37a8adf059d048dc7e400fdf467b142191cb4872e46e301b9809780a3b038b01c840e540dd72264a2198891a4c1a2ba6214f8145e403803e4a1655165cb3a9042f3023a3520b3705f481336201c011b108931932ae748efb03c001e380eca8b7e2b9e94d1878342b7c167404bc9c210bbb432822df8ade856ff456f833d8ae5c8c6e0637832f8147718ce8d485720453f04eb1a1068db746dd21db10cf80cfe059d01a700d68067ea70d571b47cf01db1167404bc8cbb5713076d812f014761f5a61f69197596066f9e8d480b3a0a0d13068ae1a0a3bae1107ac47b5213e4147604bc9b0b043a025e11a909a8ebf0f631a21b988d4846e589550bbb432835065a8308bdf0637018e0197c07746a56152907f3c3a981d560ec62029a1d190b380b3a03aca3abd8e391d0208cd5b9a082004a5074b541187ff91a90ac8a8ceb053f0150027588db746dd219f019fc069c035a036180cfc06ca2b572209c11d4094604a383a3c0eec078a478d03c7c12f456c745b582dec6f135062ad700f076936a21987dce3a8e0a278136509b48ef750a283be90ef4d01a027d53008aab0513c9fe484d9426d21de9166e501a027d0ce1c3c2d59a115be4a2e1bc4a2dacacfa897a2b50a1941197e0660075f83c5e841d5a711d4c0eab075b83b1aa7bc1941ad2c5693432f032f80f1d420e0f000f9e03f05075ab46a3bec1e1c0a3b232ea7488fad41941ad08507542e201714171c065c065d928667f9428ec2aac04d9426d25138a034149d62cb0fff03fe03fec1d76078907d503fa812ee0a3b0aab03ffc09b284da4a2713fc9a03407b8459b8ffcc1ebec8710fe10fff2b2f81ff01ff60ebb03c481f881fd454251faf097a14b7159551d4c0eab075b83afc1d8c0eaf45bdd45f85ddb59410bdc0f17297d8fdaab25959350b755062a5ea87e8a8330efb03c003c380f1c0f0645bdc66c820023ffcac528409047503bec0f000f0e03c4a3c5c0f1c097a2b1b952e478342b7c8e04d53b45b5833d80a2c4cd04543828bc0a30077c477b323f48dcd10361ffe55fe4413811e008f2047a047b02518128e077603c523c681e3e097a2affa2b7c941c8b6b067b1382d147606f446f5237ad1bdc8dc6037201b980dd20e1a0398039b80e50072e039e158000bb88bb758138194172145cd2a8aa2eeea9723c1e1776865047ff957390bdc0cbf033003d1c179e0bd603fe225e8abce0fda6abca145816f60cf60517814601f2e8f864220340b856f9283916d60cf62af0a145aabcd55e518ae051807c33574d1b8c06e206f7886b05886974c037b2373c1cd5574218ae0e67039c818440c82327a0ca08fff2ad4217100b8a0b8e075b83cf80fc00fea432e032ec12f454b7456f9283916d60cf602ed239690e5c8e5e46e301b981b9e06e206f581bc4147646a4250c886b0092884956978056dd805609f61ebd0fff2abca1458ab44879a2ab987a1aabea25e8ab348eab2ace152e4757d1a906748c4eaaafc54186a4122dacab228f9e03f4033d8aa134dd20ca0d58042910291c1f6c0cf6028c03de9ab0e21ac884d06e246e3039680bb8c46e45cb82cdc3e9433d8a08eddf215bf52761ffe0ffb075d83eaaa6143ffcaae2556d43cd01e851e8e549e2a5c8f378200220381d4c0ebfaa3d556943c003e780fcb547aa9c05566478bd4df85dda19411ffe553b45ed830b8185e0618033002f58197407fc44bd033d8aa828adf2aa4a2198435886e54373155098d480b37271112c54805607ba4a4e9fb8a352028ec2db289f603d8b00ad166e403f0fe50fda5869028ec0880472a0d8b5437aa6f954dd12f6074aa9570fff2352154791d4c0f2f03e703e781f548fb62a4a225e8a9c2d4e2067b02dac14763165427d027d80f688f566015a2cdc15d431d60fa50fff2a8d03fec1d7753128d48097a2a84215381d56079a03f415251a9c28cf605b582b7caa12402b03d6227d81477351e166f33da177686505a38a31bc1e9c0fce02f402f5ca9288cf605b5900e5a9f00a3b10d62408a661c2b7ea5cd1a901d5eb13a57c6ab140243630644af10ba480dcc0e5a473b037180e6c4daa583225788a9c88549663d4cd04543cdac851dd4aeaa0ca2daea4a41001092c8fff02048102812760eeb077d81e000f12878e2a4a225e819ec0b6b2a66319b01e0c9d227e1954c7562807118611644701e0d078469aba2b7e23841e840fc207e226dd3525115be0a3ba93f0fff03f121f94a9641f720b7c0440a5110ff607eb23adc1e1c0fa6a951054e075701e0aa2741f3a99542b7c16f74bc60b394d0e1e6d40160b7c1edaa5110fff03c4541a87ff81e2aa12c33d816f749ca2cd2c72c4961071e85b5d2f1856fca2e85dda33d816f6549545ef85d39a510c7220e735350a6550fff2a38a2b7ca8ee5489447501e29941c54780ecd04bc05bf337e87ff952091df60f0e03c4a3c5c0f1d4ff61ffe50052a3d01ff01ff60faa03f103faa6dd5504180d68b3aa7f3040047ff820381d1e0ebb4763540387ff951791d1e074a075303aac1d6e0ebb475f83b181d5ec053467b02deca510d45f42ce136883acd19b43a343ffca84850052a0c35149128e078a467b02deea29c6da0857217ca0978b6de1ffe544d43f121f940fd14d421776865047ff950c517b60c2e0617832fc0cc00bd6065d01ff119ec0b7b025e028eca8684a0d697631ca8362c30d2156301771206509a6391486e543734635832823ffca84c865e07fda33d816f65288451d872299c125d3aa8360a3ba5e70fff047503bec1e1c0789478b81e381e0c8b7b8d0d0fff29950feaa853d1bd87ff83f5d0fb80fda07eb03c1c0fdd50120ec34fdaa80607dc07ed01f401fac079c07579501109f0076e44bd02dd9f5bc2dda8c8d2838a7f8424903a3109280ee00b768d0d04f8059d1014c8d48043a1f0e44ce87ff8104408240442022302238089004a403a403a9c0ebc8760076381d90081c0b7604f794f69a7b68b37059d01d691d1c8cf604bd028eca736cdbaa5ec1d62a734075a69e901d61a5108cf627128110074742b7c19ec04bc2352028eca78c9556421d0444c1d1c874e427d3380a35214f0da73efc361774c6a429d1b1234246e4c1a17c82ba48a73e06e6166e0be901c5e13361f5cb26800d388d3e4633218c90cf80682031101b200d6c0b2e42cb21740158e0ade4a8ca17f8ac551a901d1cd39f29c6d39e828c33dfa3520fc581d3489f666ff46a412e414d0d15be4a3f0747233d812f40a3b235205558a70a8a7e09d6236dd1b74867c067f01a700d6806ca9fe546a429bf92c547e2c074e4a50533985dda14601d3e88ff0320816b09bc086e6073b045b5372e7a7217768552055302a9c0aa80eae03c103e780fc007e802f4817b01db68cf604bd028ec99f889f6027d01eb11ed4cfbc428c01ef93ace8641047f81b980e522d5aa69e8eae03c001e080fca07e803ee216ea853d4d0d11d40748077d83c381e2e078e0783216e8a51084bc09833c35a35214c28a6100650699da32fc0ec253291fb55331698987588473237790de28dc606e781c841cf40e5e4c95532e47fb14ca87eb42df8a5c250bb698c87ee82df51bd85bb82eed0ca0d2e1298ca30b8185e04bc298e92ba4a5d88a3ba5b546a40433011007c643b9a8d4850bb69442219808803e320ee946a4025281d840ec805be2936a219808803e321d1d46a4297f2251c1e340f0745bd94a2110cc3e3202200766829a0fba43bc54bec0eb00b76a5eb0b7b297aa12940ec2076428c3d288a97094b8e841c2b7c16fe4e06a5110518051781f01203c1f26a5d4cae91dcd51bd694407ee87ff81ff01ff60fea29368fd787f783fda8dec3ffc1f548faf07db5218824aa12510e35185a8d484e220d71a153009f409f60ba601ee90f628c3b29602305c0c1c1444464f21b210c74067c06d5036f80c6292b3429483339171e2ac60bb946a41f6f8fb4d286c462206d5236ad0dac867c067d833f81a7e06a406b7035d81b6e0d46035d036fc1a7652a5428c028bc1f0c8f97480f21b997d6d1a90962ad13a29469478c1f0cd29a42bf2fc2c1f2ed140203d0400464fb1a900b0c8b0e420c8205d099c042604d7aa78d2c648cc77db70400453b029e809c884d6711d0bbb432823ffca4da8c670637018e0197c0ec603b201e381e3e0f4e03ec83f380ffc0ffb6937a13e095d20fe7467b118d50dcc072958c5077444bd402287ff9499d0a3c0ea703bf11e683ea43ffca4c08ec7078f01f681ff48cf655950fff292c21d800f180fae07fba33d88e84fb96a42209ef07ff948f508200442022302238089004a403a403a580eac075e425e11c6c0eb4cae90747211c961aa0dde4378a37181b9e0e7a072f346387ff94854a46e078903c501e868f9d486511d40478023c823d8128c077603c09488c0f0a8b9702ae016a91c9e872846e301b900e6007190df70afaa910225e895d21d9aa4348a960803239e91b8c06f49c1152020925479a477d83cbc0f9d46f61ffe0e8f075311e6875dc3ffc13d60a9702a601524a40e8442074783a983da83aee1ffe51fc44a301e298dd086f446f5a37180dcc0e7a0397346387ff9479ca3ec8e9607978fb943d0c3ffca3e2075e07d501f868f1547a5088c044803ab11c6c0eb4cae918068e8ea8dea1f38f6a43ffc0e900efb0f798789828c3ec287ff91e8515fe4ae903b8a25dc147651c728e81472d0a984a511589a1b980df20e3a072301cb23c2437790de08dc60373039ea6de4c2b890b22c602529a643837121b950dd08dc6037301ba40e300739039f0399a3b841941a32285c402e282e3809440fd668c9142191cb48e5b4397239791b8c06e403730373c0dc406f20390837681bd606f128c9a2bfc95d2077044bd146590a920a36023a2239d2d480456421101180084247208ee50495424a3124c82751d007efd1c8e84341941a176852205230291c0fa0d17568c301f498e808a3b9c0d0aff02ce01db112f40440051d945d90a9809f61589a1b981bb606f01ffb0125511fcc2ea19ecc5961ffe46a42897a33ac0cec0cee053b829ec14fc054009d6254181b6e86dc46dd236ed0dbc867c067d833f80d000682034c01a700d4406b906c3036a81a6e06a5033f01b280d4206b8034a05110a0a2076c44bd028ec9c0c2b13650621b9855668e26054da27d809f40f5643da22cfc5f722dbe0dcc072e05dba17710b9c0b8f7d910400424b31a90105c089e040ba1285372c084f02988a78c4d7c33d8a1fc8519270701db112f450ff671106fb4a2144e061589a1b981c4c0a9b44fb013e81eac87b4461d8fc159bac1444430701b210d94867c067f01a540d440d5e035881ae41b540dbe0693036ea843d1a90146e0a3a03e2a3de99c3e126d270e85110964891cb7dcf309a0fa504bc051d943e508cc4ae95ef346a403b62110062caab136506227d809f406e6271103d590f68872e061d82edd0bb885ce05c782cfc884c0f7a428c01498098a50c32868a51110c1c06c84365219f019fc06a2035881ae41ade04e442bf01138156c81220800c6a41f69b2c551b5686d6467d833f80d740684069d8dea410ee884f135f040063520313840184b15559504ba16f5b1c06097850ac234b81fa558a02f8d4373037ac1cec0cf6051d87d6910cc21ac25da876ea574942a53db4fbaa0edc8cf66f8d0bbb47ff81548154c0aa707cf01f800fc4881b040f817b00fb884bc2845b2ba41f76c62a57c6a21980dcc0deb038001c380e340af6467b028ec182eeee21db6b7d84220015309ccd1a92714419410b8805c58e4b46a40675829f80a8013ac46dba36e90cf80cfe034e01ad01b0c067e036502eed0ca0d05042f701858185c0c2f030c05110a0c288660aa10555809780ee647ed228ec8e541b160f69120f8a278df0c7dce04da426ca1ee91f2e8f86426202668a034053403d8a13e414ae1167139d15427d730bbb4328340d117be0c6f031c9410912f40a3b0ba721ce51b8c06e210d6402283ba228ec2e9c873946e3038682888154217f3062616f860f7644cd0c36c3e645110a030d01c0df68de7c3f583ee7026d21365428a501a280f140802940076e476d83b590ed4ce0c4ae52df0a3521370e246c25e8293b36168d480b6e614f040063490bba820022ee9a01284bc0aab13fc9374c37c3026d21365289e0b3a10a2936158d24528209780fff1f5ba2cfc5b7c2eed1ffe0414026081308130c0987074b83bb80f3207a003d121e940f50081a040f017a817b40b7e9fdd46a40aab013656f872c5a14760cf627f3a27ac09f04d8544bd0ecfa7d701e71183c4fdf425e04dec9c46070e76f70c57235213ee01d9eb47e44bd1330113ec04fa03c8a3c999f788571057382ba8636093aa155a21a711a7493ac0373019f019f60734073b01b200d9c0d9a0308832790c9c863a0643070aa44751a90222614360aab2fb2a35202ce82834043a22468fc581e4c8791425e013e666042b7c9d2a8aff231a21b981bd6070c038701ce01cec04bc26602b504150e0a8e27aca21989f2a851805178e3080f2887964767ae376712d3ddc1e4c84fa027c8bfbc60c88e5a472da37180dc80df7073d037689f0c4f5a0f2d0650450b0129911544a1602320b8290c540661432610bd917340ccf0327215e962ec13a89eda89bb25742315c08cc09f743842373c1cbcc1928d48079144fb03b3d9c4aafef27ad01e591336157a27af132c88054133609d63aaf862d818b8995488cf95cd13420a25058c17f78c1911cb48e5e46e30373c1cf407081dbd93cc40f2284f904fb03c991d9eaee01e65012510900134203cb22978133647494abd0286d9e7004fc4a4a21aa12a84868019ff0c9f63520b2908ed613ac099b04081c9f43ffc18ae09bb276c213a813ee846627918326d9d4a8c86059da125109013b9e0800c6a4031d0b1e1182e0c9a051301e5914bc099b024a212559dfcb7fe0240023dc9e0e143617d9244111b6e867c034e01aa40c8c09af57f581060a57c3ffc8d480b3b435e219f00d900db70a4924eb239e43ffc092884954240023dc9dce0b3b2775a51110d9086c9433e033ec0d520d5a17f58bfec0f28bb590f2d46a41bff050d89d30beca0d788d7a46bda19f019f60cfe067b835380d5806c80355034ec5ff614441bf631b08793213e81d9ec6a4024a2125511ee4eba064f21420182e079442930b2908ed64d9d09d604cd80a82ae07464fa19418d480530065b219880cc284a6431501191705419410c742c78460b93abc0f28953f463f011900cc2862a5c152feb4354a1aa93710867c067d8219c19ee06c8069d3ee7a3520326d193c850806430305c0f289436028c0bec90928b7fe02400fc412208ce6f9c610f3b657483b3d12f44cc0454382a3813ec04fa03c8a3c99187604400ba60e3089cdc4e2223520aad19c9a06e606f3837ac0e1c071a024a2125509004e53064da3279190c0c17258aadff8224cce3046332266e37551a90556886e606f3837ac0e18070e038d01251092a848027269394c19368c9e428403218182e079442931390d275886dc49d5233ec9c608d5a5ff705a8057d2df5d19340ad60513048a823102e9c176e8e5b472f21b901b9e0dda037881158238c327d8d480c9e42840305c0f28b7fe02628317d707e06261c3201e5999684e32065b338c09d5419410cc5327e1b6e8dba433e033f80d3806a9033f0353dbf6418c597128529256704662574aebd83734da6a35201a052a7c97221a4c9ffe3f8f06c84364a1b291b2e867c067d833f80d040d1f034e035681a4c06819c1f074888e146a496d904b8021ccda5885e4d85823c011e59c0c7a34371411e008f2249e1ffe4ddf422302238089004a4074b01d580ebc8cf60220012f01d1ccae903ad2be415d2406e6039906289722e8bbb4328337909bcc05f2463d82ae817ee066142c531c3473d419410ce5378617768ad70304059683388b2e98079170832823ffc9bae8cf6033c833bc1f54470a0cc34dd59b8f054099614dd34797aacaa6e8a1f3a3a0cab2939148440025e01b890ed88dc6257483968209a1f4a1ffe07a107d501f866e0d2ba48e5b2ec69b6e8fff257481dc5088136ee58c0ac4e8d491e8e1ffe46a425040fd7a3d0a72290dca86e8437301ba40e7c0e66163006fb81477364209f409f663573087080922a1c0a92c62e5fc8759e8d482cdc164c4b6ba31a21b980dca071a0399466586af2357d0cf80cfe067b81b20fbbc2ee99b0a85e51ba503b9d9b0c4af41fb706e24372a1ba131b68dc6037301ba40e72073e0733204c856fc65e820022ee99a964d4842a702a78153e0550075503bfc1e6c0f9a07e30201c080c05e005e311a9013de4d64076d2904c1f6ecd6a07dd22cdc8dfeadea60c8afef189f239791b9e06f1663d046626ab03ee996f046a407dba7f20183c043a057721ad10cf80691099b2bf0a35202bfc0b382b7a499b21a450cf806b4156483edd0874546612f6079a14cc4a5584f782eed95fa4cd042a902a98154e055402f883aac0f0007e4040d8207c0bd205ec268aa46fd0dcc0deb038001c380e344d2d459d02cdc99ec3b6e8d4807dc5c72a2bd910cc0c17268f31dc41db6b4621a31a39691b8c0def0390b17a87ddac1915fde2e92072d237180e6c3b981dd83086a66a934180fb8cd096352046fd6fae06e6076da1c687c64886671cb462a42200bcbc76dd1a9015be4cfc4233050681ed491bf656ea1b981bae110618ae0edb667ba1845556a1cd299ea33a71f7746a412e4055580b584cee03272aad473b4194199c60f8e451792c541ed4aab4446301b98619e873836ab06504324929203f740661473d239fd1b8c06e9037a039680e720df621430c9e860b846fd0dcc071a057b422f85ddb2f29098204c204c30261c0e940eeb03d202068103c05ea05ed4cc0862b8399c0e726c9e237e86e606eb8379c1bd6070c0387038bc0e680738073b0245a64f4192414d6289a1a4c926a28ab46a4053d049b512dc20140a221455860b851110c9c86c846cb232180cf80680034e035780d5130ba68c419869844cc29664d21102573d1a901d9e859c079dab5045fde30645dbd839691cb68dc60372039e80e084c562638221982a8488ce0234010d810ce04946561833e90cfc85ac0793233ec19fc3cca035281a801b7413ac216e31a9012ac3b5b0881a1e5914bcc3868d484c6b42a004eb176aced1a092cc6a402532255876b64c5703cb300a81e4ccaee04cd8297809b2869c433e01a44266c04a142a0a14a1d57c14d8bcf419418d480c170a22218b80c9c8c9e436421b250d948d9646cba32180cf80cfb067f01a000d04069c0351035781ab40d260350036e80d500681099b0550876b80796661703c99136e16810330a31f8982207945d44079184cd829780a1c89ae5f5f0541a352130990881308e8d4804945c5812b00767d1a900f38cc0f0767a2ce828340f264220cadca352127d9266c8691469321a510cf80cfe03413ede852d018804e74315c8d480466060f0184426f6064e464f2321897dc3b7b25ffa21982aac911325268f26a3520fc34963a46a41f8b01e458d484bf0079dafc5c1e4cb7de4b40814d00b581932806091b160c90650635202cdc96040f3b56a08c1915d240e5a472da397d1b8c06e40374839e80e0807141dbd8c1941e4cb201434e234e91a76867c067d833f81a7e06a4035601b201b6e0d4606978357c2758c87e963e4b8b48dfa1b980dca0deb0399039d8977c1d6003b7286b0d8fc11980b384af1075783c180fd807e965daa2198d8fd1a9040fe8c1723721b1b8200212591774c6a4053b829ec0c5c13ac4a83036dd0db88dba433e033ec19fc0685068f81a700d10067e03650136509b4cb8f1c7d07c990838081742150134408d285e644a78263a34b41001092c88eb023b1f26a59f92bd25a3c1001092c8bba464fb1a900a82853102990fb6d09428cb645f3822780b90101542552fb80587c7118237e9bee03730e45d31448bbb463f82e5c0ab805f24305422ea3aaac33824b31a9094c00439166e011b111aeacda167404eb096aa9444436421b290cf80cfe03428347c1a4c464e48530253d62dc1001092cc6a417d20fc347d72869c469d21a790cf80cfb034001a180d2126ca1d5e0f0603f601db98d4805ac2126929803f4c904c1d5e07ec048b121641ffe46a4059f92cbd182e3eb7650d02dbd0fd28d86529147f5a20090ae8558c0494424aa23f87e468dc6039c8327958dc787e8d4806324633230d80c38842215be4b0c8cbb13ac46dbaea380cf8069c035a01365961a136a8d483f1749d6236dd1b74867c067f01a71bda4fc0a37e42ce8166e11bf437301b94363ea1ac076f30fb4172f01aa8d480aeb05750fadd1d7d1c1a0f300f9b257a03e7d8cbc0ed7632ea2cdc67341f46237e86e603990e45d3144b46240870d5e46afa19f019fc0cf76f8b46a494c304401d9f38b0092946a4053b04cd90d248d27467d81a000d4a06a1233f46a405dd32b490bc807a403f201ff8559207ec5f8f027be32ed293889120bbb6541225ec0984098603a503bac1e6c05ea05ed03b3d09f04aa0655a2305c957e4a605ef32ab442ce05d300dcc0f3b46f581c680e703064424a24472554d1dc41e76aab456a0857880dcc0deb024a212990a6c095f09e30650464f219390af8968105b3019850c9886697e070650462b81e7116744a3f079da5788237e974c183221b981cb48c1e021d037ac0e680dc60308812511cf40c9e43272b8202d022fa40330a4cd80cc40c7e1660879485dda7d690a9c0552055302a9c1d56078003cd03b6d09f04a6303ee22ce8947e0fbb57490578860c88e5a472da37180dc80e7a071f128e4947c07ac460f010e8891b27da15be462a42ce11dc5288886c843652365d0cf80cfe034101a281a4c06817da90400440b4a4f837a31e76200c6e2c37dd11ce945c3cde8912990a13de30c545cb90935942817721c9e87284394a37180dc806e6073d01ce858dcac6e09f10a5a0ca0ae93431501985173519920a8013364348a34990cf80cfe06d501b28281c06325f358c6687ff825ec1d2c0776079781e681e7c07a147a383d3819ec09ef025e028ec16fc4470459d02cdc1d9cb1e31e752fe537b50b3702ecacd087efc2eac121c56221cb4872e46e301b981bde0deb3123046668fd473a0fe5079907cf01f4916f71d021ffe492903b8a48dc1674407003dc311d80fe08a3b24e1a14f893ec0f5f427c927b514ae05180f833ca40880119290d9086ca433e033f80d140d26599f0fff24e3010e8899c8a2f028c02dac0f9487c164ee21b980e4c0729073b1241d93b00a9a8b0506f9071301cf88c46d2aa0dca070c038701c980e520e762483a2a6858c0867924e40190411fe1e9c6386215809f14325c67564cd61ffe0534051787caa4e0a2dade435263d0a8a054802a602a6858c08e7a473da1cf91b8c06e403730381c1c1c06e5935d464e44970253c8c9ef9261ffe458244330f29c5f482cdc1f8683d7d266c08d74236222b80892499646d5236ad0dac867c067d833f81a6c06c8034c834ed524431990c6486190311013a509e8883f8dd7498a44b501510151e0a978fd50fff021d0f29c5f482cdc1f8683d7d266c08d74236213e459d008ae22c1219411ffe0b3f02d611f2492940661473d239ed0e7c8e7f46e301b900dcc06e90388838380dca0df61c8c01f0540342ca74633218c90d388d3a469da34f90c44067c067d833f80d0406c803590357c0d6c1007064fa2a6d09e88525021701505082a8cde020b0f50120f4963a092c8fff0336029b88f90bd404383238391b8c06e4038881be01536b918029281f05094ca01a1653a255818cc8632483d034e91a7c84a16348233ec0d04044a0fe881ac80d6c963a1ffe04661bc4a2dac90c007f0451d92399923c2c6004bbc915873d21cf91cfe8dc6037301ba40de806e506fb4852a48703ffc145e051803e521f054358d91a0dc48dce46e30373c1c9e0739072703ffc145e051803e521f050c8208ff064db1bf9192f20f617768c970244923cc435804946239a1bd1329e8c0f3c770bbb43712371d32908dc6037202f380de80739070d91bf9124c850636d10fff2437a2ba80ae20ae704bb9230d0a980a870547013e813ec07b847afac6c10d388d3a433e033ec0d9006ce06cd02ee97ff6c85910d621b890dd08dc6037481ce41ccc4892064db21ccca4522fd58c0873e5251b30ca43a83ffc90b2487743712371d0dca8dce4374237180dc806e606e781ba41bbc0e1e03888393c0e7206fc06ff838381d0e07020727039986054843c244581ee122c68fff045383d7d094cb1b0434e219f00d9006ce24490326d0c7c06410b359b1a86430810c8dfc8be608768fbd16d8618121776865044630401c69380a9b426e0d5613f7084f14304019c4408605f244d5a1985193c85fa240002e6c918c86b04c98404a1bdeb3050df305fe031d33af845382319a54c25dc1ffe4859163011fc490c8a1ac4372a1b98805635591ebf0fff1326100ac2b603d7e166e25b712e4028ec90a28a9a163021cf91cfe86e6037481b941bec21ac3edf21ac8ec70fff02d611fb890708a2f028c01f290f828641047f920f1435886e246e7237181b9e0e4f039c839388dfc8b3e85730bbb424aa78e56b9110068fe20fff1497100ac7e2e0f5f43dc223189042a1ac43712371d0dca8dc6037201b980e2206fc06ff838381d0e06f9039f349d820029930691e0470422901055084a0817455702bb9159c480f025325c9d090a06e6024a21cfa2a143ffc1bde86f946e301b980de8102d024aa1f2911fe07c1500d0df0118cc8c367de90c970244814d08ff221ac0d6ea6b60fafc371d329086e4070d946a85dd2327d1b0cafdb1b0f0fff04fb100ac7afc3ffc1fae8b37223b476c859d048dc88f6865047ff9188d1bde86f8437ca37d91b8c06e4037301ba41c0e0e0e074381cc81cfe3c86421d0f29c59b80f5f56740235d08d888ae022491eb00b6c47c80330a2e6e026410011774866c03150f50109e8899a0ddb213650d388d3a469da34f90cf80cfb067f01a080d900da6035901b580d6c47080627a31994b1c8600041b94d285dda19418d0ac7a4231d819850be486205f2506488ed3479f23cd03ffc8ed01fc215fe05ac8f39187537dd477d23cca12f1f75428ec7ea0477e07ff81251092ac79003b8a167230dd1e0c37dc38e1438c21c691b8c06e606f7838dc0e420e57037802bf9faac1cc10e648dc6037301be600142a6a3a2c1b890dd08dc6037481c601ccc0bbb4df7015f115f48ad73719048a0925059c7dd90bbb4df70b18037e6636e12ee1dc60d229bc71a4d0baa8c75475d163011d910a951d5a8e8f1d321ffe46231621812510f828a2e355b0e7a439f237180dcc0718037281cc984e428ee3a641001092c88fa023e0205d0942899f0a8da27fc4d74fcf85626bf303c272ffb44cd957a854d01528562686e6037cc62382a54688825e3795825e033d81476341c562705260262b86485dda19411ffe06160617832fc0cc007fc6395a42f11bde8dc6038f1669859b45d685cbc119851dc2488371260780928bffe42a6401582eca2a682ec439691b8c06e2391505d0056b0176558e82bde0979199a172e055c02c4a1c791c7c8e3f46e301b900dcc0724039801c640e522c4215f50dc60e3d33ab1c858415839f24a04e4542ee90bbc53fe80a6b13a459d0d1343a34de243b2c113840bc30787cfc15015cdc327936bb1bbe1b6e86dc46dd219f019f60cfe034e034dc0d9404da426ca51388caa269a17768c5702f9258d4308c10b820ac29dc37024eb208f0125688e01fb23a450ea68d4806e506eb837ac0e00070a0387038bc0e640e76235283e7c8d7caffd5ffe0ef855a820a1605178c1915d240e5a472da397d1b8c06e40374837dc0e020e7a0743038f81cd60741038a0ebc9266c8d264880b9089f1901fa560c8afef17490ef855a820e5a472da397d142c0a2f06e301b900dd22fa406fb81c041cf40e86071f039ac0e820714099b3af2859d447087ff817000eb80f0f079f83e9c0fbc0fbf03fa21fd80ff24663234507ea867b2ce982002205d08a2042a08d3098e02631bf8834e234ed0cf80cfe03570357caf642dec19ed19f2562686e65fc904bc7d6f0def437ca37d91b8c06e6037481ce40e640e7f40ad467142a5042f15fc88df6437301ba40e6418a25c8ba39fd021cde283db41d674373254784bd0759d0dcc06e5038d01cc837f876c258a0722a37dcb1260c40162215be04bc232e03b7d09f00b3a05bbc47085bf033d81476465704f7c470859b8c78c7ef410011774842c026882bb917dc179a08527c9a0800c639092d07a003f046459c768bcdd5cd608d7567c846c85dda19410b8805c505c703dbd1ebc85d8472d2cd5872dcd7185ddc18a86754128508a2895a020d1f26837cc62c97f22f8d867b0326d0e728e7646e301b981bde072e17f210be85dda1548154c07e003f283eed5f061f720974129a1abc86b0433e01a000d900db706d72f3787ff828ec8b040fd762cf4613857d215f1108e612a1ffe45d4230601ee15f6caf7c029f2e7a87ff917a42a843eeb224681fc154462b135f9f01b987ea006f906fd0383c0e7c0744024a2b10c303207c1428c0f29c48202fa407afa4cd809f208d75ad6822b88b76b49c4df7237fd0dc81cc61ffe25c80bf9a5f9d0fe0862c03110f2905626bf3e07afa1b987ea004f9037c8383c092884955ad69f6e9f30af988aa143ffc182e1444623981b210d948d97433e033f80d04068a069301a04266c15421560811b111ae87f044570b8bc593807b847afa13e41776aa231589afcf80dcc3f5017ef21be41bf40e0f072301cb00e7c0744024a21c611c6c8dc606e7837f81cdc0e771a4e2193914dc05100326313300c52d49a1ffe2c60473d21cf91b8c06e6038c01b940e641bee22c2a51110d9086ca46cba19f019fc06820345034980d0213360aa10ab045fbc1fc21ffe2fde1f7607f087ff82b7c88f6c296027501fc1183c407022bc27dd163043ffc0874448d2267314e9313c447362b5a28bc0f948489064b814d2248c12591ffe2fa41f86900ac59b8133607afa11b111ae84f90457115080928890e024401224094c87ca437c21be5379686e4037301a711a768dff070701b940cf80cfe0b45810551abe06d6020b018c92a66862202540582027a41bd11bd68dc60373037bc1bee0dfe0383452087ff816d8899e2fa41f86900ac59b8133607afab3a008d888d7427c81124115c451e024a21bd11bd68dc60373037bc1bee0dfe0383039e81d0c0e26693b040045dd23ffc89a807ca4de5a7f440d388d3a469da34f90cf80cfb067f01a081b4c06b203688357c0dac06b60319231990c440619227ca1b980df204a644ab014d87c9296114200819b04b1c85de189f049645dd23ffc1bce0deb037f05c9c09149b17024aa1299084a040c047b823fc1bde86f8437d2f9250f828dc603720373c14be04ae0703838380e200e0602a0a40807e3284f4429282f980be80a6e36a904860487812990df286e62b930fff6ca13c865c9e3e1e8328219c809622eba1774c4ac45df01784183c04006201a36a91b5686d646d7a19f019f60cfe0341033dc0d220d36034c834ec1a341100099b068bd11aeb9f7021501369145e269a895487fa88e10650614b111c10b8805c505c703f7d0bb28e5a472da1cb91b8c06e4037301b880e420e3e06f581251092ac493020aa1084b72c217c086216560928994f437a24c74a35419d819dc0a7e02a03d40832823ffc0cbc0ffb467b1a8c867b0ab1808741519435a219f00d2213360826abf387ff83fdc1ff407890a0d07b887ff83fdc1ff50a5a313c1b8b0fd9a056a2372307a029c1941881e851e029102918148e0efb079783e9c1f5c0faf03ed033d8147644344433030788886076c614b048c00fa487b46126a41351cb4872e472fa37180dcc06e90371038681bd643f0038a01f1515368a2f1d47013e42758402b1ead21ac4371237181c2c0711054da13e813ec07b447ab250d85f64851807bd223fd84043078884c0f7a621701f490a3110aa849a904d472d298e039750a584b90076c4aab4424847f81904d90c2ee9882493ac46dba36e9751c067c067f01f150d3806ca026d21365374c3f0207bd2179917cc78e67e2e3f050a4eb161a15b10fc5f8642eed0a300a2f21fd23bd90ef888ff0f1ca12550bf510061774af99193f06f446f7237180dd20730073d01cf1026c1460145e1be4077b21df1268408ff032087a6824a416b21d5c1224728888fe124d0cf6051d82eed0ca0c3bc21dd07b650dcc0deb0394839581cec203d42e810f280cc285cc031f0176922da8e5a472da17e81b8c06e41311a37bc1bee0741047f0606436d484a66160a1508f3f439e91cfe8dc60374839681bec05da425322438670288fe02d310b0510bc989e0c9005d18773161a435943b74373402485dda39581cec203d598ea61f119368c0e02d282da90bb4890e23930a3b067b01941849a42ba217a90e0885928cb70907a1b981cec4390447f0129985828def437c21be910bc085a06e301b901b9e0e5a0391038ee184c379c1bd607260394839d8124c8b3e042d90bcd857242c149f1029ac08410bca17768650618fa123810b604b004af90b0508404363158da1b980e520e760f4e2988c58f88661473da39f90dc80dcf0391038ec15fc4365032721814181c166217768608857706506199237181c9e0e67039c90cf8869a8c7f215ca7a7119368b3e4373019c40e4a8e3a072301b9015fc0e2e056f059885dda194118ae05f2430881cc50e64864e437201b980ce20e2e0391038e815bc6e2617768c8f03140193919d48c0e0743a1d150dc80dcf038e0391cdc4c1c581c6e0721039201cc01d0c0afe059f02eed0ca0c2be02f922b7818fe059845ab219c40e50b0d81937431d085233818328223f811fe42c142170217810b443044537812d11bee86fc46fda37180dc80dcf072d01ce40e380e4702ed22bf8169e059843388c9b83282ac6d0dcc070a038701ce01cec09fb1dad90bd90c7c0b4f0330a44702ed46d74b7f42e9c174d0bae10b6122a17768de7073b07a7130f8848a5088064e832830b6c3eda3381442d90b058580863e0330a39ed1cfe86e40374837981bec134209150bbb447f012991bde86f946fb237180dcc06e9038a8393c0e720726073f8b1b9167c1fc042fd0ac68328212991bde8df646e301ba41cb40e7f2b393025088304200f3e9e9c85dda18a019d4860a0b31378a43590bbb463f86e5c5ab42eed0ca08612078b83d1c0fac07f607ff02f3c17ac0cba067b028ec0b58424d03f930a0d852c0ee650d621b891b8e86e546e301b900dcc06f4072d0399c0e720e6f037cc28b9f90250390d9086ca46cba19f019fc06820345034980d03092e18ae06110327232790c98934219c0a2d3c2ee4ab18183c3f2007732177184b8426946e3037bc1cdc04a6613a85b65150e49f618ae3f234243023f80c980495437b237b91b9e06e9073501cf0d93c1bd00e720494424aa23f8169e0415464da243c090a064c425330138737c1b891b8e86e546e301b900dcc06f4039c839bc0df20494424aa1299169e04862dfd0aff05cbc240888039029a3f0ee69a3f076c85dda19410c2c0c2f0330059a50e3caac41c7f4220460b908f1183d051e8470844602240307a0e9d08d9183d04661776c22d42a902a981f3c07e02117030783ee44f6457b43078844c422956e68fd6a0b001f40147681fe12f60eeb03ce2b1e108802f791d9f06506029907950b8005c502e302e381d740f0e079f01e801f4c0fbe03f003fb81fde07fa07fb019700bb48e5a472da1cb91b8c06e4037301b880e42073006ed038f80e500e6b06f581c68809a041560f303f591776c1ed4233048c01ede88c70b53017c90ac0058942c4230fc45541dc180820a3b2027a125518fe05a865f51c8a5f9d41ab420881048088c088e04478112009480748074b03a9c0eac075c03b001d841d8e076420e881d610ab8466e83800e8e42ee245c11cb68e5e437301b901b9e0e76051d838f81cd606f1058b2239913ecc61e1776923003a7241355d241170472d2396d0dcc0dc6037201cc80e0c0e3e058b216250bf805f2431481659182cb82a0ca0c154428f01488148c0524077d83cbc0f3207ce07cf03e9c1f5c0faf03ed03ed882c007d045dda17711cb48e5b43972397d1b8c06e4037301ba40dc40706039201cc00e500deb038a02cf8809a04154212905e18082085a021701db1246007b45705213c50c520549084ec04fa0b581db11476404f454da190409f409f607bd214600f688f5649b4b1d685dda48c00f6888c7051d9013d09288c7f0218017c90c52b82a0bb88e5a472da1cb91b8c06e4037301b880e480730039401c69de142eed8228411920a3905050aa40aa603c001e680fb8af8342200bde476dc2eed0ca08c6e031c01fb9803ab18a827c897b208d8f3785ddb01a91dd6081a02f501e710ab805dc48b8239691cb686e606e301b900e4c072906f7838f81cd60b3e02d4a129982380ecf42200df5d58f08ba7051d832680c7c15a60b0ea2c9997d41199f4b4afc47d7a45c217768650430b030bc61363f6a17768650456f903c117b605ee05ef01848185c0c2f030c03c5c1e8e07d607e381fd81ffc403f491801ee9209aa7fe072d2396d1b8c06e4038301c840e480728059f10134082a88c71705210c82cb503b112f6079a07a7406a85dd303550a9c0eff079b03e680fbc0fc603f303f380bc040da076d228ec81b6117043733caa84332c7f97c6b01040dcc304b42a4bcaaa03710340819c8f4f07e7c06a83d201f9203550298147640c2476dabe350bb886e6072da1ca40dc80e3e0735b14885dda194118ae406a440f017a817b40ecf57c6a17710dcc0e5a471781cd01cec061109bd8371815bc0c9e432721c841cf4063e1637019850ce21011165f409e051d9028080d48eeb079fc09c83c003efe04e41e601f3701aa17768650462b848c00874407b203521308130e081e02f502f681e4c95e217490d18822e086e60387038bc0e680e76056f0edec0c222cdc17d203279266c063e046ba1985115cc36a17768650455302a9c0be205e907b52ba4868c41160431f3be49f3104401f30c28ec2e9cb41c1ced347e0ee92e921a3109ff822e09c46037301c980e520b3e20268105517768650451d88151809eb7a242fc818f810b4085e02f924460330c125909400ebe03b125a89631916d837206f8847f1773852d018f8243c874043a1237180dcc07240394845b5167cb18e43589b5c0bb90bbb4328217b80c2c0c2f18ae8ee6a011077484570216811ae84414a03210780840061958bb303844538decc139e861918cd3ca4803d0db746dd2ea380cf80cfe1bdb0f66837c81cb981342eed0ca08c6e0637c01c8aab3f1698440728851d9000d0a984006600681255801c86e24372a37180dcc0dde037c85a9c473c9930adbc1bd11bd68dc6037301bc011ce895f2063049446f5a1b99a2a45d3064dc37782b6ebf4204fb3f2a83712446d7d5c57897fec3ffc1ff60ebb03c48ffb5fe9c1bd11b8c06e27ea10fff059d055580ee2944f027d07b887ff828bc0a3007ca43e0aff50203c86e6037c81cf826de8fff037a237b91b8c06e9039801cf07fae0fd7459b8d9183f841941368613ba55e50fff7fa30fff1fe6a2dac16fe0fd7459d3f218200212590ca08fff02d60fda81fae8b37059d01fc10ee284fa04fb0de250f708f5f457502b9c6360869c469d299300cf80cfb067b81a440d580d0606a301aa87efc3f92024a21bd11bd48dc60372037bc1bee0e7a03a08404408e28449045301299082a8956025a21094094285d6040ba14a00cc284c60272218f81736597a7f160495437a237181bde19050808b3ac820023ffc11ee08fe047f810550f828425042f81314102e84714224883b87ff81b890dca8dc6037301bd00e7206f9024a21255090008f7047f812990f82848617f5a1f290c74263f5ff70fff1589a1b980de006f9071d039180e583f4103f822bf80b38077144fb0fd550dc48dc6037a01251092abf427e553f50024a212557e923f42082b06f4437b237181b9e0730071b06fb9c70c19410862085f024287e410b2a8ce7175d042124093f3e1f980fcc424a42eed0dc486e84c6da37180dd20718073306fb815f4857c455d018282f9465410de886f646e30373c0e600e3661393f2346e301bb008ac047142300257c94241b881bde641a6f121dc67c64a5c822010b3a059b81dc90fe2beba63c7061e44dda2c19bd9bed385dd2327d137637aa103e08b91160c50d9036c52817c647e4e7df22eea6ea4fc1e189c063246d52fb3436b428ec363caad2187637aa18cd0a372bfd040045dd21804180e04d10bf385f7415dc883a102f0cf74bf3a53f10cf8060122290bba434e234ed0cf80cfe036401b582618179a4b9015427c650cf67dcb0a5708d82df0826d2fb3c26ccaad14ffc06e6038d01cc9bde410709844f89464fc36a80d9406de5e6f0496464fa14e40a6205320250aac3465b45509c814319920f00c36030e1b93820026fe85dd419f019fc06a40364034edf5dc1001289e8c4e1bcf0deb46f52205e098a052604d7ab23caf7427f827e4b1400dccc2065faadf0e0a9894b23130b9f709b50cf605ddae34c122c3a801e3f0fa547c2484c204c303bac0f300f3f03d203b3d09f03ea35e4d03ced5a82b85e7c640f3b56a08fa59246e3e1912c3097bd72780f2644570f5487ce6b82a5ef21e7217768552055302a9c0f000f9b07df81f901db684f81f3383eed5d2415e217c6ac1910dcc0e5a472da1c681b8c06e4073d038f87ce03e7a17bc87dc9f0c896184bdeb93c04570f5480b2c9336031105f75ea44219871ca91004bf725f9d0c32062202c4279342ca498707c6487dc44330e40457bce4a05dd4f9147bb03925020022ee971d008d7422c822d8591c3e49433e036a80c649799462381b710dbc85e6467d81a084bba0688034a3e338200233dc1a1e06917c67040046770150027589b481c74036dd0db886de433e033ec0d04068a034401a5011ae8459045b0e40040bc97207c50854009d6236dd0dbc867c034101a280d28ab06193eb935499b21a450d289fa5033e01a081b5406de2e2f053e0517bdc6853f015007a76054009d6236dd1b74867c067f019f9ee442ee913de3ccb44330f37c7bd80ed703b283b7c5dfc076e587103b7958a02f8d4373037ac0e14070e1ef9229f82758a06606dba19f00d3806b4026d267040af2857845f7391592e7a1458145e0ed658322bfbddee4f6150a2c053e053f0f6a87ba60a2f1ef08f78959d21faa726af78253303e7e533007e956280be350dcc0deb038501c39df0c1a291a34867c0341036bdc8dc2b7c61c4393c0517814607b96b90d50cd0f7f9ee321f4543341ef20d1406b47a91040045dd2b9e84bdea5861ea421ad11ad48d6b435b25f750cf80cfb067f01a081a6c06c8034c81b581a7c0c665ed62177817d604d8421509a685dd2549cd17c1001092c88eb023b023b811de049e049f02018080a092f049b079380a30299807832c3884b0c046c5ec4a19f00d0a06b1035a035f80d880daa036c011450af28c66461d031e8c0c42ee90d9005e642ff1ce8824b2f605093c093e62e504965ea3212687af82efe0fd5345358710819858a02f8d4373037ac0e14070e051d8f5950a803cbc1e61219f019ee39fe469da34f919fc0682068b81ad9ea448ea87278239258322bfbc1cb48e5f46e301ba41bee07141d7f01f216f869f82069f218c90d0406b62f930691469321a510cf80cfe034101ad01b5406ca036f142c82bcae8e42bc4f4990cec0cee02a00f50159d2f4ee193eacdc17db032d959b4b3a208008496424c8e4691f3e8aff10330f2f07984867c067b8e7f979668d3b469f233f80d040d17035b011b1106e15e6092c8bba464fa28ec53303d07451f8148072348f9f56280be3540cc23aa0373017991bd6070a03870e44460c8afef072d2397d1b8c06e906fb81c5075fc07c44268390c92e78be90794e2fb6099b03dad1eb4b935027c81fa5559811bf58322ba485fde1c4616a081b981cb48e5b472fa375c1bd60700038501c381c5e0e7606e301b900dd23be146fb81c041cf40e86071f039ac0e82071475e30bba464fa309c0c280658032c83c580ee4bc99031821fb11b548daf55f8819f00d0407f1467b81a441a34e40a14767d6a1abc8d5f433e033f819ee06c8069d85508a27c1a140d14069c035a011b13382114629b83cb3467ba19f00d3806b4026d215e1131ce4560800b9fe440ba34ed1a7c8cfe03410345c0d6c5612172e1f6f4b0f85dc9e52055085f48bee219ee867e4340a5fcd0cf80cfe0341036a81b740d975e0325c82a850bba464fa309c0c280f1603b9218c11b5486d646d7a56650cf80cfe0341021b80d220d6b068d0600c2bcc48c008742fa4099b0973d59b82cda167413ac955a21b980dca0dd706f581c000e14070c0387038bc0e340726039481cc81cec09ef1e2083b6c1d9e3c420df3aba485fde3064472d237180ddc0df7039b039e81d0c3c11451d82e5c40a8bc50441f01238082a84a6442f02168174e0b2f425a214d983ac2eed0ca0b38150cba216c4086063e0c3e21985181c0ba6088c247a512be6c9a391494e6166c059c059d0f0b878748eeb079fbc2a9e19af0d478548fbf0e4507ea83c0072287834e394785e3c2a529c8f06929c87ea83cc03e6c1f3ebbc20fa33c1044330e3947822879c479dabfbc147604944aa12120019f48cff467d81a000d840d8f035f02cfc0ab8059e057ba1299158e095639fd0a3b36373bc342a0014f8266c86914693219f019fc069c06d5019f80d94130c1deb028ec77f484da426ca513872101b9e02623bf897fea3eed4cc42eed0ca0bbe1455302a9c103e05ec1c72a3e390f7c8f6a57490bfbc60c88e5a46e301cd81cf43b95187681985174c062a0b291d6007c7abfbc60c8ac4a472d2397d1b8c06e906fb81c51d7f42eed09840987079dac1911cb48dc6073d028ec09b2944e1c8406e781e4c879643ca214d076b61be828bf0a3b77831c8a58890bbb5dc5a2a98154e05f1040f817b01f76b8e557490bfbc60c88e5a46e301cd877303b9c4247012990ca08c5705d3816510b2a862204570119009640f6a44d5031590ce2051507c72266c09b2948b313f0926425322e9c12be1656145e0f8e5d422315c091c04a645d3829a80b2885954232026a861dc315a1776bb18426081308130c098703d201e711e76afef18322b5041cb48dc6073d0ede5145e3b5c0f2d3b465dab04eb076b807964253225586292849657fc8bf417210069c469d234ed0942867c067d833f8149c0d3f06a30357c0a82852e052f03c99136e0464763704a64243029a828944d8c094c8a6a28bf0db746dd2b290751c067c067f01e510f2c869c033f01b2826c62fe602532517d0a6c3c9a124c84801da0a4eb1751cb81e0ca0bb1903cb2ea387664079449db2c3b4151c05420330ae3781e4c8a5e04cd9494824b2bfe45fa0b908034e234e91a76867c067d833f81a7e0d4606af8129912ac095f025801285149c0541452f03c99136e04f15d4438df824492f79d8b2de543f64a6600fd2ad4117490bfbc60c88e5a472da397d1b8c06e40374837dc0e020e7a0743038f81cd60741038a06c6d75fc0f8f4517baf29d4281055121e042e042d0249975e8ba83425322a1c8e8427ec6eeee5121f1eba8e09d60eb8519eeaff9033e03df90d3804da426ca266c133e04d007b5ac3e45d0a3d6a0800babf04932216c08828416020f01080102e899f026ca1a711a76867c067f01b200dac3ac644dd8c61c58ba9e4d02532257c0960126618cd8f6b87ad2eabc1ed684f90253214d812bed27208008650441f01055084a085a042f0205d754a0f5a5d5783dad61b404f90330a2968aff4266c09b2869c469da19f019fc0d3f03520357c136cbfa6193e865044dd8862d112c04c618c3834e91a768cfb067f035181abe1015065b219b00a60066142a0a2e680a4a05260a000f7e86dba36e90cf80cfe034e019f9c81c327d0a4c04c57505083e09a109268811935982a0a5440a9342ee9193e86340635031ac0c6c06560657032bc1e360f4f07e782efc0bc40652032a03b9d09f03a46428b014f814fc39401d23814601f0eb93f42002e92151d4393d1d2b0e8d919fc069a06b5815e50af08aae040ba13280858136219ee8cfa433f219f019f60cfe034501ad01b540da70693011b111aeba400af3219a1fcd086674873a414433028ec08741cc61fb70a3b74490496555d82268160c04a14318222d8627c100108d8b90911af040043448345c1a4c06d2036a01b5808d888d748750ab045938061e03182625c189e88174dd5b9009cdd83e1d73ae3a16555a21670167406e607f323f6d0dca0deb0af10afc4d5fce8150a8013364348a1a491a4c867c067d833f80d3806b406d50369c0c64b93f5bbb0dc74627ce7d173fc8d3e5cbf01a081fcc86b6432b0400426d2136573ee8d17467f035ad02ec100108d8afa611af0fdb5cf8ae5f97bcc100109b484d942620e790102e842a042b810b011ae868a433e01b042d8413180f648a570320823fc0a148e16470ba37180dc806e206f50722824ac1001092c8cf7467d219f90cf80cfb067f01a280d30069c069b835681a4c04da426ca4cd87280046c446ba20d8085404ca4a848b211134c895a04ad8a1e8200213f8431e3994467ba33e90cfc867c067d833f80d0a068a068d81a700d5206b406d50369c1a4c04da426ca4cd8131e394002362235d0854399d02812e661c9fc29ec149c06324db182768627c1259129e08fb5bbc0451824b2e50072f68a7b02a00e4fd72fe869c469d234ed0cf80cfb067f01aa81a2e05014281211b111ae898f04a795339cbe1b74834e2e3c469dce5502004e59114f4133644b781a450cf8068a068d81a700d520d7e0368036a809b4aca7028123199131e046a447da1879160e0b060b45393f50330e56036f88d3a469daa3a819f60cfe036881b580c3c319a080084011ca82a3a809b2aca702160489846bc1001102e95990319231990c3c86d04368a19f019f60da6068b1bcc820aa40b5121e042e0a250b3a14cc0fdb83228cb69c76936e867ba1a050cf80682035a036a81b2e6cee193ea5c81c95219f00d140daa1560a31990d289fa5030e12728348836ddc7a41a052fcea5dd657113364348a34990d28867c067f01a081b5406ca036f17a697d4063287cfaa4c83e8c295c80441cc81cec75a2177485e65389a301c88ac2ee917fe0c060df286329a2987ea8a4d850e841f355083342af0841ba6128348a34990cf80cfe034e01b29be1c4cd9560caad438d412590942844a0853211a5166c117a08008496442b8205d106c28eb08d30c9f5560a9620a03419f019fc0691068baac186d5236bd0cf80682068d2c83859b022dc245a235e17768552055302bdc3ee42be96f8415f209f21e460c5413ca0b380f3b58322be351cb486e606e301c300e1c0e7a28bf0bbb42330de246fba841402610261c1dd60798079f81e901e9e081a040f01e71716885160220028bc0a30079643ca25d3071708a8705470e095bf0c4e582d12135649b417d384f782458088038ad4c85163a4b0b0257c473c1001150e0a8e02a4813e813ec0f2643c8adff871188a7709d6236dd0db88dba46dda4ea90cf80cfb067f01a000d3806a90352819f81a9e06ca03508dfb11336161e426305f594f1c10011774b832426281498707e206d5c3201e59704a3878433e0341c0d3806a20b0f21369099c099e1c338877820022ee919ee0d4e0b130e1990d548d56467d833f81a740d470b0f21369099c099e040bad7102f34140111ee6e0a17748a5e04cd858790d388d3a469da19f019f60cfe068781a900d9c0db70370835181b340d5f06bd81505708c8c4e062fa627d09dc8c370976a2c6c0bcc86440ce10fff059dad7a118763794462fa31d8876c1b211b2c8d97433e01a000d04069c035481aa00d02161e426d2266dbf641e512a7eb82503cb22978133638264364219f00d38161e4263148f9c12206d824337e087ff829781336380f187a82e9c176e9316472da3979090006e406e7852491bb406f1033e011c50d780456457f8b3b85dd23138613c0c5f479da30dc5f1a85e64373037ac092884800a49219f00ad2069c19eb161e86d5236ad0dac867c067d833f819ee0d4e036401aa81a76144f5bf6229781336161e426301314a59c10010f2c96261bf0212186fc284c50293058790a0084ce37b7147d0f290494498f0512846330d785ddadf190aa40aa6040d81f7108800af749cca1c610e32871a44fb037180dc806e606f7839e81bb406f00397045c127662ede1476de9a0d900d3b0fd50bba85dda2b5ce004136509b4899f02681b5985ddac27537dc0ad702b6072fc57d41a700cfc06ca289f0daa436b219f019fc06c8069d944f8200210980850164a40f885fa0800841904170b0f93ff0aad1435806e61a310d18d2c3e98d637da513e17748c9f461d81870186c09b6065b21799133c56c65f5e759e193e8c3b062fa189821da8cb64e15226380a52058109c91e7d0dcb0fff056f8ddb118ce0ec7078f03d3c0fb40fcf03fd03ff81ff4897a68e327ff3eb5121657c6a2298dbec2cdd2fac29a8b1d410010d228d26433e033f80d3806b4033f067046062205e17748c9f47ff8dc550c240c27030a018540cb00659075f01d801e2c078c03d203eb80fc80fee03ff02ef80bc20ff744bd027bc6e92148e6e990a96080321cf91cfe86e60374a7b3867b028ed59649ffda2b4dcb919d60a77053f0dcd06e820b7e1b98373c851b83e59133604d94a4584ee8318236a90dac867c067f052311a760d6b33830a3b05bf0555922268b3718f187f18986236a91b5686d6433e033ec19fc0cf706a3034ec2aac371b03d8227d819ec0b7e051db71c8ce0923c93ff96e49b8c048f10a745232098c302f429e04da87ff8d1f80ff80ffb075d81d780f12078a03d101f501f5407e203fa03fa813de35c7454b81530150e0a8e02a4813e813ec35c043dc23d7d15fe36561b29221984358843c1a0d81b891b8e86e54374237180dc806e6037481ce40e800dff070d83a1c0df2073e07330125917748c9f5b3b8daf427540b7a10bf0db0c09b2869c469da19f019fc0d0f036401b380dc20d5f08768179918be85fe061d06521196c95f94643014c8252406704faca12b02a0c2ee9133c04ce02f32c3e425801b2217748c9f432823ffc0a740a2f028c01f290f82b6941b51a26780bcc86c84365219f019fc0daa06dd0317d0c320c3a065b219b00cc28b9b28013680026c213186d1a8daa433e01b382918a71302ff0181113540c86028aa247cca4419410c4412b34331019850c92355119d50bba464fa317d0c648c3a1b23a1a950d4c8cfb067f01b240db80d9f69670bba434e234ed0cf80cfe035201b200d9c06d66c990bbb47ff82f98186e098e02f92d9b10a3007c145bd01904daec327d275404da503f22de81a748cfe0daea33ec1a1c0d47036301b580dc0063a06cd0317d17de862602ac82abc2f9832da14fc13ac46dd25ff98fcc3ffc6c8a8a2f028c01f296c8c1f0621da05e6462fa13b969624bb618b4793e16f4d872193eb6244aab221ac19ee8cfa433f21a0521c2867c067d833f80d04059a02ba01a700d4406cc06d501a200d4a0dba06cb8cb19186e098e0e152317d2c3c862604eb832d90cc8138a2754341b07ff82de86c1807c15b0a81f2911fe1e39432086091092a8560064b9e9a852f0266c09b2949b034e219f01a9c04fc0c12850e8200212591ffe05260262813690d388d3a469da19f019f60cfe0687835380d9006ce0343035180d540d5f036b0d76c0f948a5e04cd815056bd08c3a080aa317d129c10ed42282156418ec041a366d0400424b22ee9193e95f94b19232d912ae08bb42760215818bea7b1288b0bbb450b05898431e8500431d023dc092a86f446f7237180dd20730039e06d7419368c9e42f92325c0bf47a6a6b36d70e0c520c0f09e9082e201d35ac051d825ddadfc3ffdad443ffc6b7295565adb01fc1166e97221ffe30e203f82c0a91bbc86f05a58237180dcc0def06f582de8611812521ffe054605478d6940fe0b068459ba92e9815237790de08dc60373037bc1bd60b7a024a26414ae4c3ffc10cc30e203f82d3f40f70b41b1a928d53c12ee21ac43712371d0dca8dce4374237180dc806e606e781ba41c3c0711038f0393c0e7206fc074381be40e7c0e4e07330b18014760bbb432822a6d6ab2355a45bd0d591408e064a0324032790be4866142fd0442019ac0b174253223681756090e09690bbb459f0810c36ba05f242b0016a516ac8b9b047f8a5b85bd3558845391638328265210c9c8c9b43348198523d285d6094d083f0a15052e02a102a180a88054518fc84eb06a328400464fa3ffc114e0f5f50d621b950dcc06f902532255814d41b1a43e52198813360cb6426ca18980d388d3b433e033f81a1e06ce0b1921b5811768c5f420082158186e27b12919060a165f05161a8e23ffc435886e5451781b980f9486f920473516423702368435886e543731163832823ffc0a300a2f03e0a1f2912ee21ac43712371d0dca8dc6037201b980e2206fc037c81cf858c00a9b4253214b0090c066142eb04b4832823ffc69ba8516028c028bc0f8287ca44bb886b10a6806e246e3a1b951b8c06e4037301c440df806f9038101cf858c01341054da14b014ae0661426e07ee1094c8ce72b1308c604bb82ee917768c9f4328286b10dc48dc74372a1ba11b8c06e4037301ba41bbc0e0e037c81c080e7c0e6604732229c09b804a64fdc214d80c4406290315013c50be4866144cd02f980cc404d9434e219f00d9006ce06db81799196c8ace2fcb0dde4378a37181b9e0e7a07138b18054dc23991bbc86f146e30373c1bde0df706ff01c181cf40e8607138401c0ca0ac60054da2968094c866142eb018a809688cea427a256e80a225c6e0dc48dc74372a37180dc806e606ef01c441c1c06f90238212990a6c1611454da18a809ca279e12f4344d1a280d14c627430dc07dd83f9c1e7607d203f903f7c0eb4346942a482a5868d6162c05bbb00e90d6212453ff4d1910a98346505bf1f5a85bba7ff9a2e34578b298650873d239fd1b8c06e9072d037d885f4d165200ca4a30e7d21ac45bbaacc867b345585bf1bd685bb264283781013875b03f79166ea1b61d1e0f0f186e078599cc21458685c88260413811e008f2047a04a30251c1e340f1f0328228bc1df48cf605bf024990de88deb46f7237180dcc06e9070d039e822e0873c0db402e682774653e6832875403cc83e7868468cf610d621b891b8c0e5a05bf104d867b01460145e0f7a43e2a2df8203c86e65f53059a12edb40a85dda1941680c85ee05ef032fc0ec23408067b01460145e0f8647cba2df8556a407a64f285650af10cf605bf27ff85dda194167fa8bdf02f8019780ec80cf605bf3284867b0194167da85c402e283ae80f4007e005db239691b8c06e210d601460145e0b7e267f051805178cf7c67600b7717c6a1b981bd60e7619e406c6d177685ea05ed33d7820883a7d16fc0b97047f8190422c88560253f138c0f2d0bba464fa30e809bc04ee4352a1a9919f60cfe036481b701b3e05e64bf28cb6821e010f817768650462b8cec90bd40bda03ca21e5916fc2f8d437301cd01cec0611064f2193918fc06490330aceb873d410556222b14216fcce9e3854179a1b8c0e5a60c912f808e3085b02170515864b87f28fa042eed154c0aa762f90442074781d281d4c0eab075b83afc1d8c0cf605bf31e3989c0b14189fcce3d08840e8f03a503a981d560eb7075f83b1998fccdf066ae8478023c82518128e0f1a078fb38583bc2229d9c042df85f2086e606f5828ec4934231866d6239a124caf911bd70411020901118111c04480252012940ec20764186a8cd790a9209f605bb0be410dcc0e7666cb0dde4378a37181b9e0e7a072f15dc99b121b901cb641361c7c0e6b18c382e5c58b423991bbc86f146e30373c1cf40e5e661d09ef669d0dc6037201c840e600e3e059722c590c525a5a0ca0b32542e201714171c07a003f003fbc0cb80cbb199582ed91cb48e5b46e301b900dc40721039b038f81cd6333710d6330085dda315c09f409f6199781625162c85fc0c430c5704530236c60fe10560a98332819803327999302ddc2eccc58872d4cc350a3c079807cd81f580fb23317662b316663590bbb42e88192016ce864e4607187c90d622ddd6284cc450a98054905bbb1e398bb858b0200c0b772bb90cf665ef0e7a473fa4bfd1b8c06e906ef037d9821c37180dcc0dde0372886b1815439691cbc8dc606e781b880de2c3ee18ae058958338588997723cfc1f4e0fbf03fb01fe416ee2c501941313f99402219816ee32c2477d81e641f3c0faf07db0cb1410d61556467ba33e90cfc8681433e033ec19fc0682034e01b301b5406880352836e81b2e13ac051d8c59509f409f603da23d5922268574196322f983854863a22fb31021775059a12ed8cb005dd42eed64decafa2aaca5df65750bbb43282cad917bcc7a60d0297e743410311ca1c42ee917768c5719408ca1d0984098603d4017a817b42f8d56a081b980e680e760aab2184419ee8cfa4340a19f019f606820366036781b2e306457f7828ec1cbc8c9e43272373c0c740c8603788404963e209f6079321e452226857202ba070a80bcc90ed22333283589f2152463ce5d3a627c854963c70eeb62e5327b477583bec0f000b7e62e5091618efb27385dd231382226181052e9856349d642ddc1776a7fe1935a2a98154e07e503f4317c85dda315c63e084c10261026180f4a07a8040f017a817b42d4117490be3560c88a3b0373039691cb68e5f49c4838bc0e680e7606e301b900dd20611073d01c100e280c9e4327218e8190c31f107932c7e42758322e44fb01e4563608650469d233ec0d5406411637080dc0c7c0794456f019850a4c04c50503a19c411ee0b2f446f049583282c8050d388d3a469da19f019f60cfe069f81a900d5806c806a3034bc1abe321c054da3398d92c1259193e865047ff814940cd20661433602e980ce206480324832d915bc07964597a266c14bc08ae050fa15052a94a9e30483012e5129c0c3a09c904d9426d243f8133c30f90dac81e4560581e521b6e8dba433e033f80d3806b403650c1c091e413e9832cc4fd1776865042a48c79c2e9c31e3430b030bd8aec1ce51b8c06e210d6174c96280bfbc43581f8f094d079907cf02df814763165427d027d80f688f564826a39690e5c8e5e46e301b981b9e06e206f581bc443580494424aa120011fe08fe07bd240b4082a8526026281f1508c004da44cd8297808e2869c469d2526c143e8449033e033ec0c8a30f246a304bb42724136509b490fe04cf30f998bf313e96280be355fde3064574901b981cb48e5b472f239d81b8c06e406e781cd81cd606f1631f0bbb464fa194117341e4d0330a19b024d20cb642f9230e817cc555e172e307c58c5a22998c2c5d3860f888a6080884718884048808b6c5d3860f88420041f0b175258a9108244130634453116197f78ba48094c846205d38595872d239791b8c0dcf0378b0e582002125911d604760477023bc1e2e078e040301014125e09363b8708c661d9262658b0a1c45204486b24c4c8711471329924713c2e5c0bb88e5a472da1cb91cbc8dc6037201b981b9e06e206f7838f80de221ac02c4298d50ac205490b4a88e7847f879485dda1548154e055402f4816210b1285a94453922090d60c0a92fd08dde45d3903292d422cdc3accc4446054964a0b16037791bbe86f146e301b901b9e0def038081c580e420730074301ba80e080e1f07138404461f88bbb432822ebc173430e70330a129913740a6f093ea49a42b028490048f017c9114c3104153721ac448f81b890dca8dc60373039680df2073e080881941094c96a2269f123e09a20a5b82f3243b4133c0c5f493c21378b0f442f45db4239d2bd611d208008bba4263026388214237808c404602a7f052602628136927d213860c9214560a586d921cbcb04146e7822980de2239a0ca08baf606f08e7423a22298b4ac2bfd8344327d0a8285280295026d8aae42cdd3d9414d051342e980c542cbe0dc81cea09e291656195054c0803298d047341740604e8ad64c3d30ca46e3037bc0e4210bd0b2b0711072d02a6d176e9b31217b08c60473a37790de28dc606e7838dc0e420e7a072f02bf93254115808e28460020aa1b890dd08dc6037481c601cb40e6617fd309d86ef21bc11b8c06e6037101cc00e3476c20a8013ac46dba36e90cf80cfe068f81a700cfca8c20b32800616f6700a37dcb0e6611259a6172e05dc472d2396d0e5c8dc6037201b980dc40724039801ca00e341bfc588904b0094d1bfc0df72f8c871f243f42ee413e8afa42e5c0b74055c02d524a748b841c697e141904284c2cb90b2a856e18ad207f420aa118060ea3076085e8b2f8218927d85dda194118ae06051833187c820022ee9253204da426ca179910740c0715df0b37525108a70c43067118ad08c65a8715e2217d0bbb462b82e5c16ec2c500e23017712bc42e92020aa396908c0085b042f037180e6c04a6493ea2e9c150c0a6f0597a81510c0a315a0bb892ab472d239791b8c0dcf06f781bc411ce88be094d0e5a581ea371810b643ea1cb48dc606f7812990a6c49f660442eee173404a64330a14d824d2124324fb059a02b3057882002271d106c138a114e0a5709cd04744473a1180b19c16e485fc16e4b11c10552044375a0c122b7a098204c204c303c990f2288a7180d2c0406f7c963d1bbc8ddf46e301b900e0c0704027321508268213c61b8c95ee0b98abc25ffe19420ca08446044701290094a07640238a2ddc1bbc86f146e30373c1cf40e5e2ca917fc4b2897e8859d016703f4c2978fbb42c9c5dbc2ee919ee8681433e01a080d380d97026d2136509905e4e1bec95e24374839fc80341498098a281e14bc099b0ad795608a271898962821ac832821be40e5c10bc42e2017142ec42be90af88abb30e9067c067f01b201b6e06d612d6863282002266c135e989f420c1044826ca267cdba419410b880b8e02ee239691cb68dc60372015700e600e3e0ab4058885cb817711cb48e5b46e301b900e48073003942c448a212fb7899b2ccd8a1b2fb289168443c5ef82c972b1713aa09d6081f102dc1b980dca7b460df21b16094d0bb7425894a98397104d8364036dcbccc20d80854205e0d228d26434a219f019fc0682034e036a80cfc06ca036f2f98861394dd89d6018c918cc8bba4a8ba54a0c4c42fd8274c1b980e5c073e080315dc839f2f7d9639ab140200c8e7a439f237180dcc071803992c39857ba1c610e348dc60373039e8200cae7e2a8486814a9f11138328233d85b9a2f36428f01488148c0ea603aa03bf80f3207ce07cf03e9c1f5c0faf03ed03ed809780a3b151182a6d5ea49542467ba19f90d02867c067f01a081b540dba06cb84eb028881104063321ed15e02bd125bd2853e053f0bd0d0d148d1a433e01a080d900daf0a22048b45cd607b4427c8f5682362235d5c5e07b4427c83d595906acc7167c819f028880daa17808c6685ddabcbd17be05f003b203c7c0978b59217768650575ea17b817bc0612030b030b8185e0618075f81d841e3407d607e381fd81ffc0bd6065d01fc909780a3b1780221982a848867021b033dd0cfc8681433e033f80d040daa06dd0365c27581444096e05fcd0f749b16178081ec509f210322e2d2e0b193f2edf177ea9ff8e454bbe41f0caef4028c2d5e97700bbd011aeaef3173d07ba829f2de984570b7a5145e053e07cba11b1203c8534022481b9859fa06f907078b40013ce84f903d8a129912acb212182eb1e20d148d1a433e01a080d2206c806db836bc266c13ac16af25110245a07ba573581ec509f20a2f028c0bb1d1f2e8f86443d8295cfafc28bc0a300f9747c3214d014ae2cf3454da115021f61c461776ae5742a701548154c0aa702f883aac1d5c078207cd83efc0fc80fcf07dda12f014762b9f56a081b980e340af7457b22198182e2de9429f029f8145e051807c721ef95cf40f6a5746234690d040daf0319218882bc42e92170605968390a1c891b8c06e4072d039ecaee411b111ae844904570b9e15d0604dc452b813e4aff41c051c0c8dc606e781c781cb406fa073f08c582c4c48b45c5e235e0a682e6a4345234690cf806820364036bc0c64862204f3a13e40f58ad045beb0c9f42362235d5cbc84f903d62b20d59f22cc7033e036a85c16319a2bfc89e7452b818880f58863249562c83825e02eed5b6e2e06426102618130e074a074b81e601e6c0f3f03d203d3c103c0f3b55cfab504147606e6038601c385c2e2de9429f028bc0a30079643ca2b89811ae88ae171783c990a6804f1571481449151c048628fb0496485401160591c14440887ac91829a013c55c32144a0d148d1a433e01a080d900db706d78511022080f26429a057885c10144a151c048e276d15424340a1a081b2e1444088985f9d1e4c86220af10b82908c8129a5a084ba613cc8a8713d50a2f09a107969674a11081d4e075603ad21d700ec00ec7051d8b7ed10ccb68e5bd28a2f028c01d451d3ea04b5be10c9f4345250190cf80c3a2bed0bbb4399039d831449bee064b0518864f42ee95b888540099b21a450d248d26434a2545d0cf80cfb067f01a080d380daa06d3819f80d9406de0a220515431308c66431922fac2f3206010fa68c4f8328217100b8a0eba03c401e800fc00fef07fb2a4d825e0b6dc5b5e844203a503a981d560ebf0763096a10eb2abf1060bac7384130209c08f0047904a303c681e3e0a3b53952d7e420881048088c088e0447811200948075a43b081d901476b68a4096ac4e59b42cdc164c03a690e9c84f916cc2188017340a5a23670bbb557821b980e640e760c5126fb8193cad8702f922fe817f60c3f04e7a16290e0a86e90e410bbb43282323c0c100ad70330a16591cf686e40e450bbb56b4a2a98154e0f9e03f281fa01f768a3b166d0b370593007ac446ba3da9115c04f90aff26cc4094c8ba72ef10bbb43282b5790be00cbe051d85d390e728dc6037107228ba64b54d0f320faf051d8a88c4c4cad56166d0f56827c81ed159b8b26214760bbb569d21308130c07a5079dab36859b82c9803c8a235d1e4c88ae027c8b50409e285422bfd07064707237180dc80e5a037c039ed18bc2eed0ca0a998430b030b8185e061805eb032e80fe4ad234e45221ec1b8e86e4166d0b37059300dff070701ec511aead140f752d11420602aec5a3c2cda0f63045402c521c7959b82c9806e30235d0f748dfe0383022b809f21b9013cf2cdc046ba22b859b407b1564c01ee909f2171646e301c182df6854213cf0bba431923199188c5116084a04154d8b14a98a30a2aec1bd491990b150dba436f233f80d04067e034a2c9c852b813a11c0e870446e301b900dc40def06f507229621c28ed4cc436dd0db88dba433e033ec19fc0698034e034dc0cfc06ca0a222a488345294892084b33527588db746dd21b790cf80cfe034101a280cfc069402362b27046bc904008d888d756638511040f8843a0d948d97467f01a081a4c068159390c9f565204eb0196ca41002362235d592e15e21657022b81e4c8791427c81299174e053605dba59ec278c14985906844c0262819f02a2e0d5e58fb0400426ca10a8dba436dd1b74867c067f01a700cfc06ca0a221b9e820021259089808962a5f08d7424b242a008b02c8e0a220515425b890a6094309d60a830400424b21b291b2e8cfe0341034980d0204a148530817844b150f82362235d089808962a67040056350bba8f9f854185dda194118fe063e27bd0b9702ae0177115f493970e5d1c4615cfab1400dcc071a58730650464f219390c7c4d6a153c0a9f02a801544100e040605e32c3282b005a985cb815702d4c19410cf20cef0cc305dc48918b17820025111482006c846cba235d0cf80682068f81a0425ca12320dca92d9437301be40e7c1e4d22e10a3626df055c057b22b580ad8119825ef2c425873051c357f0bbb45cb8157015ee9563056b017c9167c05f90b530bbb457d215f115740abb0ed405f28241048c96182abb899b4afcd15fe2bf107dbab04114fc0c1e0a8ca1ad11ad48d6b435b25f750cf80cfb067f01a081a1e0691069b01ab80d8206da034301a641a2e0d5f036b034f808d888d755e48c6695fb830782a3286b446b5235ad0d6c97dd433e033ec19fc0682068781a441a6c0686034c81aa81a2e0d5f036b034f808d888d755f90c6689d6236dd0cf806b42a332b7a1f752bd55773121239150fb7457721ad11ad48d6b435b25f750cf80cfb067f01a081a1e0691069b036dc0d0c069903550345c1abe06d6069f04eb008d888d746332aef1092c8c9f4937822d8564484a14295033181874094f14890ae9026cc12595778926f0312822d8564484a14295030e85764a912064725dd026ccaee50a30219a1ef70496426ca136913b404e0022f224b8228c125924de0625045b02c78564484a14295030e852240541426ca299d0a1816ca0a8284da44d32285c0a04132a0df2072e039f08c588b84ae3910cc2b2c44fb03d5d18762b35063321b5919fc0d6b0577011007dbcacd45658849644fb03d5d18761b3a463321124129c0daa46d5a19f019f60691035d012854090895605c7ab45824b23ffc565cab3015b1a33b827588db7433e01ae40d882b6744fb03d5d1876204842c3212a4167e172a1db4ab0c55880ab207dbc1259566689f607aba30ec566a0c664d9d236a91b5686d64224822780cf80cfb067f01a440d740d6b0250a812112ac0b8f08b821b980dca2b45443306ff015dc3ede0bb891704c2c839691cbc86e606e30373c1bce0deb06f781bc40928936f0238a11802454307855703ede1db4ab100f6a0fb785b58ac8cb394ac601db48b7e13ff9bd6864fa35d91aee867c067d836a80db8ac3e183ca5f2193e8c1e0a8ca1ad12fba867c031295f6832821cb80e7c567216ee2b115589046fd0dcc071a38c9086656190fb7421d2b0c83192609c633417206674abbd14fc0a2f028c01f191ef6aaf307dba30782a329f95035a235a91ad686b6433e033ec19fc06820348834d80d320d17069f0aaed48947a4ce634636c31f66afe277a194255d68691433e01ad15734163055c88d17467f035ac2a3229981f6f0496464fa235d08d8aabb044d822680942895b14cc03edd2aa08c1e057721ad12fba867c069b036981b6e09a64627a4eb00ca27fb60dca86e6237f0a3b025e29988433012f129cc39690e5c8dc60373037bd31ac1001092c88d742362225c113454be092c90a8088f846c8a9286ff438c886e6037ca62882002a95c548e8a9702a48aa88552c8efb1534862602c3c84d943b62106009f40817554b87b4820021d2054d218980b0f213651d1c8418027d0205d0e9c842653c70400424b2aa2111d408eb023b023b811de0eeb03c003c5c0f1c093602df1e3382002125954d218980b0f2136508300866040ba1098109c29e304db85281187609c742df02278376884a142e702558176e8e5a4397237180dcc0def06f58125108f2129a08008bba552d813692a84084f040ba1064105c2a5d44cf0a7dd327426dc09c2528209ac29800a270a634a50419410b8805c5075d01e200f4007e007f783fd816f604bc051d817691cb4aa210e5d298d09b52a2e420881048088c088e025201d200ec2076405bd828ec09782a34074725508313093d8026d251394c6c110011cc952508cf1c648df68a89026cca8711dfc079907cf03ebc1f6c0b7b025e028ec5446989a530a136a0e228e2646e301b980dc4071a0e451c6482002125953b08866051d8a81d11d408eb023b023b811de0eeb03c003c5c0f1c08060202824bc126c04bc02df1e7c8aa1012f00b7c29fd44130209c08f00479078d03c7d4e546b8c53d229ef04d7a7ff453e6a7921774899e0627040c02f34a77d4826899b0b2187968200213580830081742130a78d4f345d390ee898831ced1ffd14ef83b3ce63413c113b690ed44c709b694d32231811ce8dde4b4d837182bce40c609b284da54c00131009780a3b14e4a2098104e0478023c83c681e3e0b7b0a9e892682df0a70453728f170a270a6341dcc84402db3078e0ba725138531a0e7643ba21b98088040a60800849654d7a23ac08ec08ee047783bac0f0009363c67144e14c68a6a91db684403ffb29a654d201e4448261da21e4c24130ed30bbb54cc226181d9e84400b32a23180c4408e7431825a6c0c326bb23ac086e24372a1ba11b8c06e60374839680e72073e07331469820022ee908d89bcb0dcf07d8d106c05de09950400448d2246d10ae041c102f0bba461d826382a4e18c208008bba54942219852d88a7e053f84eb11b6e867c034e01ad052dc169350db04004fac0bba820022ee95286286d44bd812f812fc097f074b01dd81e5e079a079f027bc08740ece44bd0a5290a2c053c0517814602bea07954793a1e412aa80cf605bf0407914ae06e6037c83898d72426bd1a768cfe036b03199187615542dcd040045dd2327d153c0a9f02a8815d913de06b446b5a5f750cf80cfe0360836dc0dac291618cd0fff079703e6850da1f521ffe078903d081f842aac89ef4b91040045dd2a43d153c0a9f02a883e680fbc0579435a219f00d820db709d6027bc193e93014beea1870196c866e066d05ae851781460134c9f9208008bba47ff8a29d12f604be04bf025fc1d2c0eea03bb03cb81e5e079a03cf03cf80f428f4707a702f1c51e089eb147aa29f851b815db3ecb04d8469daa3a819fc136c2aa928c40767213e051b828ea09b1095a08bd069c469da34f90cf80cfe034101a441a2e06d6035b04cd808d88c6645830579824b219d80a8013ac46dba1b710dbc867c067d81a080d1406b406d50369c0d28046c446ba15e511340b060250a18c1116c10a8189f097a051d8a2fd14fe112227590c9f44f7813610d388d3b433e033f81b6e06d60633218c91876061c03c827d58196c87924336033783ff00cf605bb07d494ca086b21ffe286d03c481f500fe8289a42ab015e50d68867c06db84eb013de9956512209ef1440a96dc0cf805795447036a8366ea1ee0cec0cee053fa6cb85dd215e50af0a5ce143f216000afc867c06b7a36a819fc0c5e4365141b86db84eb04b6e057942bc22ab9389c100113de285452e4029f80a3025b702bca15e1155c2713440ba19f008589812092c8c9f53d9217000b8205c205c302e1c0cb4075c03c303c3c1e7e0fa707df81fd80ff2049a049d0a0a519d60a7e053f8a0b45084040045dd281980bcca6d3435a235a90d6c867c067d81a0819ee06ba069f0136509b484d11041081784330a0fc0978a0c608740edf44fb013e80f5c8f6e4aab230ec19ee8681433e01a081b540d974d53043a076fa2df814766f5a0aac12bb481f25f5435cc12f013de2820461b0155825768c664aab249d06d542ee9501c8866103d0555919ee8cfa4340a6c300cf80cfb0341036a80d840d970319217990c0016ba4f7427c5428b014f8145e051803e4233d816fc27cd44dd89f8c4ff00edf4b18a86b10dc486e546e301b981cb406f9217d040053ef21ad11ad48d6b435b29f680cf80cfb067f01a081a1e0699068b834f83e8888d7444b81179085404ca09b109f6027c83b7d1edca7da0bdf015e50af08aab4f6f06b446b5235ad0cf80cfb067f033dc0d2206c803688345c0dac10bb213907ae4db8230ec089c0c664980a36a90cf89c4e177489ef1033017994da68d6b435b233f80d0406d6069f1d3685dd281a82fa2973a4e26867c06d505f18633437d931ac27bd3d841910de141001092ca7874475023ac08ec08ee0477812780e900eeb077d81e001e1c0f1703c702018080a092f049b012f04f10886613caa33ac14fc0a3b4bfd265512db892b0193e8c664319218702ff617c9483f21b250cdc0cda28490a3b4c9f0496464fa9ce510cc276d13b6230d80aac1556421d010e04b7a8cf7433f21a05147c0521033e033f80d040685035101ae41ade0d970a67a63e8bea86b4824b22ee9193e8fff139d21478147c0a3f029083a9c0efc079807cd83e980fac07d9024c812702aac843a043b021ac19ee8cfa4340a3b5d0cf80cfb0341025e81a5c0d5e034401a941b2e04b902f329d0d09f40f6744cf12b6939fa33ac16fc0a3b2d5d0541428b028bc0f888b7e2c6325c82aad04005376899544ca8272f12e4096dc0af285784557142582002125917748c9f451f8148409380cab1387815e50af08aae1389a19f01b540c66431925f250c0006c946cba33ec0d0406a506d381a04189e9297102f040045dd233dc0d90988208008bba47ff81ad11ad48d6b435b219f019f60cfe0341034780d820d8e036401a640dac0d3e05cf8179918cc8632461d8180017fe0601026ca13610a320a2f028c01329080204840b63040045dd219d819dc0a7e02a009a344d96a06602f329b4d0d688d6b435b219f019fc0682067b8345c1a7c04d9426d21344102e8836023626be820022ee90af285784557015a0180e150b102f040045dd2327d196ca5c806dba36e90cf80cfe035a01b280af2a6210af10bba428f03a9c0efc079807cd83e980fac07d9076ba819812f40b7e051d817994d5084fa0aa223d9d187620a8087686308bef22ee90d688d6b435b219f019fc0682067b81b581a7c1ba6026ca1ef1289c0601026803d9d0c6087c4461d81ea914ae100c437301b944358407a08008bba42ef030d80aac266602bca1ad11ad48d6b435b219f019f60cfe0341033dc1a6c06c10364036980db40686035d01b581a7c0630426ca7ea009b492990a2703238134c898e12fa2313d10ae042c02c705b18200299550af28540035a235ad0cf80cfe067b836981a2e06d602362235d0c6088970c4b881782ab12bf85dd297390d68967a1ad708c64c650b773cf9057e12be05e686ef260e8378498a4328437180dcc0dcf0371037ac0de216af092b16160473a1188b1d4321864dc15d9177485640567015f84be8179a1b8c06e60371263385bb9f6f89770dde86f5905186e3a1b950dc806e6039101be41c740afe0b339fad8b339600839710be82e805b4832821488148c2a6e0b98063e16af0aae02f3215a040bc165122361c86080084f812e4044004c2225b712f7a15e50af08aae042b081782a004eb11b6e86de433e01a080d1406b4034a011b10af0889a044b914f834c01a701b5404d84633230ec26541001092c88eb023b023b811de04050497824d92f342aac2bcc1259186c103e4899a12a444fc9781266c86914693219f019fc06b406d501b28d9dc2df83c9c1e3311c925fec0c3884664b0c235e4bba15564ba71b48430d17f3835a235ad2fba867c067f01b201b6e06d62f33040042bca15e10ab24e6e4754971a08008bba42bca15e10aac0aae4b5517f3430e25c385dd28e7440cc179a193e867e4dbf25f9d19fc0c4630230bba42bca15d92aac9b7e430017e785dd2327d0d688d6b4beea19f019fc06c806db81b5818cc8c36030e17b982b30159482141001092c8fff04070203c0810044204430221c08880445049f83a3c0e940ea6075583adc1d768ebf07630100808080498049b827bd2bcc229d2bd42ee9193e85e643000311825c82bba0c381f6c196d068a468ba3469280c867c067f01a080d900d6b06d797f4861b058686ef02318473493e910cc2542025e02df84aae8ceb053b829ec0a8013ac46dba1b710cf80cfb034501a880d4a08d603a32957d2aa484fa0270a3a6d09ac276e205e86e60372837ac147624130757a6f3d2ab494e92a9c10e80e8c96af26ad0a3b12a7210e80e8ca54d2d5d1ed41d5f0466027d055491d36a5450fb39b93838d01cc8ed8414a438028c3a2b990be6129c01d1908740eaf425e016f84a728a963eeb0a3b398d046604bd02df84a0a252a0633236ad19f60d461295855484a40962c200d098e138d0ceb053d84eb14a408db74aa9219f00d44271e0cf80db727590bbb4817a1b980e34073202f92944927588db7433e01ae41476250712098eaf8633236ad19f606ba051d8941c1d5e95634555016180ab81d6622661bda0eb30c37061b01d312aa407594453811d11bbc8dc6073d0401890dc2ee949428516053f014e80a780a2f028c03a7919ec04bc05bf093390bbc24da089501d1949b8074c4aa909391186c937618cc8dab467d81ae848e00eaf489985ffc3acc30dc131c57ba1774868a468ba50190cf80cfe05f5818681a6c0d3b026c259684d342ee9193ea4b403a3244a90d148d16468ba3469280c867c067d833f80d0406c806db81a641a760daf02f3218c9188c0601065b213611874132a08cc24a54aa9213e81d3694360957a43b4af842ee91b5486d6433e033f80d900d6b2fc91d6749b521b980dca86b21774a45e467584eb11b6e8dba433e033f80d140698034e01ac40d6806b906d501b28225404d9426d21d191334097a123781799133c06010603813401d36863043a8213e80a680a370463091c01d5e8aee42bc22dac48ec074c461da0a984dd8132909fc2348432485848eb3c2ded209c2ee9131c0beb05f7013200e98955202c303a790eb28a57051d0229c232e8b6b05bd815e4757c8f6c1d5ea410089501d1912f42449503e01d312aa405ba067b08fc018cc86d6467f034ec09b484c8074f228e9209c2ee9193ea401067b090c90d388d3b51fe819f019fc074c4364036dc0dac0b7b02f32816c18cc8632462303a6d196ca3f5480f0bba426ca136913340b7b1209a2a1814740a37074f21d41098a099b026801d311d3685e64364219f01b54063243110231809e887064707237180dc80dde06e386ff0b0c46ff42a4a1c652053068a468ba34690cf80cfe034101b201a760daf2a5d08c6030e01d65114e15dc49cd08e68aa9213e81d36943640b70bba434e234ed0cf80cfe036401b58422e179a0e7c96714373021f810f44a6e1774861a05f5830d809b48759434e234ed0cf80cfe0b2d0345c1d36912a027c81d1912f408a704630239919ec486e17748adf11d0281f00e98a3aa45b588f190c340beb026d21a711a76867c067f059681a2e0e9b4cd0013e446301d1a18cc940606d5a1b5933400cfb067f01d192aa406ba069d825e8226604da43aca1320114e0e9e428e04859200c8e7a439f237180dcc0dde0372886b023a42ee947480c66495ea1b5917dc4b8217748bea05f584a002bcc8c4c0e988b76470f0bba51cca18000c02468e177486324bee81b590af08cfe0603921c85dd2319926028daa436b219f019fc06c8069d81799180e136617748c9f467b08c81466c06324bee836a91b5686d646d7236bd0cf80cfb067f01a000d040d4e035701b201b6e068e034c81aa80d6406ba069d81ac01a34205b026ca136933400e9b44cd0301c09a004ca43a32554815dc85784b1301d4109fc097a029a02318146c234c11a4219b0196c928a0533844f90a8285a0048b88fb864fa8cf0196c866c0b08a1b98260c070a0387027ec3ea485124b0b0216c11cc8452082b0c9f4333033180c38050242d00ab785dd2327d0c0006010623013650d388d3a469da34f90cf80cfb067f01a081b6e06b2036b01ad8196c8c66457721871054c2ee90bcc86c8433e01a28334007464aa9025e918ac17713c9a2ede260c21ac2dcd09bb05bf08ba10a8a054c0803239ed1cfc86e406e7838381c0c04dc117aa36a90dac8daf433e033f80d0406c8069d8346840b604d94cd003a6d13340746446304f185dd231990c64a117061d01888256605e6474da1b2109e4867c04cd111485dd2327d4582a2df0633218c9422e0c3a0337158e85dd2327d1ffe0daa46d5a1b590cf80cfb067f035d81b1c06c8037081ac80d7406c5069d835ac0bcc84d94603818040af08aee42c882e7d0ca20cdf1054a30ec89d483e0454422bb475303afc1d8c89f243cc21431159885f818cc8632461d030ed1584319c0fb40ffe4465222251542845d0a3c0ea703cc01f580fb286f208008bba42f321b211b2ea15240cd040045dd219411ffe05c402e282e381d6e0f0e07d303fa90ff4217e0633218c9422e0619061d030ec256605e64a7e03f7d0d9086c9433e033ec0d3806b4069b81365431609a6421602bb9155405d84891858882002125917748c9f47ff888c9101c08860222824fc0ec40402020201260126e22490633218c9422e0c3a0959817990d9086c94365236590cf80cfb067f01a000d140d2e034e035781a6e0d5a06dd01aa0334004d9426d232d9134c84c504df8336819bc04fc02a0a2879090412e617748fff06d5236ad0dac867c067d833f80d9006b20362834ec1ad605e6426ca301c15dca0a9457f86cf91556202c429485ca87ff887984286222d07fd222a911523b1c1e9e86f242fc0c6643192186418740c3b03110887808008bba47ff81f510fc410011774a1fc422302238111e0448075381d69422e12b30a7e017990e9c86c84364a19f019f6069c035a034dc09b2a18b04cd01d45134c85340216027a915dc87064555037180e3c162a08008bba50de21e60422e12b30a7e017990d9086c95033219f019f6069c035881ad01a6e04d9426d2862c098c2148134d0bba464fa23a808f00479023d01df81e3c217e0633218c9422e0c3a0959853f00bcc877a436421b290cf80cfe034e035781b7404d9426d2862c196c899a0262826fc1df48cde077ba14680a6805414289225a81c348dc6037a092685dd2327d0978214310c3a18d018d40c6b031b0863c1f0ea1a1026ca1369098c21ab4339043c43210400461d831991b54867c067b81b04102e8857021605b2869da33f80dac0c66461d83f991474064105cb823fc22c88560258b0579455501904172e08ff258b043e082b04c5029301369376a1406080084d9426d2267ca16c2ee942fc0c664319285ec40cc05e64be4a18048d142ee91b54a0a82449049645dd2327d18cc8632461d8855d422e86010300028f80a420499024e013650d388d3a469da34f90cf80cfb067f01a080d900d460359034bc0d6c210e457723ffc16dc04b942db02add098c624208008bba42f321b211b2e867c034101a700d6206b403408136509b484c6040ba10b015dc85b6156f0a37051d0f77820021259193e84760477023bc093c0f1b0202884950d9086c94365250d80cf80cfb067f01a701b540d3706ad036e809b28c6643192845c187409a6483f23368f7742ee90bcca11746d521b590cf80cfe0360834ec09b28c06060385b2883f219b0f9c42ee9193e8c664319230e80c020c4627cf0c0f0320960d85dd2179941500c664319230e8092c8bba464fa1799188c0601026ca1a711a76867c067f036dc1abe0cb6451f028fc2a0c125917748c9f47ff817000b820b87032d03ad80eb80786078783cfc1f4e0fbf03fa21fd80ff007f9049d032981954209e102d817991edca0a80633218c91876062203008311c0c000fde426ca1a711a748d3b469f219f019f60cfe03410343c1a7e0d46035901b441a2e06b604db82bb909781c460826a39691cb68dc6037201b880e020706073d01d0409b820a9420021004082c1889041b81178082a8f7f42350231c1dbe84fa2b8b0b3f156f040046d521b590cf80cfe067b834ec09b284da4268942d820022ee90d9086c946cba19f019f60682034e01ae40da00daa06bb8369c0d0204d9426d231990c64860110430205d098c20820c3d04004215010b0099c58860800883a041b05858e232054869d84a6491e430dc131c473608741556476fa33dd0d0289f6027d019f00d0407ae47b7236a81b2e0c664319230dc876c1594371c857849810d76820021b211b2e867c034101a700d680681026ca15e1338251ae177490ed02f3218c9133c6f960c9ca047193d104d4eb3a39690dcc0dc6073b039e80c9ca043193d06e6039701cf8aee430ec2c242eed0ca0864803251bea85dda194118fe063e02f92323c330c2eed0e640e760327232790c9442760ca09d674b2621b981cb48e7606e301939193c8e7a03241b2582002125908100886022203af80ec4074c43aca30ec138e86a246a3219f019f606c806d585038633436a90dac867c067f01b201a766e9a092c86c84365219f019fc0d5e0693049b496f45111098a06c84365219f019fc06a206d501a802d228c4e0c630c66431921870d99449a8a2242eed0aa40aa6076da4e703ee47fcc13de07954fcf814d03c941001177484be04bf0130013de7e86092c8c9f421d02bb90d688d6a46b5a1ad92fba867c067d833f80d040cda034881ab01ab60d1706af834f809429336046ba150509b4895a052b227f8f7741b211b2e867c034101a280d3806813f2305d0056d8b678a8c0eda8348a34990cf80cfe034e019f80d947eb20ca084a646fb21ba41cfe0661431f017302d4c1be41c1e04a6429b011844f3c1ce50e788dc60374837bc1bdc6246200e584617749bed026ca5e4d080084d9494c9bfe8348a7d350cf80c362b9b0a2f0fce89af883c24ab0fab4327d0d388d3b433e033f80d5806d60afd050e844d830ecd9d43d6d09f21eda266c6f2e10be5d3e174e0462098b24290090a049545dba4b641cbc841546e7810840de211c617748daa436b219f019fc0cf70364034ec2aac05e6426804d9869d9b9e84cd8a1f880321cf91cfe86e60374837d82e4e129a2b74413a3cfa37ae1a3494e34341031181b5e18ca20f092ac2cb50ece427d07928200262612a84158c134d05340ddc02a6d092891f21c4d1b1e3acf1f46080104be04bf09af820022ee912fc097f2bf306504b25058b02d1891b40bb90bba4348a34990cf80cfe06d501b28bce41811252658ca0800846c446b2109822f4325cc3e41001092c8a76053301285110c088711ad0400424b21024081408eb023b023b811de093b077581e00100c04050497824d83e4a864506439941825c048c85dd2327d3e160632483c018940cdc0c4602f321b210d92867c067d81a701a6e0d5a06b381b083ddc09a60f87a219826cc79ed0b64856a457304d985dd236a91b5686d646d7a19f019f60cfe03410343c0d5806c1036401b380d5406d9069d835ac1b0e0d1a02f3217f8188c1eee3de31d674a929c65848b07bb43be479ee0a60287a0ef89eba077b27b3d167e1eda078322b380c7806044281214940a4c0eef44cf01de50a6804f90b038a9b89831c8a832821cb80e7c066142e613da8eb3a4c180dcc0deb038d1d75859f83ffc0c780b6f450321409159c0a7a0293016c90c088eef42e702e78133c04d603bca117809f208d70bf40765832827aa8203c9e39437301be40e7c074209a1019850928852c06f721ba40e7805cc36d508660f4607a4c1e0c8ace047f8190415dc8aaa0f4d02499090c120f437301c980e527a520de88dea46e301b900e480728059f0b568f12a72290c8006100371232791b8c1ce609120c970ca78652030f889264373011f80df20dfa02532105514d405d2042d04b483731d6784f7833d83c9c1e330ee1a1460145e0ef643be240790dcc073e0f36a7964398c3c1a17748c9f432821799328206c84364a1b290cf80cfb067f036a80d840dba0319260ac196c86620330a1924c12417f83c3c867c036082b383c30194f0ca40125128c2571a09bc13ba17cc7932387819423c849dc3428c028bc1dec877c4f2183c193c4a731a3a444c9a3c661dc3428c028bc1dec877c4f1a1e3986e30386828ac2eed11fe1824424aa3258dbfc2198f19429f8f07c770d0a300a2f077b21df13c4a0f064f1484afcf14415580f088b970320916085dda72290dd098db437483258a69c2d3c2ed42ee91b5406324c39818003c2e3c1a190c16c20d680daa02bc27328c0e41b9809288495437c9aed85dd23ffc0cec0cee053b829ec27588db7436e236e90cf80cfb067f01a700d5206b4036c035680d840d8f0365077c00bcc9df2059f818f0375498244643188285dd22198e5e42f983ba61ddd028003bd911fe1824424aa32180de88dee450f037180dd2077c439801cf027c49b4327e704c40264026381dec8eef447f8190414ae049549df050a85dd2219809b484c405f701320131c0579077b23bbd1e0c88ff03208295c391493530a150bba4eab075f809781d67437301b941bd60e760ed8a4eb11b748a3b067f06c6d0d9408660ec305e6851d9da785dda6fb83b581b8c15f515634df702af80af88ada082b0bba464fa75801e0c9b1b4433074883b0c05e6436421b250d94867c067d833f80d3806b1035a036a81a6e0d5a06dd013650af28c66431922add0c38107e49598336819bc0a1e134d0be608b6a18e80c820ef6426402819376a136a0bfc04bc0eaf8759d0dcc06e506f5839d8147675ca391404954de084948eb003c1939d0867c034e036a836368bba443307488e9b46fb864f419410df2072e039f045c1176e85cc38771c8a398d0bba47ff819d8275886dc451d833ec0d840d8f3a8b0bba47ff872e409781d42433b04eb10db88dba451d833ec19fc06c206c781b280bcc85fe0e73270140c0460d617749d194433028ec3a6a85fe0e462748839d0867c034e036a829fa1366177485e64364219f00d3806b1035a035f80d8806d006d501b6009b49c8c4e91031990af2982a05559cd2859d02cdc0eca8784421f010f02bc4041548f884a685dd2327d1ffe0a3b0e6303c1939d605e6436421b250d94867c067d833f80d1406a906bf01b101b5406c206c7836e839f2859a059b873f90ae05122193e8fff02d822d7919b62e7e193e9837431923199305412b3083f21de519b404fa027c860d10eca940a1ddf05fe0e72a19f00d820ace0e0185b085dd21a700d6206b406bf01b100da00daa036c0734409b284da43008301c18be86324577a60a8166e1cbd30310c9f47ff810e80eca9cca42ba02cdca24460dd0c6484fa031207798a9e8549438c88494437301be40e5c5b1e0be48abf082b166a18f504d946030301c2d842ee90bbc0be605dd22eed38dc04bc0e4da2fb8155e05f602ad013691e0c8784469d2711819f605f24355035fc140c0b47477b22e3c0a38117049e3a1b98191e628a17749c25051d8721138408d7f467d834e81b5604da45f58263818cc8eef4e4403c1929b2087b043f8415859b82ce80f0897ff0ecb0bba451d870811afe8cfb069d036ac09b48beb04c70319938e80f06459d01d952a8c5b9a15be15250e3121b982e98073237ed0866025e070e915be1c470e26828ec384a1c62437301cc81cec6fda0e5c117045dba2e3c0b9c0b464e07235f91afe9c46033e033ec0f088d660360836ac186c0b5e462fa3199163415aa17768aaa02ad0558c0f089c460be50a3b2a4b0650439821cc91b8c06e6072d01be40e7c117045dba2e6822fc129a1e0c843a055781d95384a1c284373028ec3840916d4360218e80d000d9b0e1505518b7242638186e2fbe20529c1c461b954689d6236dd1476067c06bf02d190b488b8f031d119d8397045c1176e8b8f02e702d191afc8d7f433e033ec0d820dab05af215c863342eed0be49bee0ab1a15f115540ac705a326d6c5af415a431028c8631011bee0af90c3a138f05f2455f987484cf88178a6c821e810fc1056131e04c8040ba13442f342eed37dc18a2464f215f115f4860a05fd05f28a320bbb8200221a810de205e0be48c7b0cc31b31094d076e459b8ede890e86d686f7a1be51b8c06e6037a0125511fe08fe08168f778417881788dfa5f4d26ac921b33a7102f49ab25f4d0dcc06e506f5856dd2d3c0dde4abb10328c4b88d78200262612a84099f29bd067c067f01a700cfc06ca373d04d20c0908fe0b9381055094c843106f7a2bdd1b8c0b4e2cd10486029a128d8bf39a578add8d3a824b2327d196c86dc436f233ec0d040696034a17cd888013ff878b03bd92ca095ef20fd040045dd259742aac05e6426ca136909a2596e17749b744c4c2550809a204da426405e682fd0c9e824b24b7108b81286193e8cb6495995f1829a026ac4f34311c0aca2c7e0abc17ca0e6098950e650afe0b3106a94355219f019f60cf7069d1b748a3f0495850fa533836e461d837a453b45dd41b98816c100117749542040ba6dd025320f8703e105e6820025508102e898f09b50496464fa1704170e0fde4d9f07ae863d8442066bc2eed192c064e46078514863f050a834501a7009b4898f0881a12d89ffc45a45ddc446c37141b050cf835fa08008bba42640263c8214339832643ffc099804e907afa13700a4c04c50d922281d0c4406aa48228632864fa19f92fce8cfe0312981185dda63ed28928c7b03080c9e861d8319936702c3a2fe8319a18cc8586495b8dab82c10c6685f7a281d1b3686801aaf17cf193f065046f7a37d91b8c06e9072d039fc176e85dc45d311b48308864e85370465831f06618487810c013cc14e2092a93be0a1311bf4ba601b981bd61792092b0650471301cf8b05410c024542e9c176e8e5a4397237180dcc072106f582cb912be12521776865047ff83218147618e30d6522f6c17bc0cbf03fb01ff135d60f9745bf033d835e886e6037c81cb8094c992603f922e5cbcec5c9c094c8def4c93037180fe48e5a209b08fe320d16ef139d0b7e067b06b7d0dcc06f9071306b8820462a6e2db23b9a0a841ad80d181add86f5855a4816c12510de88dc603848386896d440790dcc06f9025321218092886f446f7237180dd20e1a039e0289d0a0a326e1ffe1a924d4a06b1519ec1fd21ffe19360d60a33d87f542de819ec6afa2b52129a1ffe0ebb032823ffc0cf20cef0330a39e91cfe8dc60374837780de80df6024a26ab10c8c13420f950bba464fa3ffc0bcc9941436421b290c8a1926033e033f8196c87f0434e035781b540d2606332199818740f5f4517856c0347e1dc61ffe0cf61ff7065047ff86a2d0cbc0ffb45bf05d30ba742de80ca08fff0d32a17000b8805c5075b81e801fd4993602ed239690e5c8dc6037301b881bd604954d3a865050bfc61f208008bba4c3e262880bfc0fd642f3223f80d9084154517819f0084a069c035a0670440bc2eed193e8fff0d12a1308130e074a079f81e89326c1a3d03cb2191434aa32da0c6491cb3131064605dd2327d0bcc86c84365264980cf80cfe079da1a701abc0daa06930486c18cc8666061d028bc0f2295b00767a4cd82ee86262193e8a160d1926505190e0cb64331068d025ea289a0e1c86e634610494498f0514837c93428200262612a84051802362136111ae88360a99a11302654125917748c9f47ff864c433ec85c102e102e18170e0eb603fa232980fd49a0c42ff02ffc0c04194f0319212511b548480033e01b045af42ee90bcc86c84365219f019fc06a2035a01ae40da00daa03500609020ec8c6647bfa623d136e89b6481e8137820dc3b7e193e8fff0c9b065710c8a0cb64331066f433d68ebb4b73074685dd23ffc33b204954ca7a17f80bcc86c84c93019f00d3806b406d5018c933b619c51faf19ce09ab076e8ce8a673c0edc90294be9a46b80dcc06e52b6f0fff07eba1918177485e64364264980cf8069c035a036a80c648a2f0aab0670428445ede0800843802bca20e826d410011774999f437c21be51bec86e4037301ba41d0e187c473f817f80bcc86c84365219f019fc068a034e03498334013360cd18205d145e632208009542051790c18ccb8eaf85dd266591d5e864602f321b210cf8068a021d112a85dd23ffc33020fd7491b8663517fe06020bee995485dd217990d9086c9433e033ec0d680daa06d3865510c648564189f0bba4cb3865f432c8125632f00494437a237180dc4413a0c8c0bba42f321b210cf80daa031921888094c84b00258858751b8c0e5a039c81769169e326e32ca190509290bba437a2653d1b8c05fe073d03a180bcc8a2f31db194142ff061f10dcc06f90ca40653c32a012521ffe0ebb07eba44002bc46414ae3c2eed0de88dee46e301ba40e60073c30f30bbb437121ba11b8c06e9039c83998c3cc2ee9193e85e6436421b250cf80cfb06d5036d80c648cda191d0bba4340a5f9d0d040bff28710fff0c512636c0dcc06f9039f01d1031f6049448df83aecc8f42ee9193e86450323032d90bcc861c09a006c88200264083208190f0c8901055082c0817425325f9d096004b132030fff0487846fc3e542ee9321806460bcd040046cba1a080d020817420b01055090a129a1ffe11bf0fe904252b8f0c9f43282188819b40cea088b0cb686f7263d90dd20c1f039e064e85dda1bd11bdc8dc6037481cc00e7805f24308064e836421b290cf80cfe06af036a81a4c0c66431921888c69c2ee91b6e8dba433e033f81b5406ca0acd063285dda1b890dd08dc6037481ce41ccc14640c9d0c9f4328232d9266c06620333019850a82852e0675217502534100117748c9f4328217990d9086c94365219f019f60cfe0345035781b540d7706d3834981ade0dba0633218c9266c0cb64333018700c44189702a0a198815f608d74297029780cc2842806752313d0b9c16421cec187c460f864e852f04f0873d239fd1b8c06e9037a037d8c48c550826cc116408b0313e1b8c06e6037a01be430321252112c13860800988902bca20b808300585310b0400441b820e8155c061e429304e1837310298c1aa15a42d842d790b9c187c48c08bb785dda1cc81cec05f24327217e464dc17c91b8c1cc20ad810561774986b0633236a90cf806c10364060982f342ee93092185f0c30a1b711b748cfb067f01b080d94613a193e9858196d0bba464fa31180cdc05e64a1206c982e8181d830e01e11172e155948b821b980dca0deb038d0613424a460542f34157011fc0af74218841585dd2327d17fe0cda02f321b2919fc0dba065b218700f088b9702ee245c11cb486e606e305c9c818c2b7c19ec605a173e2d7e193e87844c15832d90ccc0cc6028103bd9172e5f8e3026327e193e866506630b4783129812830017cb86430190411fe0c9b424aa1cf10dd237ba1b8c1bd22c40606e08741d960ba01316448704a687ff82e58c0a45b98bcd418002d842d1c55bc19b85afc187065b436e865b41001177497dd0bf3818c90af2857846d5215980cf808174364015642f341001266c1599441b846c84539216867f019f8aab459282ee436dd1b74867c067f01ad01b5406ca0be48632867ba19f90cf80cfe06d517e98880221b80cfc9599067f0541c633459285dbc33dd2fc419fa190e1812281e15e211fe55660cf80cfe06d5036e8bebc2b382bc41ad11ad6867c067f036dc0dac13ac0c650426102f067c067b95568814a47c824a4179924461ad2188e06252f95095e09431149202b0bff0b6117a5196d0bba42bca50702bc42ee90d1406b1035a011b10af28bea05830ab78200215e52f62883709f206c882f32311865b42ee90af28578455ba180024481ac608008bba42bca15e12098083702f3211b10c000d1a496086328bcc863285dd236dd1b74867c067f036a80d94473e08c813c6174e176a0bcc8c460c650b772f110bba464fa1894188e0cb6483d05e6826805e68b93812991bde8df646e301ba41cb40e7f02ee25dd85dbc2eed2eea8aa6055381fa00bd205ec051d846fd0dcc0deb024a24dec094c84b104af82edd2740396a2d66194214765dc614341506172e05610b550bbb462b85d302e94897b0261026180e940eeb03cc03cd81e7e07a407a781ea00bd40bda0767a46fd09f00b3a0373037ac0e680738024a248c826f606110793212990c9c8486048716828218859685dda5c9432841ce52e4640ca2e5a14a90253237bd0df086f946e301b900dcc06f4072d01ce41cde0494424aa1771176e88fe05a781055205a048805dda1941193c8c9b4303031bc0ce41932177686504b9185c9d0dcc1725237f06e506f595ac8637031bc64dc39d90e7886e6037481cb81bdc0bb74258849483282323c0ce209ab09e9169f196d06ec037a0381c1cb40739024a212550bb88bb74258852a4094c86f8437ca1b900dcc0e6f0b7e8273d108c0415481682d3c0910064c1937042105cb88ab8371037bc082a84a64242812511bd686e6071301cb815368967176f0e074382237180dc80def06f501c48094c956a09290a3b2dc908470b130bbb432825b642d8c8c6e0637833d816fc1029464da1b9873b42eed0bdc0bde067b02df8205286e60372837ac092884954adba37790de28dc606e7837bc1cbc1564094d0650467b02dd8205e968909ab21b981bd60e760b0b0125111ce895f0253237bd1b8c0e5a02ee22edd0b980b4f0330a19c864dc56dc24a440bd0dcc06e506f584d59092896162b6f095f094d056e031485968473a556894e42e9c14de1317176d061c18cd1356424a256dd0ca086f148d72373c19ac485e187e17ca0dc40def20210a9e054f857682002125909c884e2444309b78af3928d85dda303c4d5c39e91cfe8dc60374837781cb40df6204d064c4328229b80ce20672027922edd22361c1a0cf80cfe036401b5818cc8632461b150a82dd0fdb82dd0fb7873d239fd1b8c06e906ef037d8adc4229c52dc131430f415709cec39682ee42e980c542cba177684c204c303c99118c08e74ac109e6830c8cd78aab0132026d4263c40bc327d0d480db7065b218980a64277e200c05dc45dba17308e041001092c88eb0477050282e8016e05dbc39691cbc8dc606e781bc411ce846220630b770817a1b981bd604944243058e9094c92f0200d04a646f7a3718273c8e5a2bff073046e30e678453135489dc8c9f89ab240bd0dcc102d4210934c873d239fd1b8c06e906ef037d880941259193e852013f50bb742e904a682c80c4f85dba446c6f7c27bc4d7c19411cf40e862bc714a942e912d98814a4a04af541bc5235c8dcf02e612178373160d8328238980e7c15ce1537070a0387027ec5134198514de2a6e0a5c15060ca08711438a237180dd20e7a072f819850b98177223cc04a6429b04768ab8433683194327d0d480db72b650db7196d0c3b2bdd08e7423a222fc97c436dd255818ca2b6636de18cc92e609c50a670a83046025f108e74aad022fc20ac14d808c20a9b4ab608e78675066186f7a37d91b8c06e9072d039fc26da1942193e955444d7a1a711a74867c067d81a901b6e0d460ad8832d90a52544214b419861b54319a1a8c904518cd06e60df306e506f5855a420ac243c20ac2eed0ca089e744f32150814dc04d40330a17c917344d4619f61aaa0860085f09e9134111cf08e7423a2217c084210560cf81aa6196c8626220b08a708e90c9f42a0a552027741251092a8485209d0494424aa121480cc194109600a6f024a21bd11bd68dc60373039e80e5c066142e605da85ff85e68200236a90dac8daf433e033f80d040cf70348835ac1a34561e196c911e0bcd042a11af133611af0bea0bcd04860969046409690817488004cd80af0885611af11651bbd08e746ef237180dc40df7020aa121425a4356929368cfb067d154288dfa1b981bd604944258812c0176e8a9b472fa1ba438a4389d1b9e1bc609602a6e11fc125617768afa4ab1817e02f9412c45dbc2eed15ee8c0e15f5049643488552908b41286196c862613bf045208e9049548f9117088768c5f8200210e0a6643b3913ec1e420e8c89f60e99040045dd22a78153e0fb7421d14d2869f81a90969c18980a5432da0eca89f61ddf0ed744fb07aa82002219c086c205e28fa5336286e51120de88deb46f7237180dcc06e90398039e80e5c073c28d30400424b233dc0d22140b102f0bba4a2201369280c8632426ca2fac0c02179a0a6032da0e30871a471b237180dcc0dcf0398039e80e5c0e7728d30481052f8a1b860f0aee859d0fb78348a34990cf80cfe034e01b282888136a1874138a080088174881a51b467bc445467bc311c2f3411b1089850621b744eb20d14868c433e01a001b6e06b009d6054186278186862fc180431942ee919ee867e4340a19f019fc0682034e036a81b740d97026d24eb00bcc8beb18cd0cf7433f21a050cf80cfe0341036a81b740d9709d611cf85dd21a29280c867c061b123388608817830a063082630225827ea136a177686e84a5421ba40c200c1f073305f2860f02ce823442bba131c138a19f6356a299652d610d6205e1776865042608261c16fc04a646f7a1be11bec8dc6037201ba40de80e16072d037981cfe0494428422edd09148c7e271b12844a3f14618200233dc2924884e102f0bba434e0523c288805e644c709af890806e5837121b9525b28dc6037301ce40e7c135e22e1149d03b4213e43b4c13e813ec1ea60d588d5a433e033ec0d3806c90a2204d9826ca4a681a9c06ac027e0a1b8a45040083b9213e83dcc515c200449c034e41b251b2c8d97467d81a000d040d5a035401a0409f8081744838a1b881906f48253237bd0df086f946fb237180dc806e6037481bd01c2c0e1b0372839fc28be1461082b067c022613e382160817864b123885dda2dec0bb88bb749af2307c0c2017ca0c8017ca16fc047e092b0bbb4328213040984098702842289918fc4eea19ee1315102f06914693219f019fc069c033f0136508008bba44cf043f8260e179a192c17ca168c85a446638b96861b85e685dd230689e4c10011774886a04378205d25b88681460d018380d040d970bcd06821b2f0c9f436421b290cf80cfe06d5036e820f012e9224d04c6102f0bba4a0704eb00af28578463322fa8a07c2b3c40bc33ec0d842d7e0800857942bc2504d0ab00acf20830bea030005e6891824ff8a074235d08d890a8022c02258881c2ee90af28578455782b382f342ee91836060c0bcd08af0943089b021d011b10a804e8e0d148d1a433e01a081b6e0daf27910c7e19af08b611af06c843652365d0cf80cfe034101a281a4c068121d50d3b4910846c85dda315c192c13e242f9231f80e608c9e46e30399c308c34e919f6351a09b28cb64939869c833e01a2823642eed0ca08649064b019850be4873e4373073282e805da89cb917085dd230ec1136046c4345234690cf806820364036dc1b5e13ac0318a319917fc060e0bcd13ac18cd065048b8217710dcc0e5a48b6a371818fc0e7a0cc310fc1bd5073e0330a1cb897b41924330c1a901b6e1017196d0bbb42608261c507c1941094c896602ea011c50cc28b9a08ad0c9f433b10ee86dba36e90cf80cfe034e048f1098c136a166e0c3b055592bd86e301c842cac472032842e5c2c442dec9ccc159840bc4c00378c40bd15ee86e60e3507114713a1c511b8c0dcf0374837bc0de20e5f204d05d10cc30b7e09bd84dbd18ae06f446f5a1bd91bdc90a446e301b981b9e06e9073d045c11cd4073c26e10c5706f7a37d91b8c06e9072d0399c0e720e7f05dba17710c224d7a268412521876319a23f22ede187606d618cd08ff26af043825b91363054da4bd50a200c7e193706504296028380cc2864919370650464f219390cd006720cc30a9b4282051285bb8125523e440be263810560dc48dc61c2d0642061f0cd7837c837e823a0129a08e88dde46e3037bc1bee04a645350121893d4265c0ac41092090c129a08c2129a2558319a0ca085c402e281f800f9287c042eca28d82302407a2650125a1cf4873e473fa37180dcc06e9037a01b941bec04154253211f8090c249a12de04b60943101e437301be40e5c073e025324018174e2ede0de88dc61c3506e24372a37180dcc0dde20270b9a0cc310a40929040045dd2327d0d4806c802f3243b40c2a129413bf0bba464fa309c0c28317e0b422ada2532205e0dca92d9437302e9c907c19f035a4474c6334373c72f439e90e7c8dc60373037780dca04744453041585cb92e285d30bb78328229a814d604a64330a37d90dd239fe1b8c39ea193e8d3f06db826d9187432da09c88c5f48228d4682148817865b2187055bc16e80ab84b4a19fc0d3b09b504a14298854182002444c40bc27ec513c1b890dca8dc60373039680e7c427a136c4062259810bc08b821b980e4c0729258d0def437ca37180dcc0e4f039302cf82d542d5d253e8e4f482190bc83410daf833e1298859b830d80af291d218cd0b3702bca40f91ad48cfb0d7509db42772313845dc327d0c4c10ed488f0cb6835201b2021da277e0cf836aa22e086e6037281055114c047446ef21bc51b8c0dcf073d039788b7445c116ae86e60e530460082b06e5082b067c0d3904c909b5069c09b50400442b010b04edc10a82774215845dc26f8136c861e469fa19f036841299153691821bdf0c9f434c81b70196c8529052784ca8253210550df286e60dcb06b64341034f826d437bc1bee04a645d38118825a4125913bc84ee44ad88bb833e0cf7833e0db7865b21a0836f419f0352431380b3418ca092c896e04b584a1867f06ca85dda44610c50488a17768650492a22a3809f204dc092c017c92486066145cd030f8162e8bfa19af0bbb431482cbd182c27aa17768a9b4927218a4165e8c1609e90bbb4328217c924860661491b229680ac404dc020aa10c0278c18a8165e8cea421882d9856f430fc132c273e0800867e069d843f840bc269c28ac2ce8918419411734066a162f06c80bcd0c1e24610b3e0b5310d20870843a90d148d1a433e01a080d900db706d79104868ba47442bc417990cf81b220c1433aa19fc345e0ca08c572235062019af0cfe069d84d98378a46b91b9e0b9a072f05dc8907210f0087c04154372a47c40dcc06f9094d1202085202edd09288e5a472f237181b9e0def03788129912be11c60ca091f70253237bd1bec8dc60374839681cfe05dc45cd11c084b3012c408e28494437821b986f5c19410dc486e546e301b981cb4073e08c0117085dda18180c0a33aa0ca08def46fb237180dd20711072d039fc153685dc45dba2e688c4c259c23108a9b45cd01c510bb886e91cbf0578436b233f86b5c2e9c25a41799186c319a09b48c66469da33f836b440c872d412991bde8df646e301ba41cb40e7f05dba2e98330c19410df20e26039701cf822e084a645dba259c0ba80a9b466b066182742177121fa1c120dcc0e261537065046ef21bc51b8c0dcf06f7839e81cbc04a64330a17505dbc15e109b286b643410d3e84db09df837306f088b6a1b988b841771224616260dc838fa107c10560ca0917c02ee22edd173411880253237bd1bec8dc6037481c441cfe0a9b433a066183282175012ce0661454da39e91b8c1c460dcc1cba176e8b9a02ea066185cb9164872d239791cbe8dc606e781ba41bde06f1038a0129911cc84b21537072e039f040182ee42eed0e640e7602f92326d0c0c327a09e48e0746e30706867b1160837801be42022239a177685dc472d2396d0e5c8dc6037201b980e600728073b032791936860602f9215480aa816a608008496440ba128510ac04b611af0bba47ff817d80aac114102e4811450a52333a092c84a802548cce864fa140918ee0cc722570bba4899244d415dc8bee09b50b5b05ad067082ab058685dd23ffc0bcc8c070577216d80b940b0e156f0400424b22218110e11aa193e907808770c66887e8e3e86dba19f00d381362113412860d948cfe1b750e7a46e30e5a8667862184cf060485d3018a0597c1988330c19f00d38136617748c9f467ba442c870c2ee9193e86914869219f0184e061420430bbb42fc02fdc64f414c8277441e087cc1001200a125a19fc19fa08008434209504ce09b306e41cb706e41c2f0dc60371041585dd2327d21e686140876a41e865b42ee9193e863043192309c19dc32da17748c9f430a10c282002125921ac0817422c010d011ae90a804b784a185dd2327d19ee867e4340a19f019fc068206d5036e81b2e431e092c886e0853042a0250c2ee9193e8691469321a510cf80cfe0341036a80d9406de083c032d919dc107a0319218902f3411b1106c136a0ba02ede176e8ba7094d0976094d049645dd2327d216804a147f58329885842ee9193e8fab0653817990c48063043192150008d88896044b861e825b0116846bc25bc089411b20de88deb46e301b981cf4072e08030bb7863f85f282002125917748c9f48448205d08b00434046ba12d812de05400633218c9184c062402f3232b8195e12860800849645dd22218110e0ebe03b1023590bcc854003120632824b2327d093c093e196d0cee030d0c66833b01898319410010d928d97467d81a080d8406810824881785dd221b8112c105d0826017990d90867c034501a881b54046a42362150014f406324276100d85dd21ad11ad6867c067f01b201a2e06d602f3211b1186e054018cd0494424aa122011fc1056172e177210dc05590af3086e102f0400456782d79109c15e219f636ae1174205e1b8c37be0bcc881746cba1a08340c30d82c241058205e86e60372837ac082a8494442f8121411ce8dde46e3037bc253430d831841cf8200c40a60dca0deb020aa243c24a41bc00df2072e0473a2edd12cc129a14d4129a1b8c1b8a1b5418c2149e0a2e0a8306e506f581251092a890f023f0415827b09db829901898278430e80a5213920df208e7423104a68253222f820ac30dc272427b8270c1be41c4c073e080302a6d0a6c129a20021942102e84a1433f233f8693419e00cf41986

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18740 22835 == neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| pos 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| pos 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18740 22835 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| pos 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b65 : f 65 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b78 : f 78 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 113, 120, 131, 153, 155, 156, 168, 193, 207, 208, 213, 249] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| pos 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b78 : CertH5.Sinz.extAssign p w 78 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b56 b60 b65 b76 b77 b78 b84 b96 b103 b104 b106 b124
