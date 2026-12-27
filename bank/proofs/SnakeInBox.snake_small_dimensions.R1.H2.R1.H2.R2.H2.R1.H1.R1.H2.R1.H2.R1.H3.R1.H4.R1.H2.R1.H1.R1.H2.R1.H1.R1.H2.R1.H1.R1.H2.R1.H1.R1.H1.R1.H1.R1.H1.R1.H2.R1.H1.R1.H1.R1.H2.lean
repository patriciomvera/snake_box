import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40134925950983))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 79791760605869319544422404)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863667727) (.fork (leaf 81605370723245044522893318) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 31337759301641) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402121)))) (.fork (.fork (leaf 128104447385737) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124849165))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 1433647) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 135801968418967) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 55530236715013) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 47834057990151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 128107132035271) (leaf 128107132035269)))))) (.fork (.fork (.fork (.fork (leaf 114912455598217) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132458688525) (leaf 51132458639373)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 114912724033677) (leaf 121510062301325))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61029271330887) (leaf 52232104501263)))) (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 122609573945543)) (.fork (leaf 114912858267791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 121510599237781) (.fork (leaf 134705007206549) (leaf 134704470204565))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 48934106488855) (leaf 65426915254295))) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 103367511432038939215151174)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)))) (.fork (.fork (leaf 135804116164807) (leaf 118211661586583)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 1777753) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 53332287234073)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579599))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332555800657)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727731888189)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4358443) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276537))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424073)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4424085) (leaf 4456855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4456865)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4440509)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4538833) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4538835) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))) (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 113261241024556) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 14698332214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 113263388508236)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 1925235) (leaf 37716295688)) (.fork (leaf 37850546188) (.fork (leaf 38656098346) (leaf 38924746820)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 40133034092)) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195)))) (.fork (.fork (leaf 5227125) (leaf 5309055)) (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 45639508545))))) (.fork (.fork (.fork (leaf 5653161) (leaf 47116083781)) (.fork (leaf 5833407) (.fork (leaf 48592659017) (leaf 6013653)))) (.fork (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6431319))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad505088d2a62bca082e9254c59cc17360d529454c5ccc1aa530a99c948864241531e5b061d4fca62ef61e5b063d4dca614b617869394c2d24765316730f054aca610020aeb04f587ecc12e617b305f98874272531e8704c382e1c14b61e5b0fad8316c12760cfb0bc38371c18761707047d8ff22685309f30bf987ecc16e61deb064d8f6427f93364905578cd4449a2082f16648c32415aa17dd05d885ec410620b510fa88d4042c620a31059f821bc135a0dad060687d1417ba1f5506224b3262fba1f69186482ec4106229489864c5fcc16e60c9b0fd182e0c6691274985a482ba414792b4984618cd262eea0a9d05a64f52618020cf9047c82b6411720cc094a4c24c4167e09ad06d68303417b93649860082b5445620859168482fdc6112082f11c48599416ca096504778207c13b20a9504ce833041a0a0d89045a8332247130ad517b8880442cf2323106c585e2c176217b10fd9859cc106231310685858ac12520a6906a887f5469221795043785d1418893089860085b2415aa08c5046c827941a0a3f61066082cd46b2217a89684c30042d920ad51a78820bc118a1f59046c834147ec208ef066082454106a17a90bb2832843ed23bf10fd9827cc176208310622821bc1a622591059f4efc6100217b306858332c1b0209290fb8835442f6215f30ef982fcc18e6167304b987b2c3c161e2b06e2879243faa1f2506624d3c63eca2f711008859e41b161fb306858bcc25ee308010ef585fac3fd61fb30b3982dcc13e60d8b0b85835cc176217b10fdc8c4c417422e718494835441b012671860082b5415c20b191be882abc49621fb304f982ec42f62083104a88f3443d0e0d8705c38296c1ab61f5b062d85e1c177608fb11588348419821f110f3087764135a0a95059f834141a621745043748ac64d220ad49e58c3004192217110660492c61a161deb1618820bc40222f309f98cc8c42f612f31991882ec42f62095110c887a1c170e0a5b0fad824ec11f631311498c59a4125131318b6482b543ed21e310bd4821bc2e8a3f609518c23a4125132318bf982dcc19361fa29618c30043e220a9106608316c14b61e871fe8c5dd45fa30a5d05e64df46180215f919a889344105e1f1105488330418b60a5b0aed87a1c4da2219090e8c2ec42f620c311b68c2d441b0126d18b6485f4416d2177505e648b462bba0d529e68c27cc2f62095110c84934610022011122087ecc2f660d0b0fd18326c16e63b518bf98f94256a334411d284cd4610021deb0bf587fac3f66167305b9827cc2e160d731f28c2ec42f620b510fa88878274a308010b1e85ecc3bd61fa30f8d859cc2f161679053c829642cb20d810b1c826f26f230aeb04f587ecc12e61deb044d8f64640221fa296c8c22742e9135918b448c6424b23160d04d64e646112a0d5294c8c25741aa531918b4e83322432317750fe64fa46113a0b489748c7ea412513691865a8364a4d230b05069a82412552308d9067c4ca463bc2229185fa8263279231fb304f985ec26923080106c585e2c3f6616730bd9877cc1b020a3105d849c46137a0d530bf5859cc173523118f0c8246412512d119a208342a6a23086114c0494461a2a0c590fea830ac2c561fb30b39877ac2f162011043c4a8461a960c2b0bfc87f543df208550f25824a412e61f0a9808c7ecc185520118b1e87e0c73412fe18400877ac3fd61fb305b9827cc1ae60db10b18836026bc30ad5067c87de43e8a09b898f0c31cc10d521e18494830c41b012ee19050827aa6dc30ad50b4a85da275c3175d0bd44ab8673020cd10b8d8c08418092ce1856a82d5418ca0913058682ab4195a0a189fb0c9d8415a92f6184b9827aa6ec316730f7549d86132a0d049db0c5cd41b252b6185a68296c160d23618bd9836027ac30cc90670820ec14b60ada9cb0c5e4c58420d9304c98238c142617d29b30c20ec3c760a5b0fad82e9c1b4e3d209e30c7fac58c30b7306b94d1861ab61fa716104e1863c7a175b17d087d6c184e177c97d0c5e4c18b6095b1b908296c1ab60a13055387e9c2fa608e306c94e686188609bc94d0c2b2463431df10660486862d920cc9056487a242de217a89d50c7ecc16352aa18af0820441b0122a194108e60279430d5b0fbd4b2863f660aea9a50c5b6415b238a18bbe8a28615720cc09850c78ac41431fa304b98226a5e430cc11b90c316c12b60a5b06ad82a9c3f4e3d2196108264a5a43177d0bb082f1c61820cc89490cb0841b2531218fa6827324243163d0fa5877ac137a0c030f018361254432c210b5a4c88611361fd504b9878aa58430ad50bc982ecc1b6617d29410cab0410093021863982d2a40430ad90b6c88f025f830d5b0fe34df063be208a093e0c30043c7a08d9066c88f0619823dc18bbe8b7062eb61f5b0613497062d120ce09ce0c296c178d29c18faa85ea2638309bd10e0c7ecc3bd53ec1863987b2a5d83087b047c4db0614b6087a9360c5fe43f462ac185a58cb0618e6171a9160c5b2415aa093b067d85ea43eaa17849460c2f1c61830a5b041d48306124617a306c282c6c3f661f4a9da0c296c12752b4186648cd062d1217a891a0ce5042c793d41855c85df25a831e3d0fa18350c2ef9394186c68263412ea21418efa826f27c8334410ef54b9061002163d06c68263458820d0306c0825d413792c418bd98d1063f662441858d87e8a70830b1b0bd14a1062d3a0b1e9820c5ce411f1204185ce82e4a7f030cc90564826244f0309f10bd44ee0617261e5304a9824a247031ddf058f824a25b031e3d05a18790c2ef93981843687e8a53030c6d052187a324303174304a185df25d030c01041d821ec19920cf906bc8250c2ec2388106604d2062c76248185ad859ea71031e3d062d85d6c14b61f5b043d8309c19f217430bbe4ac063bea098c9980c3304460317a904ad8356c16753501840087a7c11be08bf11004c4063c7a179305618270c3c0a0aae9300c2004159e1ecf0be7888061b02092905398d0062ce6170a9200c20042f660d0b06c08357c1251) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d179a4aed616fe177f0fbf823fc19fe17750fdf496d62c0609bc9cdac2004646234b5175a898d41b612eb58418834c4442a086f0b9c8211419f60a5b0f438c0d2696b393506d8858c41a62093104378d1046e692f358bba820b26e6b0801060085b2415aa17b306858360412520ac10fd48a552726b36350fd182c6c3f6617b306858f3526c6b0801131ac2ec42d823234951acb0d4100132358400891043f662c358bd987aac14d60d810ba68cb52606b1f8d052e820b27fab08010ef582fac2fd61feb0fd9831cc2ce60b7304f982c6c2cd6170b06d582e6c1ae6174d126a8f354176216c106c08cb5613420cdd05964f3561002163104988b9c249ab0c010b6482b545fc217b106d882b042fc20d310498820bc10de09290fd48a9542f460b83110a8a5561982165b04ad8796c1ab60afb059d8a70452f12a559a4a82e4a64ab0c01056a82e4c12a215cd0ee68b994534a0ca105c0892543bd617eb0ff587ecc2ce60b7304f982c6c2e160b9b06b985ec41b6223691e34834c41262082f05fb821bc125209e51c8a82e0c2f46349586918a642492b0ad5180a82e0c4022082f0af2888541b6209f30fd987aac14d6174d1c8a821bc6a2b1723066e87cb2722b0c010b9c823e410f61e7b052d87d6c19f60c87042282d84129922158418834c410de17390422823e4502b36c1067d4c056646217b106d8820c41a62093104378f79417ee23e596208f1a27bcb0ad51672830d4126a09e50b728a5e4105e0cfb0bf08296c6a0215db04dd82dec3f523d390be84b3962d921fa3058d87ecc2f660d0b11b4824a4105e1fa90b9c88b04108a0a5b057d85bec10f61e5b06ad823e41a7616db0bc6897042f512e65856a889946f4a32310bd88cc641b612265856a877ac3fd61fb305b9827cc1ae617b106d888da41a623b189bd2c2b544022082f0fa2821bc1a62172306d88d6962fe60b73064d82e8a534b0c0119fc8b51415820b210ae885c845fc23e2505fb88c94170620110417833e410f6167b0f3d8296c16b61f5b049d833ec120e163b06438c412464b080112fc8c8c42f620db1154c82a843f6608f306884f8964c4a32311f7c85ec24c4b08010b6482b54170620110417833e410f60c7b0b3d879ec14b61e5b05ad87d6c17b6093b055d833ec3df61ffb04838591c3e8e09a7064385ea419da1eed04a6835b43c3a09e304fa834746d0a0ac50f1a82ad459c22979050c8207c1b621eb104f987e143f6617d90bd987dcc78d20d810484831825a8b0c010b648330418b6165b04ad8296c3cb60d5b0aed820ec1376087b058385d1c15f60d07059d8c41417ee2285055785f443f520d690f768aa146b0a0b831008820bc19f209e305ec4d6167e620be1154c85b846a021fb30498827cc1b61368585c182534123a09929542ccd4417c22fe09142c5b2415aa0bd10bd487da4410a0d311c9c8a5e2410b0db104f985fcc3f660b730f55829ac1936174d0fd182e0c129a09f5059687b747cf131058b6482b546ff217a90b8c833243fd20989040c83114161a29790437825341b62172305c185fcc2f460b73064d4dfe62d920ad50f8c835a4159133f9856a830d4126a2ef911544d7e668520db092fcc2b043ba22fe10557893447df33441154c4bbe615aa3cf90560877445fc20aaf1e548eee279f30c01056a8330418b6165b052d8796c13760b7b057d8a5e41b6209f30fd985ecc3bd63c691ddc82b54567231009cbcc31a42e9129798418834c4188a086e9f3cc2e4c1a16099b133cca64412513a798b8e887a254f326711574825445a72233905fb834647b720ad50bba8aee43ba20aaf1e548cd44777324d11a544aee618020cc11f4c8316a7b7332b90b8e88ae4147a0a5d046e85dd4179a1e87066e8296c167e17870b0685ab2657330b9115cc2bac13d61fb304b985ecc17e63c690bd84c2e6767217750b2685834167e2739844e887a276733cd90b834ace62bca1ee50eec48ce63bca0ad49e9cc77643c092d39960c82fdc163229389c9cc7d5410dd2939860085b2415aa169d1f2c82abc3ba20bd1136c858d4116a17190bd4824ec1a760b3b052d8796c1ab60b07057d8256c19822e590600827d416c2160d062282cfc10de0cdd069885c8c1b6208ad04f98db663f660a6a936ccd96471b234d90664830ec79b31e5b04c38ff4269b30c010fb08b96271b30c010b648330418b6165b04ad8296c3cb60d5b041d8341c3f0e0b3b066485ea43fd20989060c836b4161a2e589f2cc57e450b12e598bba859326cb30c010b6482c1c110e0a5b05ad8316c1276163b15a08330270b3168906644a1662d920ad519cc8d26412d217190be885ea4768215da99ccc30042d920ad5047a82c842ba236990b8c85ea412763e99852d87a1c5fa1369985648b7a418753a99962088da2553308010bd9836043f460aa110744d2662eea169d178c8796c18761707128c859325e3325e90b644dc662dba0add1f744ec6610de1f4504174cc661a62086f0fa2820bc6a332ce911b449466180216c9066482b243ec20d69066085f4418b60a5b0aed4a866169a0ac904438f06616b6163a960cc34645fd23818920cc9da4147938198bba85ec42fe60b73064d8efa25fd30a11041785dd457d13be999f487e8a57d308c311f44cfa6170623e999a485c1c5bd31e5b04c38bf424bd31ddb04c385f4416d20bcc90f4c337414793ee984948354c11160b730fcd4eba6554208009574c2c6461522aa912344f3a6680217ea9674c5ecc1ae61fb305b982c6c3fd63d909074c36c419360b730bf94dda62dba0a3c93b4c2e4c1a16099b1168824a246d308010f7085f841b0135698f438261c170e0a5b0f2d87d6c18b6093b061d823ec611222b09534c261c3cb617069134ccd0419813c69840082f842dc20d809234c5dd43f9a1e8704c38296c3cb60c5b049d830ec2e0e2da905fb828445692082e96d4c5b2415aa169d0b268a6a67d5231a98b8c87c642f513ea986008332415921f6118d04eaa63e661fd49554c2b54795222a98ef282fda7953) (ReplayFast.packedGroup 6 0x28ac9bd1cce8c2f5d27a3961085f4c1826099299d1c868c17d617eb0639859cc2cd60dab14d1c5d341a62351490d1c34c45a453ea38f1e824ec16762983052d8356c10f61fc7067c823e419b23d409251cf3542f6138a3849d8a60c61470a5b0b9c8bb027e470d931791c5b8c2ef937238b9185e8c16361fb30f55829ac2e9a35149691c2b54170620110ae785794163224c3151187ecc6c470cf304f98e88e6e8608009511c58f41726099b05d18288c2e460d230f1185ebc1aa609bd1fe1c7f4c3efa2bc30b9c87ce470052bc3856a85e4c11f2087b052d833ec174e0a45046a85f4a63870cfd04de4870e1726165d06a98348c523926c39d7e85ac410f60a5b05ed48b0e14b60b5b05d38269c7a4124c3840085c6c19360c7305b982bcc2fe6374385d8836c42d8216690f684cd0e16361fb3151a4f50e16ba163296a1c28f43dba09dd1fc14e50e3ffa1e5b0b134c50e19b20cf890a1c2e4c3d560a6b04cd85d341aa60d230f964c90e3ed60d5c9121c5c6c18e608eb06ae4d10e3ff60807052d8796c140e17a715104fe0e793a0b1a97c1c2b543bca09f1056485da418761e5b045d4f60e3dba0d5296c1c78242bd13583859185954170939839b8c82e4a53070c01049d82cec14b60d5b043d8256c78f93a83851e82b745b7a1e191bb44f20e13360d529641c8c44147934838fd982bac6ed138838f918354c1a360c7306cd4fc0e2c7a0aeb04f587ecc12e61deb044d826f410860da29681c79744ed13503862587d2c2df20b849481cdef412753103842187e8a420717d511888c80c2f453603851e82b745b793a03867185f4a54071fb305054c80e75420d0a9101cb28414793c03851e827745b7934038bea82e8a48070ab506c94e00e3c7a27c10bbe833e46d820bc697fec2e4c18961f4b04cd85be41aa60b2306c24f7f617261f4d0f5582eac3f660973058d85e6c7dfb0ba305918354a6dfb1f4d0fd987aaa75fb0cf9047c87ce44f8122fd862d8256c2eb60a5b06ad87d6c154e1fa70613878f42f26372116108584c18260d930bbe8238c2fa52d7d86c982d6c134d257d8600878f42f26096306b187abc3d260aa704d38296c16b60c5b0b3d8f1f655220cc0963ec296c1ab6087b04ad87f1c19f2207d866087b642ef92fbd85e385df26f7b0a5b055349ef63cb616a69ddec2b543e8a08c50b1748ef6497a09311cde4b6f61726165d0f2e8fba2737b1e5d12664a6f62c7a0a6b0ef5896d41a592ebd8bf18207a6d7b1739066049af6180229dd06828330416f61739052d833ec108924bd85c98348c2cba1e5d06a987e6c16e6088b0498824a2767b163d0bc18210c137a1deb0fd982c6c17460d23164e4a4f62c7a163f166e8df742f06084304de877ac2fd61feb0fd9859cc16e609f30b85835cc507b08010b188f3541b021fe10bd84df7615aa17df0b18834c41262086f0fa282b542bca395d14668dcd253bb0ad5062d8596c14b61e5b05bd82bec1a0a083506224cb7613d60973044d82e8a59bb0ad50b1e85c8c3c460d230496821bc3e8a295d057587ecc3bd609bd0421857942fbe163104988dcd472bb1f11110a4a57610020ad5051e829742e3a1f1d0bef8a9e42c6209311f3c87ecc13e6339d1fce82e6c2ce60a7313ce836027f3b0ad5152a8d4044f3b0ac10bba857945b39339d84a88c95415c217b096cec3004105a1e87052d8316c19821f11175a4fa762c7a1eab0535877ac2e9a09bd0b0185cb2453b08890af44f2763f663e78964ec58f41726084304de85fac2ce60b9b1e664fc764f9a0b92978ec280c1965371d856a82ce41aaa08f9140a87e12463b0b9306858322c14d6099b1e668a4763dba0a3d04568797412521e550af6857a2743b28ad0bef8bdb41b6209f30af982fcc2fe61fb30639825cc16e60c4b0ef58266c169609eb064d8f0b4180216c90b1e858fc5cca0ba3153c8e4b42e461e2306918b9b43e220a910f7c826f419820afd1f3c8256c3ff21f6906ad82abc16760bd10bd44bdb612a2242d0b1f8a9e46b5a3a79173682e8c16360c9b0fd982dcc3bd617f319c682b8417612e6d860085b2415aa17230691821bc3e8a392d057087c441522084d05d88330413e60c5b04ad87ecc14b60d5b0f4382cec7cf2082d0fb48eb826b5b08010575827ac3f6609730bd987aac14d60bf3044d85d3417620ba30b608348c1b0209a105968e2b613ba3e789456c20042c7a17830421826f43bd61feb0fd982dcc13e60d7306d882ec42d82252d84f083602725b170d1d3c889342c7e242d06d8827cc2fe61fb305b98266c19363c2d85d182e4c685b0d231e66490b61726175104688fd34599a0d231de68df363f6627cd84cd8f332779b080105c9823cc13e60bb10688826846d9a165d0b668354c165a0d9b0639859aa6d9b0b9304ee824a411160b730fcd8f3362cba0d529666c833413ba24cd84948e3361a1628cd8fd98c33616360ba29066c5b347a993f4d85c98b9344a9a09dd0b2e85b341aa60d231ea6c2e8c3e5a354d9b6c82c6a4a9b09291a808342c2dc21fb304f982ec25c9b099b05cd87ecc2ce609f305398ae32449b0ad505668a9e464aa338d0ef587fac7faa1fb305b98279413e60d7305fb8ae3678d20bb099c6c20042c7a0b93197a8e7d43f6608f30679827cc1a960b1b05d885b04174617230f118348c137a0afd1386859ac18e60a4b06cd87be41aa61669061985fe43da1270d840089fd41a2209a10b5083374165a16690ba687b44441a09ab0bd5831cc16e60a8b04a5857a43df216d50bfc48836172609290f6887c2c1116097305b98792c3f361ef906a98dfd6112a17f893facf1a42dc20a730b39836ac2e9a3ef504ee859a46a0139f58f55829ac2e9a0cdd1f7ac2cb414ba09f50bba820b454d2094c997ac58f4177e0db104f9857cc2fe61fb3063982dcc2f660c4b0f5582d2c1936174d043f82e8c2e461e230f7c826f418fe17bf067e82bf43ffe1ff90bff82abc17fe1dff0aff827fc3dfe16ff057f8aed41afe097f0f3f859fc14fe0dbf1e3482fdc6ad2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84712bdc79b41a99397b8bc98316c12b60a5b06ad82a9c3f4e17d316108ee6a54f71e131c304c9ee1ada0aec913dc2e8c16361fb306858322c14d6092904988a47240f723bb063d4feee5d362fbb856a87d147bb527bb86008224416220cc099ddc5a9c47771e5b0efd4f6ee1b360c7305458ecea4b77083b0f1d8296c3eb60ba706d38baee584216929b5dc5e2c4d7716731d5dc7c6c3f452abb915d8caee2cba233a915dc348c3dba17a3058d879743f660d0b06458216c12521e550659877b4767709310af44acee147a1edd1e0148cee17260d530fd18ea841335253b86918354a727708010b3c821e43d423e3b8608836025c770b931d9e8f0ec402217eb0b3982e6c62353c3b9f8d8ae6a587709f105644d0ee180216c90f38825c411920d56901dc78f41076163b052d82d6c178e167b0bbe87ce411f13ddb859c823e25bb716c90bc9878546e3a1eee94edc200410aa0d651cad4fb6e1a2a17f8976dc2b5411f22bc30b3d82ecc19c62d7c916dc78f418b6175b1b908296c3eb6087b0613823e47eb71e830bbe4bd6e15a21ff89badc78f412760b3b0b9d8296c1ab61f5b055387f1c18ce3e1a9cadc58242d4a15e905d0878e27cb7163d04de8590c3bd61fb3060d4a96e113a0a3c992dc78f410f61e7b052d87d6c178e0c870bbe833d41299205b8b71823b27f370ce305538364a6f370cf91f948581277370ce306c94ae6e477a289a99cdc300415aa1e3d06cc82e64151e164f04a787d3c2ef215e5174dc21ec4586167a934dc362419913a9b8f1e85e4c12c6257d053787a4c2e7209a71c4dc920411f1289b85d182c6c3f66231c9f8dc348c6e352f1b8b50857a26e370b931f8e87ecc13e6165d0f2e8b6f41aa6093106d88b9342ea23bcc988dcd0b46565211b844e879da7c37177d170dcb0842c260992930dc2b3467a62663058c82b542c7a1e3d11b58a9ac17be2aab0fe782a7465d60a230f118d82c137a1f7d141987ce411f2087b0b3d879ec14b60b5b0fad833ec134e0c870522878d4132616831df14cbae19ba30cd0fd985dd43d560a6b0ba6834b4537a09f50fbe8253450660c870f9c87d6c3cf608f891b5c5b242f260c15050a87854555616cf17358a0cc3e723bd29735c5f0c19b20cf91f948781254d7280b1f958aaac2b9e21d30498858c4100216c9186687ecc2f660d0b0f55829ac1b0209291e6a85d3415821fa90bd48c6ac3cee099d1f554c6ae17c235a50bd84faae15aa17191b2c8337454960d2c9555c80444da61deb0bf587fac3f66167305b9827cc2e160d7313a94fcae14460d230f118c4ac402226d30ef585fac3f66167304f985c2c1736240b05d84c4ae100216c9056a858f43c7a0b930ae78d82c137a1f7d1fa58354c13360b9b0fcd87ecc2ce60b7304f982bac6c460a730445824c4125a16311e6a824a4147a0d810bd887ea42e3a0ac11e3485ea43cee1f550bba85c646cb2094d1a4585df4178e308b052d8365417660a070b5a4fd2e3fa63f8b0fd98342c3d560a6b04cd85d34429609eb04b982fcc629609311f3c4c52e6b5a0db090a5cb58c2e3a240b192583374165a2a4b84fa8ef8a64971e3d0bc982c1c110e0a5b05ad82f1c174e09a7114585df27f171e3d0bc982bac6c4609310496858c4147a095d0b8e8980415821775184585df46916094d05838221c14b60b5b05d38269c451717d316108204c1325348b8600878f41a1a168317904c22e18020ad50bc982f1c2f8e1fc706138296c3cb60d5b0fad82c1c15f61fa70bad825342fa60cc1046a823841489360b8ef585fac3f6616730679827cc2e160b9b1d118902e12622a5504944a02e1b7216c9056a878f4172622b319598c3343f6617b3068587aac14d6099b0ba68d5cc1aa61edd14de87cb43efa0931141982e8c12521f39044d87ea411f209730bd4821ec2cf609eb0faa8296c16b62d43067d82e9c134e171d05228b084190609929ab9c58f43c7a0b930bc987e4c3fa62c73049e87df47666283305418328c11f237d30be94b1ce10020c010b1e85e4c134609bd1f4e8200c2c62283306c08336415820cf91c408330410f6167b0b9c8296c16b62bc30f9382e9c134e16a305598b0842dc60a929959ca3343bd522b385c98288c1a461e231d99877ac2fd61fb30b398306c173616431fe18354a766716c9056a858f4172609bd0fbe8a0cc3e7208f915e1821ec3fa60a5b06a9833ec13361f9b052287ecc16e61f551b118222c2f52093117484a0ce3c7a177d1c018c28c178d2fd38f8c8be0a6fa7087b13e9c296c174d3bd3847c8a0542f0933d392e98fb4c76a60dae96e9c210c2f0609bc92e9c7ebc2e462d5318e9c34c443a724c305d14fb4e4cc637a312a98ab4a4da720111e3088da255a73b530467880443bd617eb0ff587ecc2ce60b7304f985c2c1ae6231111b489d4e49460bb09da9c5c8c619a1fb30f55829ac53452d5391888c54c1a15255386dc8af8c16323e5298a9c7ecc163634029f29cd14c15d609eb0fd9825cc113622529929c5c8c1745225384988f14e17460d231f3c4d14e100216c90b18824c41a623a79138987ecc2f660d0b0f558266c1b0209291e6a85d3415821fa9152a85ea46d2634130fbe8337453793693860082b5417460c9b05b98d84c2fe635631b9085ec4156a0cc11e3482ae41a1a0d770b448f5824e270c01060d82c6c17461e230b2187df4682636131ab18dc8458420ba7052d821ec7cc536138f1e85a0c3d0608f90f3d87d6c2eea0c8704a64d04e18021e3d0bbe8e00c178e0a5b043d82c1c11f208e11df1c5dd412992be392f182c6c3f660d0b11888930a6bc73ce30bc94978e163236230fd982e8c2e460d231971827ac6b5a097305f9836c265c73a7918718b58a79c70bc70fe38296c1ab60aa70fd389e8a61c716c9056a822741aee0a5d1f3c87da42f5209950f8c82f445f052d639c56828f26ac70c0104c98dc84134e0b5b0b3d8f98e19f208f9046c8a2824cc7163d042185e0c137a1deb0bf587fac3f66167305b9827cc2e160d7311888be8e507a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b04b9827ac4e71356f8b1e8788c137a08431881879d45dc21f1b051e859cc2c5a0aab05464c9be180216c9056a858f43c7a27390b75827ac2bd628471770831cc12e60b730fbe82bf41696089b049585fe417463d8704978288c2eca1e6f0fac82a5416f2087b053d8296c1ab60c5b067d87fec178e0ba70f038d23c148a177d161085ad43c260be90532825844d85332f972789ce2465f0cfd06ba4f4be10020ad50b32888bc19020a810bc882144145216291d17857942dcd3a2f8b2e8a5dc40222cd69117c2b54579e27cf192787ecc3bd620411f2787c3c2dde264f067282b3a4f9f0ad50572827ba579f0801056a857943dca3ccf04c087c3c109e090f19278c61c3f6615eb13738342c16e617150494824ac628d3ccf9aa7820042c7a0b9306da82ed42c3e0d5f17278acec2cba1fdd16bb8348c5b7a0d53042a858247b75354f992787ecc3bd6364f0be782b3c7c9f31871727c59744dcd364f95278993e7b0e201118504a93e6f222c4e9927c30ac15d63d871627c8104630d344f8b1e82e4c14c61663062b85edc3cba3e8e97c7c300415aa1e3d0fa2833e411f21f390b9c881f25b1f0ad505e38d78c14b60bb31fcd4c63e15d633a7060e4fa3e4e720aeb0fd98342c16d63b8104ee822743c120c1c9647c58241949348f860082a443e220cc09447c79741251308f85c982e7414ba165d0f2e8c83c5a1e08630bfb8b51c75ce240e9687c2b546c1e310f0ef28eb9c5eed310f84ab82d9c3eee0cf71f734d83e14ae1fb705cf85b7c7dcd320f8fcb836dc3d3e08df04df8fb9a481f2f77062b8595c2f6e08770ba785e7c3dbe16bf0fef85a746b6e21f691fbc21ec2cf60a5b05ad824ec2c762577161d85ea243ef16c9189b82e0c5b021fa305e387f1c16360a5b06ad87ecc10760b3b0685895dc77020ac90fb489e025eef37b71d3b8a1044dce169d044b8217c166e318696bbc2e8c6a9a0d2c92bbc5b2463520ad494bbc2e4c3bd617eb0fd9859cc16360b9b1dc34e9de58ee0be50f0f82a7c676e0b1e963bca79c40ee2f3706cb85adc16be3ee6903bc585c106e091f1f734dede11ce1757064787a3c7dcd33b7979b8785c186e29b71adbcf2c42eb62ee7194b4a6de626e0b8316c08230c3f460bc7061382b3c11360a5b0fad825cc1076175b0f158f61c13da0b6516ab8278c3cdd2f379e4b8fb5c426e3d371a9b8217c166e3ee69e9bc359c2e2e3ee69a9bc9b9c626e1fb1049b8c61a626f3e671bab484de17061fa3058d8226c3f66097304cd827ac43ae0a3d04f68f75c506e0b37155d4a0de5b020bc70fe38309c14b60d5b0fad820ec3f4e175b1a1d8b75a7baf0d67155d4b75e1726179316ab8338c2fa61e3306a94875e7b060b929f6bc20041b22179104288259c112e34d71f3382e0c59af35270fd14d35e19ba375705c187e8c46760b1b069187ecc424d3757994b8895c5c8e2d570fad8369c18ce292096abc30042d920ad50b9d82d1c198e0d6d047682bb415ea09f1066085ea42e323858912bc5b2415aa1e3d0b718338c649623970bbe82f1c3f8e0a5b06ad820ec108e0b3b14d48ba5a472f26970fad8291c168e0cc706b68ba5c69161df1057a833b25d2f09a30bee895ea4d2f179306d38319c45153297856a89f9c3c793c97840082b84762e2a17064082a04172208970b4885b9c685217b0938bc804464613b178f1e87ec41ace0b371e588316c12b6175b052d8356c3eb60aa70fd38309c58422d8117e34e85e2ea217b0950bc200415aa163d0f1e89b9c630e0db505da85c5c126e085f12738f2c4170627e7862d85d6c72f63721052d87d6c1b66081305538309c7e4529e78f5a82c5c3c6e3ee793738c61a5dcf1f5b06138b6024dcf3b2705c94eb9e1002163d1ab3836d4176a161f056f8dd9a49cf0b930fd18b444163609290fd98277446cd376785c983374744e0aeb0fd988d9e14d6099b129d834b26acf163d05c98c29c14c6166310b3c33745f4d3e67856a878f4474e171904c488f1c199216e30671820ec3c7635e3052d87d6c2efa0ba706d38b86a5f4f1f1d0afa8e89c3fda2ba785758ce9e3f660b6a91d3c5b2415aa1e3d155385b8c19c6375b1af185ea42efa1f1904f88584c6cc20ac89553c5b2415aa23c7055a87c64428d34a7852c87964192938a78f32834543fa930a785c98f89c3ece0b570f878c61c764f0aeb04f587ecc12e6099b044d8ee1a6a4f0b1b119d87ecc1a461edd1093c29ac3e593e2793138210c508e3a269313cbb84744f1f1d10f44a89e3c7a0c5b04ad85d6c14b60d5b0fad82a9c3f4e0c2716108d71c5f8f09931cbd8364c10262f2295e3c96ec3e9133c7864a87f52478f2e471da382e24199135c790c0878f24b8f179305e387f1c14b60d5b055387e9c584227470be94eb1e3c7a083b17238296c2e86094317de4d31e10020b1b064d87ecc16e617b30bf9836042c620bb093a3c304c2d253b47860088bf45c8e29a091a3cc10475f93d47866887fe25a8f0ad50ef285fda4a8f09e305f88b91c15913147842a87f52428f0d93148185ea25c8f083b0f1d8296c3eb60ba706d38a482448f0c591f6d4f11e46d20bb09623c82a43bf53447864387d6c3cf5384798f085c6a508f163d0575827ac3f6609730ef58226c570d3b87929d82e8a570f09bd0f1182e8a470f1ea504724f61e172617e50ff287f524b0f0ba70be94e61e14720c3904aa4c61e1002163d159d85c7455760b83171d82a6413320ce70fab8223c2d1e0c4f0f2782d3c1202173d065e89ce44e0d370786398572a4e0f0a77056a82e4c3bca09ed0f8e83374131e0a5d0b2e8797461f60d5316de8266c1b361f690fd9831cc13e61ff30b658306c1536166b04788590c3ec637fb0570824c4176137fb856a8a7ec16ca090f05f88278c7ef60a5b041d82a9c48060ac894fdc5b2415aa1fc50487824c41b6209510b6683344165a0a0f04fa82a5446f60a5b049d8bf4c2f5130fb8691889ea41f70a5b1fbdc591c174e0d6d16108edee15da0d9319bdc9ef43e8d237b84d185f74160e) (ReplayFast.packedGroup 6 0x97305b985ecc18160d0b04c5820ac3cd60b6b0ef585a6c13360af30f0585e2c13d617f30b3c829e440820a9920b09258410020b9325b099d84f1c21e0104e487f241aa639872cb094e82f1c31fdd0400858f47cf20a55042a833a412da7761049e834e410c25ba0bbb0cac7c2c795761bdb082002cec308010bdb9ed862f620bb10be09800296c30a3d04f48e61cdac217b71dc0975862cd217b0b6b0c200417263e790f0082724a7420d532cb0c59642cba69a0a4b0c2004172217b0a8b0c2e9c2d4e2ebaa0b0c2e4c14a60b330459879542caa0c55051e99184c4c2163d2630826f43e0616393630589861002087106388792412ad6c61844e91e8298c308010b1e824f4b0c16461840083124a0c25861869c82c0410c21fa13dd0541862c7a1f030b1c93e82ff430cc910d08362419814fa1840091e8418e216710b0e51e8615127ba184b685872b743095504f4825b43fc6161ca9d0c20042c7a0b1b0f8d87ecc2ce61deb0bc5826f415321678a2d0c7f54f3431e6906ae566866e521e86b4d0c7b442f6149a1861987f52e3430b930ef58266c4c9e0d52bf50cc70448815ea18fd98266add43163d05c982af42d7a086306318798c2cae179f0f6f85afc137e0d3d0f9e8294cf8422f1f184f85b543cba35b70fef9b08410020c690b3495c8412361fb306c5834ac1156167906c68288416e95721b690831cc3d161ecb3a9085f143f461f1b0b3985e2c155616791d6f83632da430b8b0b8d90002ea430b4b05959a4842f461f1b0b399a882d2431f23044282a1417f20a79052c8212c16ea0b730b5583632ec43093b059d8296c1ab6174704a38c9ead443178b0555859e41b1a0a5905ba508863cd21fd4be10c5b74a9826c218f8e8d6dc3fbd742184008202c3d9621fea210c2b54156a163512bb824ec1a760b3b052d8796c1ab60aa70403827ec12260c650b498278c15897bc184f4828f2b78341810f1f9e10417060c010b64827b4bd8221670fef8b604178e1fc706138296c1ab61f5b041d82cec2eb60ac90664907063be209f1113457b062e7e6cc10fef859b45b020bc70fe38309c14b60d5b0fad820ec160e0b3b0bad85dd45b515cc198c7828f2d9831f1d32609d3062dba54c19770828f2c98308013da087ecc1b1616cb0695822ac3ed60d8d05ba830841aba1e69051085f142cf20cef1e4f830baf6830c010b648342c13963b810fd49090410760c3b052d8796c18b6093b055d8591c178e1f470bd4835b46b8e0c2f3d208bb84147a08dd052e9990419821df10f7a833b2cc8316890f9882862f4830ad50bca87d5416aa0c6f060f87f6411494241856485dc417e20cef058a85f143d960c730b8d87e8af0830c010b64878f4652e68810564833243be209f1066085a24e5014f8185fa83602ef031e3d041d878ec14b61f5b05e382e9c1b4e2c2104c98e58487031e130bbe5f6062e460d3105d8827cc3f663502aac0c342c2e161fb30b39827cc14e64981840085ec4176216311b6850606159a6e812f40c28b44e3d6e81a88082e0c2d921e3d0f2e9cc043ed268810564827c4e50317a9049d82cec2e760a5b06ad87d6c154e1fc706339920658420d930b718338c9e0168818f1e820ec3c762e47052d87d6c2dc60ce305e393c064d2e177cbb80c200413e60b1b1d0b82ec43c620c3115af82e8ae6033b81068582c2c2e161fb30639859cc13e60b1b068d829cc8a0308011d0b82ec41b020a310f9182e8aa20337ff0f2e9680447be3b81068582c2c3f660c7306c582c6c1a364000ad00c20043ed24801052a833a410aa09e91cc082c6c3e361fb30b398262c16d6178b053c834e410c2161ca400c8cfc62fe16aea800c20e4513d600185d08360280030a790bd182a143e4537ff86178dbfc47be16d504008797477023c9f0685833bc3f661ff30b65887fe178a17c50410823c26dff1f69127f85abc7302233f064d85ba416e617f305d8493fe2d920ad504628e67c5efe17a89fbfc7ecc2f652f7f8f1e827c41592083b0f1d8eb1c14b61f5b0b718338c178e177d1ae389a5a62ff0c010b6482b543c7a0a5d12df830bc544e08c51ccf89eec2f52099504f88be0c159209d1041d858ec758e0cc1052d82d6c2dc60bc70b3d85df46b8e0ab9047c496fe537e30a10fea4a6fe688208010bd98246c617e0d8106188f11c3be617f30b3982dcc2f160c9b053c85e8c10721f22985fcccfc18e617cb1a53859e42f1616730ef98e85a667f15f31d0b48cfe73020b1b0b8d87c6c11361fb30639859cc12e61eab043585e2c3c561f4d0fea824541a2a0cef052e8f27c13c60bf10617859e410b21df90b92827342ff616750fad8331c3dd923df9b6f85abc73020b1b044d87ecc12e60d0b0f158ee043e2a1fd49b6fc57e445bd26df8ef08f8ea75bf0801051085d6265bf1f1d0fef48b7e10022d5f06178967c3f6609f306c582c6c17623a17053c85e8c2d0a0ba115afc7c8c1b020d1b0639821ca5abf0db9192f87ecc1a163b81046885ec417e609730f1587f54162a3c9f06774c97e13e61ff30b4585b2c17960c2b0bd88e85c3faa08d106ac8325411e21fc493cfc27cc1636359f05d84ce7e3faa17b10f15825cc17e5359f849685e8a4b3f0d0b1b4f4e67e16760d5b04ad87f1c4f7635c71f514da7e3cba3b80934fca3045b013a9f85f88278c2f12091315e34f27e17e209e315138eb1c4f760ac8944fcd29c1b01309f985087f543cd22f1f96888ee026e3f1fa106c049c7e16322d1e9d8fc7ecc1a152b1f84de85c0c3e06161c9e8fcb74c2c792d1f98478d13c423e082906148ccba623f37610f054847e6c3e0bc90be48ccba6c3f3d2f190f8587c1abe332e990fc8104683e1f670f878f93a683f0b93199782f942fca1fe5040a8285c3c2e0c3706478787c153e1e9f05cf8a7bc159e1f65132788704649d29ef9377835943faa092b05b9857ac4e7126ef8b778b3bc49de1deb0fd982bac4e712cef85c18bb844e7124ef9877826bc2e46336e9877c2b541aaa1f45059c8c9bc163e0c9d1ab78cdbe1746)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1deb0b998880abb931fa336e4c200416360c9b0fd982dcc2f660d0b0bf993a22d39309f90b02527261b2609930f418bc8ac3937b49045b85dd4f19256c9056b97624a91156c98f1e85a446876083b061d858ec14b61e5b05ad82f1c3e8e167b044385bb419f208f904a685ff41306177cbc64d0324a9120ad716a085a44178e30c11a1d503265b0208c305e382b5c14b60b650ba399d263bae09e30b765ed2697124d4916c08230c178e0ad7052d82d942bf61dd704f1834929a9379491a1d82b842d224549b2c482b5af293083b052d82f1c5a824989056b545263c7a179304d185f742d22343b041d830ec1476163b052d8796c1ab60b5b05ed825ec150e178705638371c178e1ddb0bbd85c9c188e167b0443823343fa20cf9047c833642efa203b0f418260c15060ab104fc82c741a9a0d050f368208c175a0b5305ee52e26d102343b057085a4415ae65892ec4c2d943bae09e306928ceec1b2565899918947443f4579898f2e8e60ab3131fa31c238273293131fa3058d87ecc100217b3068588da464624e898bd893224176156899008877ac2fd61feb2d44c7ecc2ce60b7304f985c2c1ae64289840089b4c788e17b12644ce85c11a221e0aa44c300415aa163d0f1e82b343d3a663105c18290c18861f8329789a4241b321799046b87a3c1b1e09bd0bba877ac3fd67f710fd982dcc2c320b35045a895dc13e60d73049d88da414b617b105bd825442c096909860085b2415aa163d2404879c412e20c37049b87adc9ae209bd0ef29a2042c321deb05f585fac11921fb30639859cc15c22aab04f9830ac3ed60d1b0b8582e6c176272f131985a02679626cd0a404c2b543bca32972bf8895dcfee263f10bba8786412325e70abf8c24ec1676173b052d8356c3eb60aa70fe38319cb0e163f18400830042c7a7f713a9885dd43dea0ae122988217c3bbe0cc104de832843bd60beb0ff59adc43f660c7305b9827cc18561f6b068d835cc17620d8106a8979c4e5e31e31348854bc63c7a179304be82b0c2d861ec304e182edc3d3e08df045f836f410fa0ad30bef8a9e42cda0b19155582cfafee3163d26b882c6492e2095135b887a3c137a1deb13698f242d6e3163d3a9882b84ac62085f04de9f5c62f625d718ef59b5c63f6609f2a6b8c30042d920ad50ba0879c412e21de5344087d2292e30b1904f6959c2a2e309290619827a43fa97e71ab189d4c2bce3163d042f88e0479d209bcab38c5b24fe627eb1052d820ec3e760b7b0553957442f520d3b059d85cec3cb60d5b0fad87f6c3f8e0c673838961c615aa1e3d0ef299202e0e30c01056a858f43c7a179306cc85e64191e1e8f052785904456209bd0ef28b0843f861deb05f585fac132617d30fd9831cc2ce60a1304f9830ac16360d1b0b8582e6c10920cc905708aaac95620bb0bf58c5b24127616470bd4835b413e2175d2ae8833b419760d5b046352ac62d920b930f9d82a9caba217a90b9d82e8c3eb67b51063387e4c58421f2306c987a143c6209e30fea824a4162a0d0ebf98c58f43ed25d31064787a3c149e09bd0ef585fac3f661673061585c2c1736633184948c33412ba7b50ae98d94c4ea616d3184f985c2ccfc17531856a87794f081653185709a4c28a630b1f042f8777c55556931ab18858f410be09bd0ef585fac3f66167304f985c2cbac22380ab18d70c415a96631856a98e44408267510bba93d44e3a209370f478237cd8625c318ef28d6dad8630ad5119c91f44156a2577049d82cec14b60d5b058382a9c3f8e7fd0b018c27748063093105965ff463c7a2d8104a68364c132616e30b4185df28fa316c938089e1045b020bc70fe38296c1ab6083b059d82b2419924dd184f88cd02eba30cd50be95574615aa099504f892742f3a31fdd1f3c8348c1a5949d18bae85da2e3a30b1927685474616361f1b0fd9859cc2f664c50b768cb604d1014ed19a2095b42eda33b4112bb55b462f660d0b11b48c8c4788e17b10400859a412520c3106c085f04b9a336bb0b3c5b34618021e3d0b3685934169a0a0d0b0685df419820bfd0ee88df02a1a3089b1121825cc3c564220afa8c58ac19d645a0a7a8c2c6461423d86aba8c7ecce3416751aca89b14475317b5185c99cd441aa56b518b3985c2c1251735185c987ccc3faa1e6919215f546180216c9062d824ec15760cc1332085ea28aa30b930419827f2b2a36c51191887e8c16361f1b0fd9859cc2f660d0b0bc5859e414f257610f0c824644702445129d082c6c3e361fb30b3985ecc2f160aab23c85b1463e3a085ea628c5e2ce8a316792bb0829e2c8a35ea106a9511461002163d058d87c6c3f6616730bd98342c2f160aab11c08e4ec14f21f030b1c9dc44530147919c9d829e41002163d04ac87bf46a220d80b1c8c2e4c173a4d90bec8cbb84fa215d9185c987e4cf3214d9185c99ba443f260c532f489e64617260c330fd18226c7f0609730f15827acf7821fd4af48c7864d4216e91a44899a4412324611118859a4668826a90a348c7bb4178e0a5b0ba35aa461726099b06a996c44147a16eb04f5857ac18e6097305b9823ac1136092b06ae85e8c3cd23aa8a448c2e4c2fca1fe505e482c64ce221fd4af88c3634131a08613b88c28841b015711936f82002ce230d5d0515831cc11d55b1185c98354c4ed217330459879a4644217a2be88c28f4ba230add0b6e9a8429a231e3d328885e4aaa231ee904945944612c60b630b765e4461ada0a5d06765a446172630cd0f9187e4c3e6645a0a088c2e4c3bd60beb0fd9831cc619a0d1b0b9987c8a8c230d0b3d08c35743f661f6ab508cfe0c3f454a1197e08b602e4231e5b0be354846793a08aab108c330c3d2542118fd985ecc46d15c1186008332412421f48ba08c59b4169954118b368a9e2c8231e3d0f2385f1c1ada177d0b7185bb2e0230c011adb9e1045b020bc706138296c3eb6083b0bad8a682cfc35d61049451f862c7a271105c956f862ce617eab5f0c2d24623e0a3cb9f0c20042c7a0b1b0b8d87c6c11360c9b0fd9831cc2ce6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9f0b6f82afcdcf26b79053682d14163255f9a97c820fc14863d1f0517877ac2fd61feb0f4987ecc2ce60b730553827cc1416170b06b98296c18b627bb0ffb83274e3b25cf9145654be6a2f21ff73ebc933e4baf15cf98bd891564aa214cf9900887e0c3bd60beb0bf587fac3f660c730b3982dcc13e60a0b061587dac1a36170b06b982ec485122aab044e8e5e4e5e20928b5bcc2c6414da49790ffb82d14daf26578bebcc7d94baf34d7905175b5e6eaf24d79a0bc8d23aeaf30a2f044e9c5a2caf3083f064e9c562f2f30ad5054a87d641249497985a2985e4a2f341791e58585e6d452083ea0bcc316c14b60aa70f495b9e62cca6678a73cc2d2472f20ae90494599e615aa1de5057287fdc143e0d190536949e6113a0b09318c509e6135a0a231866571e63dc615d90be187ff2e8f3257739ec551e62f260bd30fcb8215ca0f158798bc98774c17a61f97283cc36dca5e2163ea03cc2b54a3721e3cafdcc30042d920ad50628859443dce1fe70af3823143eb20a951bcd5cee616327238a9dcc2b543c7a0ab5045a895dc12760b3b052d8356c10f60aa70fe3833e411f2099328b48364aa3737ab9055a895dc12760b3b0b9d8296c1ab61f5b055387f1cb3b17ab9a01c8b084dbb27bd90f1e820ec154e73d906c982cec2e761ee305718356c3eb61fc727805e2e612b6346136ec5a2e618be09df04e785a44180216c90f1e87ed410ea1f17069b8347c18be1f5f066f8790414fa09cf05b79dd64129a0b0704438321c14b60b5b0fad824ec2f760ba70b1d8269c3cf6257716108332415920d930f78858942f521e891af05d8e617be16910fe7598e6192e16910f735e8e615ae16910b9b5a8e6145e1691041f5c8e63c7a1793056185b0c3d8609c305e9836f410fa0ad30b1f9a0e4105d7839852d82e9c584168398bef8a9e42cda0b3f149e8e87280730ba70fd38319c14b60d5b0fad820ec12b6173b39ec5ef6614b6093b05e39a764e7b30c010b6483324159215f10f78889a2dbb31e3d062d85d6c14b61f5b05538309cb3b3689906c95a7663c761f5b3c4c5c7663bd617eb0fd9859cc15d6170b16415bb662c7a0c03178e5db662c7a0afd0bfc59b66649657a8a36cc327caf52089ead6cc77c413e23658a56cc33a43fa972d9a66c824a2a5b30d4b05a587ecc18e616eb36ac5b3661a8e0d6ca66cc7c543ea20bf8aa6cca80c3bd564d98fa885ec43be616730f058e5e291b30a0b06a582bac72f237f5398c5fd6614b60b5b062d859ec7a91775984ce82bdaaeb3099d0f3b59d66133a0b66a3acc267412ad7b598f1185fd41a596b5985c987e4c6575735996ed836baa6b30b1b044d87ecc12e609eb36acc28f415ba16dd1f3c555663d3a0a9d0b7b5156610020d510434836041b420948b8acd7444147a0aeb0f75827ac3f66167304b9877ac1556089b292c85e8af4b3080106a8821a41b020d0904a45496645222e40b12cc8d049f02098cbe2ccbf043f4d5c59860085b242e821f410f38825c41ae20b71055485aa43d520bb7063b85e0414820d290b948bb84147a0a5d274c90e643d3a0d570bb28775c15aa73a9268c82a543dad4399856a87a743e26089306ab835942eca1f650beb8775c15ae35c705e385f1c14b61e5b0afd8201c1a4a0835063253a66893217650fb28775c15ae62991ae382f1c14b6174704f182bb2c533749904f1992641a4a2c2113e9857eae9330ad50b9a9926613c63b7aa24cdc2641aad78998f1e8b91cd1330ae30f7193c02e13360992f8c87d22c1330ad5059a822d48dd15f19861d8796c3e8e61e9067685cdc2cea0d8d056e85b74a4214b1984cd96c42e6333983051e54c6668860ad4b18cc2d24d7c20a0b0b6e82b7479394d19856a878f42fba73a90f6b927a488321e9d06ab835942eca1f650beb8775c15ae08c50fac878942bf61dfb052d8796c178e0ba70f5d831ec2c0e16a716108226416f216b5065c85e942efa1ee305495106615aa5fe906ab99ba4116a08c50fa482b5c12ca77810beb57fa615aa17dd0624835942eca1f650beb8775c15ae1f590462878942bf61dfb052d8796c174e1ebb063d8581c2d4e2c21044c82de4132617a50b5a527a6f2d26ae9044e9bba2c3d30a5d2ee4833b42eea08b6b774c2b541aae4549046299ba69ae246e9856a82ad42c6a6868b574c2b54b052173727b482bac3dd609eb1bc887ecc2ce60973056b8342c3c160bf3046282ec42f627f690ba482d2410d22a30bfb4c355cad92177528a453da615aa0a3d2ec892da41aae4d71055a822d4c3914b69b1b4891043f665b10b1b4c266c3f362e4d0fd982dcc3dd20a0b04458e5e4125145698f7482ec2f2d3171d2c1482a742e6d496985e083602e2d337913e88545a62ffa3f5ab0b4c27ac48314169ae9482b5c16ca09650eeb85f5cd8d2343b3e34826445b020bc70be38296c3cb615fb04039e1a2f8d31edb3a348276ad8d3083b061d9d1a614b61e5b0ffd877ecf0d30c650b8983492d0d368a90f6b9cea415c2343b041d8296c178e67a934409bb44ce5157a98bba9d042cf5375a9056b926a4d102343b05709cea63f4653a9840082c6c19361fb305b985ecc1a163b50bad4cad4415c265a98f088d0ec2e6e083b1ce09bb42935335c705e385f1c14b61e5b041d857ec100e343b0570879e412f21fa50f1285f5c3bae0d150fd182c6c11360c9b0fd9825cc16e60d0b0f1585fcc3faa17b1042a87d44125168a9b0e485cdc8c527e29045b99ca4a9120ad71ae382f1c14b6083b3d1459ca6ba520ad705b28775c13c60d250efd8796c13b60c3b04c88d0eaba5335c705e385f1c14b61e5b041d857ec100e343b0f3c825e43f4a1e250beb879943bad7e298fd18200416366dc90fd987f8413c22360a314da204f453343b05709a8a63e3a5828a514c7e8c1002171b0f8d8326c18e6167305b982cac155617f306c685ec43f820b74ac14c20043f460b1b0f8d8326c3f66167305b985ecc155617f306c682634176217b10fe085e841b016bc98ff0894b29793163d05c9826f48fc2) (ReplayFast.packedGroup 6 0x89d39ea828f478d2095d056e95cd649520a72b39ac58f417260d3d0f9e8294cba6a73358508930d2a66b0aeb381a90cd63f6617b31e34574d6ec6a16432a9a8f1a4986955358bd9821cc3f660c7304f9830ac16360d1b0bd189ce43e4616690f34836c43d0a1fd4bb1ac32742c2273d4b31ac306c2c361e1b0fd9859cc12e617b30ef98242c78d27434be1ac2e4c147a095d1454530d6113a73d4ba1ac5ec4886a08690f24510d6100217b120f2835441b420d80b81ac200415d61eeb04f587ecc2ce609730bd98782c17e617b120f28354410d20d8106d087922e7ab39790b348782c2f6216730ef957756100220110ef587ecc13e60a6d20f285ec42f22166930ea527562eea0a4cb8eac255c3eca6260b0eac2004b1aa0aeb0f75827ac3f66167304b985ecc1a161deb0f0582fcc125220110536907942f6208e9061883604178244d52b189e3543ced44d5994b8d23af1ab089d04a456356d62a545524ca824a41a160b0b0b8587ecc18e6167304f98282c16360d1b05399ed5614da41e50bd89255412b637213c5c8356c113a1fa716108a9ec8aaa0d650bb2859ba8aab080105a485d241b424968a4aacd23c10020c010b1e822744e720a3d05e78e60c15ba1fd30b2e82e8c3b9e0c030f9185dd42cda3e5b051887df41b02324b0560829343cc20cc0aa2acca5c691e3cb10f3b5e1561002163d057487ba42bba09dd0fee9079413e615f30ef985fcc3f660c730b3982dcc13160c4b0fa58246c10160b4b0f058326c12920ba305788300c3e460a01041082f0412720985060285be2932b32971a478f2c43cee0a6d2d8a5fa5683ca0b491d94877ca9d2b08010fea830ac3c561fb304b985ecc17e641e50bd8823a4186270e506c05f2561002163d20f2827cc2be61fb3063985ecc1a160c8b0f55829ac10b6086b0475857a4ddb20d5d05048f96c43860d81067e87d342ea209ccad8ac5b7454b56b158fc1880443bd60beb0bf587fac3f660c730b3982dcc13e60d1b0b85835cc12520a6d05c98aaac851241e5308acc3343c621f230fc98c90adc2b0c010b6482b54163252e5052187f7c112e0b1f042f85f7c1b1e1ddf0b8f8263c166e20110ef582fac2fd61feb0fd9831cc2ce60b730679827cc14160aeb054585c2c1ae67ee50b7b87794d3ca0b6504b285dbc3bde78b93bc0829b466a242890bd895fc417e225770fa4829843d120cc10bd482b043f521ed0b4f2c29b466a242890b97952242bbd41e5853682ec2fdcb1f652b7292014b5ca08e91f4855b968dca1fdd1cbc51b9654b60c3d1cbc56b96900a16dd16c1833a47d2152e5aec2829b4c54a1fdf044b82c7c10be17df06c78777c2e3e098f059b8573c113a5764b872c200417260bc10ba8879243c1616730b1592684bea157658b1e9a59418066b650f649cc92d6cb35a505d885ec4faca0aeb1fbf93592facb0a3d0f748e33447014d65840082bac3dd61fb30b398342c3c166aa4b4b2c200418020ad50b1e82e4ca6b252d93ad287ecc13e60c2b0fb582bac176217b1051e89ce412a216dd056e859a45b7a0d5d11c0979c417460c33058585c2c15fa15e533c2831cc2ce60d1b053987c8c2e0a1e850518832143faa0d810bfc85d941582172f0bb783304118a0a950fac8278c2cc20b792f92821ec9b4b783906c95d6962f660d0b0b95879ac16d66d5904b687bac13d6167304b98782c17e60bb10bd89e96479aa23810b6e823a41862080d040e5aa9647024aa58474830c492d20948b152c20042f060c9d32528320415020b91062b96a12c94b0801216288104fe4a16810f40821c418e209492a6c8f47afe4b55c52d9257c96154e16a7052d8796c12f6177b34e451c961a460b230b9856c96aa4a1ec905e49cc96fa4a09eb04b982fccbac17d25851e82b742cd217b11e4e827caaa4b0b933d1287c3c18a616533492cf47c3bd60beb0ff587ecc18e60b7304f987dac15d60b1b068d835cc744e4d44bd12c2004d04a0aeb0b7587bac13d61fb30639859cc12e60d0b04058782c17e6092905d885ec42dba5ac4b412c20042c7a0a3d1d1385b7415ba0929068582c2c3f660c730679827cc1a960b1b068d82ec42f620ba30f919ee1473062dbd064282a64120237f50f68557161002163d04da836d43d7a161f068087c042d1a08ab055587ecc2ce61df30f7582ec42f620a3d0f74859a448015ac584749af841292176505e082bc2c58b4569051e50b1615aa163d05c982af42d7a0a630b318794c2f6e179f04df8214c14a60c2f0af29fd12c18b0cb905bc503163c621f22bfa2c27b442ce4c45051e85b7414ba75451dc09ed161a160b0b0b8587ecc18e6167304f987dac16360d1b0539935168a020d5cbaa2c31a42cd217b10ef9859cc3c160aab1cbc825242eca17ed067785a3413c6167539228364c58420ba70fd38296c1ab6174704a39b112e48b0aa70b538296c3cb616470fa39b1161ada08eca622c2bac3dd609eb0fd9859cc12e617b3068582dac3c160bf305d885ec48ab23b810f0487ba4183977858fea830cc1ab96785856a85794544d7b8585c98f47c2fd671d90b3985c2c173643858b6e82b744cf15d85a4c28573c185e0acf0be785b9c19ae080f0f67831b4aa094985856a9ba142e9e179f04df85fdc13ca4884b742c200414da6a85064082a04172208972d42df5c47a3d6a85ae4287ddc2bee0a77067b8255caa0a16f6ae42c2b5413ca44850bab820dc1b6e4884a242dc2141932088f0f2792216652e27bab842c8104da0a0be506478587c3d3e0b1f13dd8f47c12b61deb06ad9e2e46e421fb30fd3879bc18562c211ec38799454f616eeb682d94143d1e0d8f2a82c5e0cc209650593dd9a4142fbe171f194b5a4162f066105048f8237c652d6105840082e4c515a3d1f0ef582fac2fd61feb0fd9831cc2ce60b7304f987dac16360d1b0b85835cc2f622fa3149887b2418621e3106c08e85c1aba0ba30fc987c8a900b0c430fc18290c3fbe089704c782cdcbce16ff98f1e85e4c1afa0b7d04318258c1ac60a570fdb831dc169e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3d04298294ca75a59ed1d4c99c742e3a5f1d378e87a74e8da17f6af8ed3c74de3b1f652b8e53c76bd9a7d6d2b8ec7a742fed671db7f69ac742cca481d16a35ac76c83a1f6505b2825942fee0cef060f97b343f522ee10b6482b5413da47ed051e829742cd21e5d046e833742f621e3f0b9f857cc3be60bf104f1831cc2ce645ed3b1082cac15561fdf12bb85ea41b1a1e8905aa82dd43e920ac1041d8296cfaa1641da80e8ee043cd277ed0b348ce7a903b089d3a3697b32a03b0d0b0b8587ecc2ce60a733df65bfb6e98257ed39d65dfb6e7c21fa2abf6c2b543bca47edb6109afb2f7db09f306c59d142d7db32df0b649cfb65b020bc70fe38296c1ab6083b059d895dc19920ac926e89c0428bdb2d810bba91a42b3db606d3276859943eca0b6504b285fdc19de0c1f2b7682b843d3a77acab76dd3043d3a77811770828f485da3b81068587ecc4f3e6ecca176c5b243f5257f105f8933b64aee17a90f4487d22c9db436d0bfb9cdb45a8e1e9d2fb687ecc15d60a3d3dd689e7cdd415f6d8bd98eaec2ce6178b0555859e414f24b6d0fef958c4f7594b6daf8882002e6db0ae10f4e98db6d75a7530a1b6de334d8d97d6d84009a334f8da1fb30bd98246cf4da16730fe5858ac3dd61f1b0fea828f42f4609dd057487c8c1692090b04b987e2c2cf25001053c5e9b610021e0b0bc585d2416921679053c820846e3d7c6d850582bac4e916c6d85088bc7ce8db08011d5d859cc14e61e0b0bc585d2416920a790fb88dc7ac0db171d2fd6822745a8d5fada5d69ceb49f5b6bad3c205deb63eca0b650bfb901e419dd7bad8bfb96f04d75b57f112bb52eb6d84273ad844e85fdaa75b0ad50617947342fee09e520d689eec18b6095b0bad8296c1ab61f5b055387e9c184e35c70f4e961c2835b76ad0b8e93ab4118632dea756d4ee4ea6176ada4569e2b2ad5b083b1ce0878f41076163b0f1d8b91c14b60b5b0fad82e9c2cf60da71610833e411f2516904c9592b6180234a10f1e5e2b6d15a1e9d3a985a2b63d3a53b8a456d54b4a65a4f2d12bb902b616760d5b0fe38d71ade5b1ee9051e53cb66b8e0bc70fe38309c14b60d5b0fad820ec1676175b391654cb611861fdf31e68d20c2f655d2d8bd4833241592168918d0554b615aa08c31ae387f7c178e17c70fe38309c14b61e5b06ad87d6c107616bb059d85d6c4aee77cd051a87d1418de5c2d31e69c8b63d3a73d929e696f04e79a0ceeae16c30042d9217b3053987ecc2ce60aeb058d85c2c147a17a31dc0823742e461fa90b9f85ea4cc821e9d14d05df36cf9a1e9d39ec59f3619de43cd31e687a74b78253cd39e6c7994183d53cdbfd083002c79b6bc9040050f362f660a730fd9859cc2d96170b1dc0879a418d208250f4e8216415921df11740547361892089d3c6699e34bd9b2d1104945bb36f68a0928a766d8b3412520d0b0b8587ecc2ce609f30505829cce59b17b122aa90792c59b54cd051e9af8413d608e904b982fcc83c954cd857487ba4fd2944cd84d082032f19b16dd0f0497302d19b09e906749af82e19b49c9047c543363d460bacb066c2b543c7a179304d1824ec1a760b3b0b9d8296c3cb60d5b0fad8249c154e080704fd8319c5842169304f1857f419c60ac5066185f4c1106175504325653611860ad6b4a6c230c3dcd494d856a85794101d514d856a857943f9d414d866c8236471415e4d8b3692752dc9b4a4d0bc9539363c7a179304b18358c3d25464d860085b243ce20b7133a452936160e0887052d82d6c174e09a716108264c1b260c131d015513613c60924b226c7ecc3cd5444db9f094342f09b08f9065c822e440f9484d85539fd64134d504d847083302c09b0b9306a98266c17361fb30b3982c6c2fd63d90b3c6c2e4ce76a16650aea87d941aca176523468294c8b1a0c9d0b089d6349b1b17832d925d6365dc27d24aac6c2f7c11861fcea2c6c58f4113a0add051e87bacc6ea16730b9e832f42c36164317705ba361b863d42a746c78f43cfa097d042b99bd28d1b6a8d064c85d3cf6e96a8db4fa85c34193a16113cfa992341706163d2bfa9edd41a7a1e5d251459236100257f531ba9edd4147a08630b2b821dc3dbe16bf04df830bc19de0c1f0b34831a43cba09e30bd8878fc13e615f30ef987ecc18e616730bd982d2c3c160aab04a4834242fda0d810b4682b042cea0a213d06830142d5d610d8b6482b5412761ffb0bd482d5414c9760d843d859ec14b60b5b36065e83615aa08c50fac9503410f6167b28068296c16b61e133606c2e9c134e740d961082a4aa81b0c0105bc833e411720cc10f488316c14b61edaa806c78f410f60c7b052d8796c178e16272e3c85df2afeb08010b1e82e4c1a9e09010b9e832f4a4227d252d9282bac2dd60d8d0fd9831cc13360b2b06a99ad6416e979f5844785e7ca1e969f5a0fa8223c2f3e7b74a8fac249467761e92a0fac58f4aaea1f3d065e9edd29deb32311a63835442f6166f585db9cee28deb0ad50f1e85e4c1afa096306b187b4c3cae0c77051787abc15de55f90f4982314152a1f591d4d85c14be4968f58b1e82e8c18061fa2a87ac2e4c2cd2095d1f3c8354c3f660b9b04f9859cc2f620a731e345edd61726089d31ba9f49412ba57351e3458dd615d609eb0fd9825cc2f660bf31e3497582aaeb09ed044e9c9d4d2ea3c9d05755a5d6172627393e92825742dc20a4906a98366c17360c730b3987cac2ed61e9b04b5820343fc6096d050e5c9d62c7a0b930b5e8218c14c616630b2b821dc3dbe16bf04df87f7c185e0cef04619aed44e720a5d0f2e85cfc13c60a9d0f1f9e2e42cda17751a478ad24e48a4da505835aed615d6433526225ced61002163d245a8353c2e02173d065e9ccd4e36975b5867c821ec18f60a5b0f2d87bec3bf616c53cbc5c6d6113a535939ea85844c96a0aeb0f75827ac2bd61fb30b39825cc16e616f30b0d82fcc12563e79265a829a41b6247250b2185e8a996b0b930fea87ccc174564b5b6ac828f43f665d11060d8590a916b0b93331a94cd4ce6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd56bbd1c227411ed57a3862c97342cf47089d0b3b51e8e3f52633d0b3287b543eca0b6504b29e68ac7470ad50b1a82cd482d24d18b6d1c78f42f260bc705d385df42bc617d2bcd1dcea4defa6ea33d119c28c2eee1eef050f8207c182e7bbcb751c30042d920ad50ba087d043ce20d710b5482edc18ee178105208775c3dae0a9504f1834942bf61dfb052d8796c13b60c3b0b538d0ec84ba0990b851c5b242f2617dd3d119248c182a0a150b0a8347c3f3e08d3047b825bc17e209e30692857ec17f617fb052d8356c3eb61ffb0b238271c198e705d06b685bb415da6a7d0fae5248e180216c90f1e9688c3f6a1f1705b782bdc13c60bf13ede85d1c933a1f46bd11d4e742ced5a23856a9f90c3fee0bf70bb3825dc16ee09e3054a9d70c12260a130f0987c742dee4a83052d85d1c2d8e0a27053397f0c1ab61fa721e157f0e3c7a17930bee8251c3f8e0d6d0bbe8b6042bb20cf5102d971e43ffa0a330fae50f0e2f2617d326e1879743ded4dc38fe19c2f2eb870c010b6482b543c7a4f3d2d9e9d30c156a08b50b4982a9c2d4e0a5b0f2d8316c12760bc70efd85ea43bd27943308685c943fe21e5d066087bdc2d721eb904fc85df42f861e04ba61d4cf4180216c9056a92d74817a0aa70b5387a9c134e0a5b0f2d8356c16b6093b05e382e9c3bf61e07044385ea45b022c2105aa85ad42e8a0d773ec0827dcf28617250ff88797419821ef70b0697932f2870c010f1e8576413b2177d066087e243d72610cbf21c2b543c7a17932a218258c1ac617630f2b82ef418fa0aef0f5791174152a0bf106929ebf43bf60a5b0f2d830ecc9f95443ac219e10c13c67402bc21c278c3fcd5843856a9120c10ae1fe70af382fc4152a5d8321c182a9c2d4e0a5b0f2d8591c3e8e7d830fd19b7242d2e17750b76827b41ad94383a05e9f60e3e3a0c96aec1c2b543c7a091305098784c3e3a0c9725418296c107615fb0ba382a9ca0fa1725069282ad42bb20ba506c985df411920827062682d6cd9b216eca541c78f42f260bc705d3909742efa2d810be985a9c2bb20bc3067a8e50a89075403056a85e4c12261e133a0182fc48a061753055782a543e3a17df2581895dc1276493d052d82e942bf60d24a581c5f74e4fa507d061d8296c3cb616470fa387b1c1ada0aed242e85bb28a0716c9056a878f4feba7a0329de82a54a0fa0a5b049d82f1c2f52177d0f44857643e922c470b925e80e15aa1e3d04d182cd44aee093b2bf88296c2bf609270b9282ff419857403847797ef2a8070ad52ffe878bc11de25bb222e993f4cf7a0a5b32de82a9c196a1692affec5b2415aa1e3d0bc994bf42d8609c306de821f4155e445d05f882a54f5fa0a5b049d993f42f520c3b0f1d82d543d121e5b0fad984343bf60da70bec85c942d26085904ec832d418f2787d06c5821bc3f66095d17fe5ebf61346083b049382a9ce4fa6210a97ec2b54feba445d12dd993f414b60aa70b49832d4957964fd860085b2415aa0c5b049d87feca79a17a905aa87a2414ca5c11223e5bdf6180216c9056a878f42f26179d042e85e5c136e164f0faf832fc3d7e1df70fb787fbc195e09e3054a82fc415da17470fa38331c14b61e5b0fad8316c3ff60bc70b5385fec2e4a15d904ec85df419821e1306c487ae4fbb96a7d8f8e85dd42e3d727d8b6487d2415921e8911808f2c2b8fb1e3d0bc982f1c174e177d068985f4a88fb166106605e1f618020c5b067d833042d721f84a83ec20ec2bf61f4905d283492bf7b55bd33de895dc16764a112bf859ef6fce2269f31de5eef62bde166f05f8981743e3a1deea9dec7c742e5d63bdab1889a6ce0217dbd8600878f414ea0b6f05f885bb2ab7b1f1d0bb7596f62d920ad512dd91174957a0aa70f538296c1ab6093b0f7d87fec174e1e070bd48b08416aa1e890b5a83194152a0ac4a55ec5b2415aa1e930b49983343c6a1735161085ea4a6321fa70f448356c3e920c6504fd82fc4158970bd8bc98b0847a8617d2a05ec5a4c3d262c213e2c8b6029e7b097b06bd8296c16b60aa704338baeab67b0b7b0bbd8296c3cb65160a99ec7c742ded633d8fd1825743cba444cae9ec20048a7a163ca69ec227414ed753d8400858f4dc7a453d854c85a646d760c78b49ec2f44aba1493d849d82cec14b60d5b041d8256c796208c8b71ec2b54e4ba5a3d0b32877944082723d332e568f68fba5c3d0f4e9c572e47b0b9306298594c3eee1f6534ae570f6987a1f5f241e530f61802643d0460920f2c87b583d35ee8347c9079583d8f1e835f4907b603d06ce82a7cfb21603dafee82e7c157e7d90afeeddf74191e0a4f3ec85df76a7ba0be50b4f9f6428fbb0c370f5b97164ccb96bdda9ee8787c2ebe7d90a9eedc57440827add3ec85f7762d261e3505325b776180216c904f182fc43dda17470fa38231c14b61e5b06ad824ec13b60c3b065d895dc2f520ac90fa48db843c420a6104c85eb7610020b930f0b87a7c18a6165334ae82d9412ca1e6f0b779fd74163e40dd058d87c6c3f6616730bd9877ac1556329111a08360281bb535d0bd15fd7696ba3cb1203c8b604178e1fc7052d8356c10760b3b35aec95dca7994b5d8bad8bb9cf171535d85f898174163e755d0fd9822ac7c825258baaec77aca4b20cab0639823ac73020d5cb4aecf61caea20c2ab8aec8104fb221f770fb28f61c1856162b0fd9859cc2f667a6cb32ecde44147a0b932ec898134833a2768b92ec7b24179217c9202e50976178e0ba716c08a482d8bb1eed22f6883ec2e8d545d861d991763cb61f46a22ec2b54156a2577148185a4a90bb17750fae5c176122617890632581766b6e6f9ca02ecde44fa497f9d9adb82fc4df3b407916c082f1c3f8e0a5b06ad820ec16762577056452e762f1244211d4f54e76180216c90f1e836643f320ae7054785c3c1a1e09e305f882c942bf61dfb24cec296c3cb6093b061d933b2833b1fb30b998e102bd3b163d05c982af42d7a086306318298c2cc61e630f298254c2cae17b7043b85d3c2f3e1edf0b5f826fc1a7a) (ReplayFast.packedGroup 6 0x1e3d05a68353415ea0cf50506858344781658b844d8bd845a85798b860082c1c110e0a5b05ad8316c2c760cc9056485d8463416e8b8b9182e8c16361fb30f55829ac7cf2174d04ee82cc43e59728b8bd9877acc5172011384550a2e17260aeb04f587ecc12e6099b044d8fbf2c917171d25715122e17263243112187eccd7663c82b845ceba4c5c5508bb78583574147a08eb063985baade177a1113b453c2e15ca15e5066755c2e14aa165516de9e8447cf15b0b852a824a2d6170c1b058d8590c3f45530b8b6485e4cc416179d042e82d7c2d7e1faf293985d943ede4e0b21f99ee1417be165d051f8278c2eea0a9d06c98cdec11d94e0bb4b982e4c2e16088b0b3982dcc14e61f9b1e348354c16464db2b105c58f4172663f3055e834f43e7a0853052985abcbd3a4ff3068585c2c3f66167304f9829cc78d249812eb09ef4cdd994ff3b73996fcc3f660c1b0b218584497e55bf38bd98f1a497e727392d8a99e34dd9963f3ab799f64287e72d110fd182c6c3e360c9b0fd9859cc16e617b30f0585fcc94e569f391f29cea293e70b930575827ac3f66097304cd8226cd7660d52a779c217c2c225eb2ab79c58f4b9e60b3d045e92bcc2c2255c4a579d0bcc3dd616730b0d8590a85e7164320d98306ab9e7163d05c99ee14b2e60d0b058585c2c3f660c730b39827cc14160d4b057582c6c1a360a73051e8f1a49b660bb13de9975841806173304968f96cdd9a2dbd0f9187df415fa1fd3064294ecc2e5e08af0f9782a74f6aa66d8acb9d79ccd2e70b933739828f415ba0d53172687ba4e0e55e73b9399b9ce15d61eeb04f587ecc2ce609730bd98782c17e64a739e349bacae4e7095d2299549ce172657331e3485ecc14e61fb30b39830ac15d6170b05cd828f4a0e60d530aee9c1cecf1a0928a839c2e4c12ba5170a039c20042c7a09810b9e832f4e7660b450b219accc2c221ec92a925aece3c8a0b230bd15cece168a1fa2a9d9c25146fe963b3bcc4828f2876708010b1e826d41b6a0a8ca6d9deacc3baa7eb2aad9c59745a0565b384618263a8b6751f50f4982a9c14b60c5b0ffd82f1cc95a0864a0d9c7eccdab17eb3a9ac82e8abd6755c5042f5bace10025d6120f285ec4954a0928a359c2b74ddb17ab3b119952cab56708010b1e82a643d32090105a298b34cf1a092906859af4c3f6648d8aa59c2d14174564b38400858f4153216990407835143f7170b3b3999c764ce661deb0bf587ecc2ce60a0b0b85939e2ae670b4528e959cce1b720d45100898b8ab6670d4529195acce12520b4533c65ccce1002163d04da836d42d197d33840085b041b8209cca699c2cec7d460d5b0fe38b5028a675b1504945e4ceae227232ac99c21ec12b61fc716a08be3aa2673c4711b487ba4cfc17e339123834541a960b4b0fd9831cc1a16160b0515824a495b20b48a519c2a74652d72338636948ce148652e2b119c2c6c3e36089b0fd9859cc12e60d0b0f05827ac9cf20a3cbc19c23e4c95a0cf8b419c296c178e35c6b819c5b043da150338400858f415020b910bc8826f4bae20db0bbe9c33143f8957d38fd9859cc3dd66d58bde9c27cc15d662c4b5e9c342c3f660cf304f982bac2f620a3d0f688597473054dd38ef585fac3f66167304f9830ac2e1641e50fea85ba4125151d3b9ea93b32c3a70c9d3dc25074e14da66d2bf69ceba4f4d95ed38fd9859cc2f661deb05559fb8acda70b191ec398b8c84220c2ab569cb5045b82348eb969d8f34fdc552d38600878f4c4267f13058f831b4fca617d9045c832e4167209af0f229d54c9aa61f77068c9c44c10f60c7b0b3d8296c3cb60b5b062d82f1c3bf609a7066085df43efa1ed93df187ecc18563d870bb29254c3cdd4d5392bb9e54aeaa70c010f1e82e9c58fa1fa6bca9cb0843d3a386129f15254e58421ee30549836943fe20b24bf29c2b543c7a1793047c821ec18f60a7b0b3d8296c3cb60d5b05ad8316c3df61ffb05e382e9c3bf616670f03858ec134e6d93058c82d14bf262c213a898284c3c2617d30bbe9b68cfa255f938f3795e4c3eee1e9d29e655e4e193a16110bb28f61c1856162b0f1587ecc2ce609730bd98782c17e672ccb6c9c2b542c320ab50b1a82cd44aee1f7705a2832742c2276930f3782b142eca1fa51ec3830244e52162abb49c78f42f266c930fac9d24c14261e130be985df4db460bc31cb085c9416da1632b649c24bca926749384f19d832a9271e3d0bc98284c3c2617d30bbe9b68cdd1a1f1f06689363445417f13a90987ddc1a327113043d859ec14b60b5b05d38269c58420a9d1cb08364c5d360ce32e3e5f44e3d2a16d90492826942d697513856a85e4cec1a0ae30be985d542d6a0a2504325c44e19f22fbb047c98f8c10b209af045c832e43cde1e4513e085d947b0e092f0515831cc169617f8a909c95dcf02562138600878f412760b3b052d8356c10f6095b0fe39e13419f178138f1e9cf8c18b6095b0bad8296c1ab61f5b043d82a9c3f4e0c27047c832e42efa099d1cb05ef8e2c7a1deb109088304137973e384ce94f8eef0253ccb1f1c78f419f208f91ea485b6419723dc0baf1c2e9cb8fa740cb2f1c200415aa1f450462826bc125e17b120f282d4414620d80bf71d896410015ee3a5ae8d23c7a92484d043d8ba6c14b60a130f099b68c84b94ae390209f642e5c70bed04c654b8e1b7262e385c99d4f42e3a57630f1482f943c2e0c370f878323c3c3e0a9f0f4f82e7c18a61653391e9a5742cca0b650f379fe743e3a0b1eabb1d74f4408247a32ee49e58ab6c73ca105fd5ad8e3c7a09a3061d858ec4b7677810f2d82d6c3c261f470693990443bfa0cc2a2b1cbb84e0c57963b9d497b342dba7162a4b1c7c742e3d71638400858f417261fa3058d85c6c3e360c9b112187ecc18e6167305b9879ac16d61deb05798206c2f1617f304b6907942f620833047487b442f821fc104fe8ac7c18f1686384988c8c483c9706385168c61aa0c76e4d2f265818e132e4063849890792ff4717f1069257e8e180233010b6453e8e113a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16730ef582aac560209bcbb1dcdaf41089563b8400858f417267b5b0ef195f6c11020b910428858041b925fdb36ed858f42cba443b0bd18240cfd41443b8b1e82c6c2e361f1b0fd9831cc2ce61deb059582aacd2355fdbbbed9166c44861fa2bbedc79d4b31157db84009036c3f62087105388359c2eae08370f1b85adc1b6e1fb7058c9c76adbb775db32ed85e8aebb7163d388d82e4acbb70b1b0fd9877ac133609bd05f18354ae3b71fa3056a82e4c1636171b0f8d8226c3f660c730b39825cc13361ecb0f05878ac13d6611b3b0d828f43bca0d3306a99a96c3faa17c50f4e8575c17e209e312dd9117415923c9f05709cf8419ad40dbbec882e4c3c32210304999a842eeb7163d05b5877ac42820a1cbdadc2004f5361fd322cd87ec410e20c710538859c41ace1757041b878dc2d6e0db70fdb87804eb361fa3058d85c6c3e361fb30639859cc13960b6b0f658206c3c16178b26cd9a96c94b60c1cb52dc30cc17254a5b856a858f417260a5d0419820f42f8a761b0aeb877943d3a0bf104f193e6c1b1a16750f7e87bb42cf21747066b8296c793e093b12bb53e6e15c240793ecd9d884143a25770f868f27ca3d609fd066b82f5c17720aa4becdc971c6b8e1e11066b5366e2cba559abacdc9aec1555559b8b1e9e66c3f45459b858c9066af3370b1b0b8d87ecc18e61deb05959da6c1379419baec89fa6e3f460c9b05b985fcc8fd5769b8b1e824f416ea1df505465ea6e17261fa3058d85c6c11361fb30639825cc1a160b6b0ef58266c10b6086b0475827ac1aa65f1b3f8d9026c147a0d5d06e492c628137091906ae5fc6e13920d5caf8dc2004b6360c710b389cdac183a0b930b999546ab6376d1b0400858f41722085104e6879d4137a16233a8d5b46e46224b19051e5d46ee6d6551b84ea82b741965451b84f5825cc17e647eab48dc26f416ea421ab88dc24cc120647e0b08dc2e4c147a083306998354adc3723471a2382532ec3708010438831c41a920956bd0dc24ec16764d33052d8356cb266162eb10ddd92c5f75421b858182a32f8370c8b0af48f9e2d83709dd0af45306e3fa617d2ba0dc27c42eba60cab20dc230c1299441b84e788da4c5c5581b9fc085b22d03715d7068a9b4aae03726bb0f055406e3dba233ab00ddd32c1251401bbe998e85affd717090618857a2dfd7080106c282e1417420938b3f5d1334100147eb840082e442f220db0b5f5c2e4c102a1fd72cf554fae18020ac9150c820ec2c7608f5052d82d6cabd70c5b0443833042c1a0d4cacf5d4b4c159d69eb85168c23a93d70c011010878f2a3d71e9d04f192e74bdd57eeb91b494b8abdd76b6305645bbae3faa0b150b8a824a44ed215e8a375c2e4c18b2576b1c5387be418aa53b306a958bae18da7f4aa175c5d5c3d1e174f38755b3ae2d920ad50bc9824ec174e75d10bd45e3ae2d92093b0ffd994ac2f5170eb858c829b4c1d73a993171503ae2bf617fb052d87d6c2c8e0cc7362255dae3f2a1fd9128851dae113a536abdb5c5fac2ce6170b05cd9b5aae6d75c6b05c954dae40221f65385987fac58c23ae8b6b5c2e4c870a71d8bab5c77543eca1ecf0567830bc101e17cf0ae7831b4acd6742ab0b5d6c546c05416b8bc18210c2cba4bc923f08fc0c8995566b86368290c159e0c2f040785f3cc3a54a6b863682444b665526b856a836cc14260992be35c5bd440b55c6b977087e8c147a0b1b056e8df32c8d756ab06c9511ae1002163d06da85ed4113a0a6d3d55541ae46ce0b92b035d2aac18920d19054e9eaac168a0ad521d5859943eca176506b287b3c1ade09ef2f7198eae118a63f2a1d5d2bcc14224db336d5dcf549b572401049487ecc16166bd304f987fcc14160aeb063982ec42e9227390f7985cc4190a7e3305785daae84ba56ab867194e2acd570a11316651aae12660ba2bd55d6c54574e16dd399552aae19ee099d31b654aae15aa170d052187b3c2bca0b193255922ac168a40aab255c5c74193a0cf73c5699e144f7548ab85709cccc115657d30555502ae9de678ad067b57cae75060aeb0b7587ecc18e60b6b0435827342da255b312009ccae3c12081ca995c30ac12561fb305b9857acdab16d2b862c837129a571f951c535d4ae17261e551e66594ae3d121fa4a295c2d9412ca6f7cac95c300419923ea90fb08596cc2570b0d0f2d8341afc5717dd0ef882bd41592083b061d8296c3cb616470fa387b1c1ada1f5d0676548ae1ada16ecb115c227ca8560c9ebe15c7e8cb31236fd058d530ae5a22288eba15c2274fd95542b85669158ac8570c0d37e5510ae178e1e7b3015560ae1726276906a9824cc2c4629dab015c30043c7a08f920a6833e2df970ad52831979343e6a0c35049a82c1c2e0e0887052d8796c16b60bc705d38799c2cce09a72ae587774939555cbace585e4acb970cf304f99112af39768632f665672e2fa60ce326e15272e3c7a0c1304d98324c11462f22bf65d3b2c5dc26b5931d953b2ed3e656cabb65da534192d56cb86249b32acd973b290f8d51b2e15d63b1f373956b2e15d61eeb04f587ecc2ce6097306858586c11364072b665d552c99971ec933c65d32e3dd2444aaa65c24a43c62444aa265c2b74147978cb84ce9fd72b1970c01062d833ec1982173905225832e1592545d06765fd2e58827932afa5c59cc104a0c2505659e12aae971e3d0bc985b0c3d8609c3043e9292a96970c010f1e8316c15b60bc72925833042efa1e830b4183382aa970b93284587e4c3f46171b044d8326c7f060c7304b982dcc15e609eb0bf99bcb48895764b843d859ec14b60b5b062d824ec2c766b5ca525c58fca8220b3ea925c30043c7a0c5b05e38789c1982177d16a08343415720d82a225d412c1001784b8f3283312b0970b1b044d87ecc12e66168a825c36c4e0660bb0a025c7b04178217b0afc5c20ecd06656aca7c5c34c46e45778b8b6e857a2af1708871e0c96e2a8f171f1d38ac5ee2e17066e14adc5d6b6415916b8badf08804297170a730bf598a2aa71716e3192558e2e1802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd650bb282f5c2bae5ee3046285b5c19a20c05057e82d62b52f701b1770828f43cba165d280d9325cd92e584b0fd15b25ebe0e7516a64bc200415aa163d06249fb2c3c02761b0aea85d941aca0a9d0aeb82f5cbdc608c50b6b87e8c55c20cd10b8d9f0ac18e61efd0f4582d62962f0801270b831c42ce21f372f8382a74aa2e089d3a8bde2b412ad5517bc568255c2eea634704a695ea413ea0cb7139c8337415d633a7040e5785e2c7a0a030ff15385edace742b28738b104fb22171d250b82b84c30d4a17a37399b9cf15a1ef704bb9829c2eea094d320b821ecf0724816b20bc78f419f208f9066c8260c68254817843d859ec14b60b5b05e38269cffa15fe78600824343c1a27c11c01833e42f86087b063d8296c3cb60c5b05438236c130e16270660833343ffa1dd1041685db4114145e78600878f43ec2168305865279e3c7a6ee7052d820ec10f6592b04c1823e2ddcf0c5b05e3980ac69023ea8b373d3e2c777946e784008b4443f4673a9058d85c6c19361fb3063982dcc18960b4b0bf99239c16a209c106d8834c412621ef9396c5239e55323cd519a15439ecece7d910b8e9359c15aa0977046297c1cc14e52a6b3b3dcea415c24366bdb3c2c1c190e0a5b0fad8316c178e1e7b17c750d9eaab278ad31a394a9adacf79a726b3c5a44f15975678b1e82c6c542268f5057e8f96ab2cf1e31114e5a59eaf520b073b6895e2aa2cf0b9306989b99ca4ce1f9337455b99e3ea2095d06d89b5c442856667b3a3825744dcd7a678b7487f52b4cf08012025823c294cf52670f649899aa4cf224324935899e2c7a0c69058a859a4bf4e1fb306858332c3d56099b10a185d34481629bd057e823f478a675a71f6085c6abf4f08010b1e823cc13e616cb1866836c42f620c030b188a9541a2209c11f2d82e6c11fa5f4aaed3c7aac2e9a29bca6d3c7be4edb175a784129e12c184965a78f2a9bb628b4f63ab056a5e69ebe0e0a9d245382c6c11360c9b0fd9825cc16e617b3068587aac14d609eb0bf985d34854e6aa6ad53c2274a6b16aa7b1a394a9c99964532a953c7bdcaf5209f6a153cb50cf14e1ef70bba98d1c19ba641b04fa900c4f3a178a7a6658f1a480c60928a453dd49c2baa4d2727935829e160e0c87052d87d6c18b6442aa793c2e4c3dee6b2731a395ea413ee0c3324935ac9e15aa1f15058a825dc16ee08c50fac8278cbdc675b4a693c2274a4e57527856a9589c196a1f4504629449c113a530aa493d6dec1a460ba2a893c7bdc1aee6e272bd48c94c13ed6e27844382d6c134e646aab13d5d1c3dee4a330bba9289cf30e09f6a513c30043c7a179304d1828b419ba6bc70f648f14c3f6608f304f9859a42f620db10418834c42c620d77068882b0419821739047c8bb6c10f62e9b052d82acc19061f270b515af1e958e092904989551c10020b930479833cc13e60d4b19219112c1b6241e50fc982d44d1ea0ba33745834447cb60a2306bb85a84edb20af90f7c8dc7414961777063982154151615e8a563c2e4c1a16170b0f8587ecc2ce609730679827cc1a9632430bf58792c3f2668f505d19ba2c7cb60a2306bb87be4edb209771d119e86c10623b32aba3d332cdc8d67478575827ac3f660973068582fcc1252093118a558d1e160e0887052d82d6c174e09a71610991aaaa8f1fb30f55829ac174621430ba68788c3fa60b2d1f2d827d43efa324b320d5b91e10020c01044e949cc1aca46cb051e9b5644e725b153f599422c15ba1fb304949a3d414461fd304f982c2c2e163e5b0639859cc3efa1f2b0bb58346c3d360a7304b588b6c64961f230ff18f1a412da0bb10418828c41b02080d05608287419820c0925a58296c10f608f9045c8238417de5e4d0bf75e61eaf520b0704438296c16b609a73b555861ef3964ef50fd15fa1e10020acd22b18e60419a27c2b058d837043f662a98ad43c2e4c17ca17e50ff2820543c2e1fd70f878323c2c3e1e9f06cf82e7c17920c530b29827b416320a6d3d8399c1c15c26f073f83dab4cbe0f4a331a475bc1e163e1f1d37bd85e0cd2496707a9fd96c1c163d7b078af282b52b60f08c3298382274f15a1f76a983de2b4153a1f7728839afac2dde0d65058487f541856162b0fd9859cc2f661e0b1e3482d22a20f0ad5065a87d14118a700704d7824bc9ff67c07052e87f542eca1e6f04f18364ce48a17750f8f8334445417c078b1e9db647cb6212106018780c3f660d8504f98232c18e6087337fd5c01e1a960b4b0fd9831cc2f6615f337fdcf1a4cbc54ffb8615828ac3c561fb30639825cc1696089b0fd19db64424153fb8b8687c74def63d1f0bc1877ac17d61feb0fd9831cc16e609f30fb582bac16360d1b06b98e89cc79a4d44bf7dc2c6482d650332b7d82724dad556fb840082b5417260d5d0fc99b5ac3f6208710638859c41ace1757041b878dc2d6e0db70fdb8335c2bca70fb3c5687a7415c252e4b87dc255cec360d6504a487f8c111a0a1cb7bdd6cec2cca1dd505ea87b542baa7e9b29bd56dee17260d5d06a997a843ed5537b840097cec3f6208710638829c42ce20d670bab820dc3c6e16b706db87edc3c020b0104e487f24ecf609570b0887e8ccd960948bb3dc3124a0f60db904b282d9417ae15d704f687e8c3e3616730555829743d3a09e305f89ad8cec42257728f587d2415c21e8906c6859d4dbb9507b8b1e8335ca3760ae10fd182c6c2e361f1b044d8326c3f660c730b39825cc16e616f304e582bcc3d961dcb0555827ac2fe6098d06c6828f42f620bb10f66878b4f17616fd395d546eef15a1e9d1ae38a89c178e1fc7052d8356c10760b3b12bb8f27ca79a15d70f3282f5ae577163d0bd882ec4131a0d8d0f6885cc417da1efd1360820943e0a2386bc5ddc4ec3f460a3d058d87c6c3f6616733bad82aace5c55f3bab9d87e8c16365ed30f8d55cee3f460b1b0fd985eccc7995b3b85c982e741726493b0bf287f94142e1fd7058c82d143faa0c2b0b1587ecc2ce617b30ef582aace5a5493b85a2958eae277163d057587bac3f66) (ReplayFast.packedGroup 6 0xd4b058d85fe4180a0ba3057c87be416a20a230525888346e3a0c73049887fbc1516085504449b06a88df0801293387b243e2a1f513733858c4f75e67af0fd9823cc13e617b1068882704180967af8f5585d34a0d57baf86a582d2c3f660c730b8d8f14aa75f163d049e8300cd1ea3aa12ed35b6be18020ad50657823149a6660a7130d8253416c226c324a75c6be159a5e80a8d7c2b541a7e76cf051f9dabc195e08c53e975dabe2c7a0cd12c9b859743cba62af067e8f96cd1ea3aa12ac758abe2c7a7677285787ecc18961eab2ac787be43e9a3e5b04e682bf418d63d4705b985d2aa15f08010b1e823cc13e60d4b0fd582c6c1b6209cd347a82a843e9a3e5b068885eac15fa2f5b05b98252c3df17d2f86579829cc716462f05c6833d415ea442f0fd7924bc10065c36a497c30043c7a09a3192d8e00c2efa08f90be3835843cb61f870453943328c5f0ad504a6828342c1a65d713e082ad4902e0cf8a117d68dcd86d7c2f86458262cab1e2ffd2cb3857a43e120938a217c3004468e2833043d82a8c14b60c5b0bc39073c19817fcf860082b5413da6ccf069f9db3c147e44d716888b104195e7ed7046287ebcc14e234731c5821ec2cf60a5b05ad8316c2f0e0bc704d39fb3c171a0af5192d83304154641cf845882eb2fd9f0ad5370d9ff44156a6ee6bb67c2b54134617752bd4859b42e0e1e5b04c387d1c2e4e0bcd102d8308c118a544eb667c28b45882542b30c383374147e1775246799b9cda9d48cf8400858f45a221fa3058d85c6c3f660c730f55829ac3bd60b4b04758206c2e9a48e73dac8370416a209c104de91544f3420c04b6a7c2b54195e4f8b305387ebc129a23472ca7d279c156a4816a4a7c7ebc2e4631d2a8a7c7ecc1a16288ea0a7c7ecc9ba61f6b06199e6829c9f1fb30b3982dcc13e6170b06b9944cab49f536b3f655a93e17260d530f9997d42a49f0a733f695893e14b61f3aa127c2d14eb1d7c4f856a87d64152a1e25103d833e2a89f6f8f305395ea2889f1f3f0b36824fab09f658b139c9213e15d61eeb0fd9859cc1a16161b203957e3e118a60a6b7c7d829c3c9a0a0d0b0689f0470060cf90be1831ec86ee1e5b0ee88236c130e0c2d05b682282db1f73b938bb5363e1706606abac7c29b4a4e5558f85c98342c1336085b13b4824a4cb4e0d52b8c7c787cb50d518f9c4182e4ac31f5e0f0570937dc166e0b1905369ea3c189227bb2afb8a89af51f163d0b7b9d0ac170652e50b8e9169c9b660c031f2d87df415fa52d932475523e1aca5278b247c200415aa4ccb293991b2ceb4a176506b296c544e72616b051e87ecc2ede1def2845824a415ba09f304f187f4c1616170b0bd89079418e6167304a88346c14e61f230b8283214146253b306c085cbc15821f59054a95034be4a600f043d5783e16320a6d3afb82cdc801e0b833c5685bdc9996089d22d396a9c113a5273236585d941aca0a3d0bb7877bc730668f504f198f8c909a1fd31f2d821ec3efa600f852d9d78a801f742b27fb85bdabfef2577205694ee29fef0c010b6495564544e78ad1ae382f1c3f8e0a5b06ad820ec1676257717bf974b2bbef0c8d2a825b7de193a45f6a6fbc31b4ebef1f1d22fb557de2e3a555922fbdbdec1706178304218f47c3bd60beb0bf587ecc18e61673050587dac2ed61e9b0b8582e6cfdf57af78b86829b4e2ed6af78444824a295ef0c01056a878f42efa1e83047c87de4118a1f2105ec5d3de3c7a0a0d0b0685df4d1ee2b6105e35a3de18021e3d047a87dd4478160f78f1e85df417b260c4afbbc2c1c190e0a5b0fad8316c178e1e7b3c195edde3c7a179305e38789c174e177d3cbb85f4a86ef0c01043d879ec14b61f5b062d8321c1982160d0f265e5de141a08a3065c8344c1b057177846182c64962e0acd3c6b85c749ace44d52d3b5d9de2f6209f30af987ecc18e64536ad3bc30042f2609ed044e8255cd3d609f7251998d1cdd6e65b7359b833e411f267b704bb980ac19b227c1285b82f1c2f8e1fc70b068358414b61e5b06ad902daaf6f0ab305d659ede19a244d70600964dc1aee54b717c783304178e0827057a87c8414b60b5b0ba38351cf22165b7860082b54141a5ab7320d8338c17660af506c983304134e0ab91c4d5bade15aa1f450462835dc12ee0cd12c9b9135ab56f0c010bc982834c8360af5066082ae411f2087b174d8296c10262586aa5bc78f42e7208b1047c8bb6cd66e0c83174d5c2de145a3ee6a85bc22e419723802a05bc2a9c3f0e0ca70b4387e9c119a2c2104c982c4c156616b305d65acde3c7a087b0b3d8296c16b60bc704d385df42dc6425ca69bca0cc468e0cf5240b594de7e3632dca29bc7aac10d63120ac9bc59742c7a0b932d1b8f96c19fa5fd70fd987aac13361f4d06a9827341646086b196082e8ab46f0b93347a82c6c3f66099b042d8354c2caa46b2ae1bc5974d86f0b932feb87ecc13160c4b0fa58266c10b616f906a982c8c15ba165537f585f8c19655fd7840082e4c11e609f30fd582c6c3cba0ba31cc182c8c1aa63dfd2b858b6f41b36401b3b80878c418e60d1105458bc6acbaf0c010f1e9475c19f208f9066c8b4844f8151d7843d8c96c14b66ee6bf6bc20043f460b1b0b8d8326cdb921fb3063982dcc18961f4b0f55821ac2fe616f90fa69f4cc1b020a310f50836c4130a08d12d855135efd0e73a8bc6bd6a5cc4ae52570b2e8200418020ad505c985e4cc7660aeb0fd985ecc3cd60b6b04cd825b41aa655590f199e62485164d6706bb928ccc68e1f451a479b95c1b020ac1066085ce411f2087b0b3d8296c16b6615785d38269c2fa60ce3212e5b95e18020ca1066082bd4c83609f5040e87fb419121de31fdd85ddaa4af46cb30b55895e10020871063887804d92e0a9d3acb828f42cba4f9705c982b741aa6099b0fd98282c1a920d650bb282f5cbdc615d6a7cbc2b543e8a08c504eb85b5c19a2163d05c989ce415ba3dfd06a98266c3f660d2b0fd588cbc13997597856a858f42dd61eeb0639859cc3d160b4b0f05835242baa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9d724068a06142e1fd70b0f8367c159e0d453e9f8f61bd9031deb0bf587ecc2ce60d4b06158592c173646eaf240fa2041a2e1637056f87b3c13de0a6d05089523bd1030b450536b0205210217b7061782844ae659081a9398335d4103717f3b0d702062dce47eb040b828443be60b0913947bc0640829d010f678203c2dce0cd70567830bc153aa701c38083465360187018536a2c04168aeb014d80d91fc3cedeb0186249349b56030be10ba89d9db16031dd5323f879dc113a7ecb05c198d1dfa0252570ee77f406af520bcf6e80d1b2c4e719d018b1e82e4c1a8af101055e85af412a60c570bdb829b54a030a9d648097a74170677ad323f85fdc1422089d2b99724061a32647f0bfb7c40614da52ff3cff82c6410027fff5000b18043d020a9d67009c06cc8fe497f04ab73806170620110ef587ecc14164fad04ab82274ec35c60184009d9fc1002c801068087c04165e0a9d52008297ca9120cf70508a30042dd61eeb04f5831cc2ce6097305798782c17e617b12c9f87b43180327390f2f859b4d27e0b832d5387e8b480316c9223f833ddb002b801844e985abb0030aeb0fd98797488d62400e400de9fc2d925559223fb8003a00356893075640065556733ef000daffcfbfda001850b87f5c2c3e5cbebfffc7d9412ca0b65299f97cfcae7e5bff0fbb93bfc3cdd5bffa5ff9affe1706733ea5ffd8ffce7ff7d9129ffdedac402163ff8b8e93eb4fbff6347399f8804455561deb0bf587facb51252a6bcffc200413021f6705ab87c3c163276ff0fb282d9414ee090f277fc2674e37d76ffb57f83124113a4b7ea37fc2e4c3f261e5519e35abfe2d920a7704ce911faa5ff08010b1e94dfc15321e990f8782c64e1fe0a7704ce9c6fc121e0d1527d682e0c4d8170ff8fb282844c9660d8b05c585e2c3f660c730b398266c16961f1b29d98f51cd49e0ba2a5bfc2844b565737f9b5d821e2a6ff64bf363f831241a32457f050b87f5c2c3e3d8718089ca2a8aff0801373f87a04e2fe497f850898982e2ff0a0b0f0587ecc2ce61deb2f3fc7c6c7b216e7f8400919fcecff0a8105c885e446bf1467fad3f9e9fe8ed6742aad3fc20041a021f01044e82844cd5664d93119936aca9656c7fa95f9e1fc19ee099d323fc5b2488ff73ed27d65e1fe957e56bf2adf901fc12ae475938df966fa80ff7bbf2aac9defc16ce71bf0bf35defe462253bf162088da456a17bbf868a83164db7e231122df94efe40221feb05b9835cc46d23350b6dfc200417221f9105fc556fe1a9646bf05a5516fe588223692bd1566fe1002087105389a06ae37f407925ae8b604178e1fc7052d8356c10760b3b3a3c55afe2d961ecb235fc7ecc18e61deb0b8d8f642957f170b35c58b442a57f0a170feb8587c16325cbf9ec3830ac3f661deb10089074ac97f0bd50fb28259416ca533f2b9f97cfcb67e60bf8b7787ddcf1961e6eaf9fd9d6416ce08173fae85f9aae7f09570aeb82f5c8eb27f5cad9fdccfc402217b919a85ccfe58827eeaa99fc33dc1ade78cb04f75f4fe1856162b0fd9859cc3bd620112927594fe169a0d4d0fba9d3dab27f086916c85a4fe153a634719a45c4fe15aa0db90af28230cd03e66df1020829b41002543f0640828a418ae0b1905a291fac17e6097304f582a749d5a0b6731a395ea44e72591eaa1fc58f4168a5a87058c98f7c157a16bd0bdb834f43e7a5e9d0b218306c2c361e1b0fd9859cc12e617b30685877cc121678ad0bfb8227494e563df8400858f4153a41df38bb836d42f6a1637068087c04167a08bd3c569687c113a5aa726c787e8a83bf0b573c5698d1cb43e57a9044e9613c3f1d66df856a9617c2c8a08b5046287d1440820a6d058c858f4172648df2d439b57c883e58df31af8267498be709eac6fc5c74113a6c5ea46fc200417260b910bc887e4414520c5704f38779c1b6209f30af987ecc18e61f4b04cd82d2c6b063991040258d7e2c7a0b932d439f17cdabf0abd0b5e8318c14c616630f3185edc1a7a1f3d04298294c3c7e53ad0b5797a042c860cd135858286c2c361fb30639859cc3d560b2b0435877cc3e9a09cd200d835d2f8bf441f262f9b17efce2709ea62fc20042c7a0c492b0f9287c1b6a7176ac2fd1c7c2f5a0b45054e99a7cad3e0c49068c88104873e0a29054b822741726165d228d828f415ba0d5304cd87ecc13e647eaa1cfc20042c7a5a87044e9587c813e717706da85ed42c6e0d010f8082cf4117a0a5f26c79287cc2d66b59220f927cc468e0baeab4fdb87ce13d669f8b1e82e4c157a0a630b318794c12a60c570bdb834f43e7a1e3f3a4f9387c2fed749f868c947342c860c1b0fd98342c113a78cd14475c27e16ce15f70fbb9687a813f1793043d859ec5d366b37052d82d6c10266156a38fd2c7c3c520a1705a29c63a963f5e1f102082c64a23e491f05a29d47cb23e5e81328f5d47e3f1e5e8105c75947e14be0a970f9b9385ab23f1e5f0f4b9c5da923f1fad0436830faa23f173f0f1f87eb4168a5e80af0fc2a74ec3d6e1f84ce9387ebfee7e70bb0fd8d1cc715561f85ab82e3c10da5acb30b55687e19ee0a773d7b5287e1002163d3d7b826d4176a17b50b1b834043e020a5f067b821b4be55441f85978279c141e7af6b40fc5b242f260d9d0bce87e7410ba0c5d06cb85adc189e0a9f05af85afc19521f530b6982a74e7dd4befb90885df2e7df5f6f0efb8346414da65ef069f9d7bced9e0a3ebaf7c2d14113a5256b2f7c28b4fede69ef2cf7c2d14cedd69ef856a828fc168a4ccb33a385dd4db5e76ef0fd787d14f5dd76ef8b9182e8c5a861fdd28b35ebbe2e0a7b6704a6827d491de1fb306a582c6c924e089505d19a3d414463e5b3b6c82be46e3a1fef06b29d59a91df0d0b0f55829ac1252174d30185fdbe168a742aafb7c312416320b45053691dbcff9d676fb29b8f0ea8edf0ad50b1e82e4ca35e0a2d066e9c6bc147e177536d79459c3f5e1f453db38253413ea446f0fc98225412ba53af1f2d82bf4ecde1fb30f55829ac7cf2174d20185d9be19e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a70f3d895dc58420cc93a0d8264c1b2617a9067187a2410321fe90be98d78415660bd90462823e42d6a09b905028311333c30acd78f08317d63c25e8104af7c786bbee7e28d8f0c5b242f261691320d8230c160e0887052d82d6c1276178705d3858ec134e25771610833241592099306c9827c419c617a90be987fa4183257b6cd70c227415edeae18400858f4172617b304cd9563c1aa6752b1f2d9f25419fa0c3155808360379c3653738317738615fa0c24ce70edd8415c294e1057bb33056c82d7a10b488317b29c30b9306249693ce856fec129399332c8d964db305c18317c3daa15d50bb283594147a1733054e82dbc14ba785504f18b6f411da165f0fa389ce43cb6095f0b83979336ec30ad57bd0836e42bcab641062f8230d26c20c49293985d94153a0b6f052e8253413c61707322e823b326c3d9213bac82534160e0887052d82d6c1276178705d3858ec134e25771610833241592099306048778d52c2165d3cc4828f4b9820aeb3226825b352c3165f0b64acc8413e2095f0bd4859b43fd20c190f56705863c7a179304b18358df581de61860085b2416820da9042b8795c192e76cb493083124a4e646cb0bb283594153a409f31a397ee4182e2fbb05f3b2a842d2e76ef2bd48265b24c3176704cea0984fb21c2618b369a4fb04c3dfa10b2e9027c15aa0b9338d79e624ed5e0a3d0af397ee485160aeb046282f9c3f6608f917dd8272c2e561e6b05b58266c10b617d9060b825b41aa61e650bf1831542d4a1fed2359832241019dfa18b4b98d1caf52b32104cb73e8615aa08c518a17de872f4253ff6bd0ed9054f4197a1cf60aad054f431ee705178273c105e0ad70fe7a5d03374316c90bc983054142a16150f0a8245c146e0d1f04cf87e7d0b42ccc10b677f686402226d30ef585face3b233510fd9859cc619a0cf304f982bac2e160b9b3e1a9806b0b430ad506dc857956c82171f0461a3a84691e16910f888316c11ee0a5b2939857ec2eca0d65054e825bc3dde09e32a26927ac3c2645b2c750e2a8418920a9d292baaa84110e0b5b04d3b6a8412de1765212776a8615aa09e31b4897ddb5543dd01236c72a862cba4e0ac550c23dc133a92a13ec874a862cda653ec950d4cad6e42d4a10b2e9c6bcf312a521051e9dabc85160d2f1dde836bccbae8d2111a37528618020ad5044facc848db20c9f05838221c190e7b6762909e62c2cda53eb052d82d6c3eb60daf0f9082fc418b6163b0f3d8330412de0cc9047c83624118a1eef2695834bb6e430ad50f1e82ad4116a9321599091b64160e088706438296c16b61f5b05e38269c3cf670ccd990c3374ccce0a3cc990c5974e35e79893b57a9484147a0d2f21459829c1b5e2347269ba348610f6f521855187ce414b60cfb0fc27948610460d04d290d67bc193dc52186439e62c3eb61e7b0fbc7648615eeeec0cc90c300415aa1e3d046083664173217990fcc82b9c11ae0a8f0b278253c3e9e1f810fdea4f05a7820db95b208363d9f82167704f28230c133a1f79174d821ec18f60a7b0b3d879ec14b61e5b06ad82d6c3eb6093b048382e9c3bb6177b060385c9c3c0e163b04d38321c4aee2c21066482b241b2609ed2995a4085c8430ad504d18951c13e21f6d067182d34129a6ceb22f385ad42cda0b950fe88208c45619021856a828d4118a1f450b078783c4a8e09f106879e3ac9a56170ee7e0c2b542f260c493a15949cc8d964ccb05c1857941aca0a3d0fbc85c3c153a087b174d8296c1426398305d39306ba78373ff060764f0615c283c10607b7904ea7983c1856a82e4c1b72b64106c785a442cee742b293991b2c9b664ccb05c1859943daa15d50bb283594147a173306879e15414ba2dbd054e8278c2f1e177504f6903ace48a3b612a26607062e6ebec0ff60d874d3d81bec18bef820fdcd819ec18b869bdebdd831ff706ab82fdc3bee8e40fb60c28bc105e0ad70fe7a3d03cd830bdf746069b06197e558d340f87f3bf5830ad50ef2a530599820a2f5b20820fc133a08c30f499117525830aa706d38296c3eb60c5b049d878ec15920cc90600907042d91ccc1da60b53031983170d05219bdeb698326d355a075306f6d66732ca60c2b8531820db92d9998b8c107e0b8304ce957e33183b641351c7a30610028e4147a0834043e021ecf06a2ae90410becb410570bbd0419ee4db30fb299aacdb55ef41856a87794133a35b6c7a0f5d042e1a7b8537bd75d06168a9741856ab8d05968215cf2d2785bdc3bcaab4105c1955649f59ab419d4c9d4f396830ad57780859943dca1de50572a4603c6830ad50570a15042b9eed413a159922cb8621e76f6a0c2e0dca820c49266591b2cae661665054e96353ca830ad50f3b95d64b8618541b17188044b49e1f83062182e0c3bd617eb38ec87ecc2ce60c2b0b8595564f7165dd50b32941cc979230ccef20c80443bd617eb0ff59393ce3b18e4186dc82d15ac81b6418b86917dbac830ad50af2a190411865f07752061906c31e085f5d20e6904eb3643b2cd20c2e0ca555ea418b869c4fb548308010b1e8260419320a990b4c8339c16ae1f57044785a3c189e1e4f05a785cf4197a0b456620e41042e3ae8410407a110415c262e33dc5958c49a798441a69e82b543bca1f1d78808263bd0830db90f8e82274131e0a7724a6996cc9acd9041d6c08203de7020ae1056a85794168a535953c0a5e0414ee484f36ac87eccd61655250fd165e064f761e9d151369e063d927d250f75859cc2c367d910b2185c34f7161e9d33c6829dbe7030ad50af2bb604168abd81053b94d643f46fd8185c19e2b37b0353590b08936343f45ed81b89f8263b5b030db906a2829b563020a774cc08599412ca0b6505878243cf196098f0f089c8cb3303737f119c8290c131e099d78c0d58c5de01b181862487d9496fd9181e940857dc3cee0b7716a385ddc3eee0957067b82d9c1a8a0a6d1bc8b400520020a3d3ec887e0c40221deb0bf5bb2043f66167318669044419e609f30b8582e6cf86a54cae940c2e4d4502) (ReplayFast.packedGroup 6 0xaa710b8e9ef4c3f661deb3399b5e856c8281c104ceae1c5dd81aa71c538b29c62ccac530c538f14c43daad270d938d893cd279d271860085b2560e21e7104b8835c416e21ea905db85e0414820d29723882b5cce661f6505b28cd44dd45e47186dca21c5b0e20d5727d1ae1c68d965b14ec38c312411921f493d1c95414c7458871841d9a0ccd101b0718b6485e4dc762179d042e832fd67621fcf4fd8b7ec759a21df6cfd8c78f4e856176506b282e0caa0a1f6f0ff782f7d4d8209e31a478316c2eb60a5b0fad85d1c154e0c27047687a4c19ea4380d9d8d9ccc3eca3351229578ec63c7a1793765885b0c1386cdb104179c8cdba2254792971736c615aa0db95f5882fdce856176506b282e0caa0a4e8d04778207d2e220acd36e4af38546220aaf046282a543eb2310105bd8296c18b616dd1a47a9ac37d630ad50b6ea2ac4155e08c55158823bc3cca081f6668a5c442d22a6b18b868230dba62371d2ee4821bc3c62165d5558d0794dae27c2ec558d4ea4e7520b832a8293a34e35ea310d158c2b54152a09e305f887d642e4a5b6318807b2c789628cb106dc9863b1963756b6668ad2c62b9e16f7297182e0cf7164face258c5c3531620db92971bc2c53a0198b1bd7bbbc04ac621e773a15bc2c6170661d4d858c300415aa1e3d04608366417321f99046b82a3c2c9e094f4c9085c75ce62dd1178f08303c1b1e15e54d9879cc62f1ec5310b32aef442eeaeb310607a6cc7b7a267a2f598c2b543eca096505b2859dcf446170f068782fc43e32175d1d4f8278c81d60b24ee98c78f42f260ac306de82b4c2fbe574b3431a4004170673b8f298c57954a637af730c7714c7c262171d0f4e98b3411ee0af70efb829dc2fee1ff70bb38355c2cee0bf77460784c63c7a17935018859f43cfa097d056185b0c13861dd305e98215c176e1e4f046f826fc1b7a0ad3056abd344105e15e5421898b34193a742b0fee85f7c170673b9056685974db92bce15188a7445b622e2517f4882abd89220bb10bd882314103e08310f188254410de29dd1a478dc7308630bf7666885f7c118616915818a9a4536a261872ee495d2b60630855052a8207cc436086ed018c300415aa1e3d65e8832641b320b9905738235c151e1e8f0b2785d3d3242f4d1060785794113a16776de8aef4799a20d8eede8c5b241186169111fb87de397a38ed1048b828dc111e091f068f85e7c3f3e9ba1056abd3443fba16cf0af28227411eef5d1666885c7beba308c30b48ba745c4a29b512ee49861ce752448b236c834bc777a60a6f4e8c2b5417260c33534885975e22208550b74829543f660daf0f55829ac3e8a7b670ba69cd648db20a230f9663b4618021e3d596887ad43f6a0875063a829d43e2e0d370b4787d7c3dbe09df5568c21043c8217bd053eb704365a3a4d10bcb826dc189e0b5f0b5f87afdb3220ad50efb87795e9a2acd1c668b3346aa0a478ac668f934417bdf4d185c999ccdba22414f0ef579346ec72a6c0d268c2b559b22aa416cc8a43442e2e09370b6fa444419eee8c10f8e87795e302085ec868c2e4df8a2e2514da889104c30e5dc90fd99f644de1622432dbdbaa442e561e6b05b585e8c1762096d0f8e8588c126608e90618ae64336a30b932a82bc544176208e90f74824c418628d5111218c90cb6f61fb30b95879ac16d6558f0406825b59aa346ab0b0e6354610020b9336e48e85cd1ea0d8105d1a724410e61e730499831cc12e61f2b0bb5835ac101a7ba0f8a8c20042c7a0b9304f9857cc17e6ea910fd9831cc12e60acd6e88956ccdb92bce1518885ecc19160ccb04cd9563c10161ecb0be5878ac1aa63e5b237f82bf419fa08fd3b3b85d441b0208f13ff59df4bc4a30b930b6a87954c8a2f110fe28c20042c7a0b930fc9830cd4d22165d0419bc4449ba608550b74833a413d20a550fd999ccd492241e50bd98312c19961e6b05b58246c2d3615f305f985fcc3df20cc504b6831cc12e60b733a1085dcc10160b4b04f58326c19e20a3d0fd182e8cd1ea5df705c19785c7cb61f230b0e82bf419fa76d90ffa836042c420951237a9a2057b229d9106ab9e8e46875bd918bb3998e4bf719d91cb889b59cb1aaa700e6c8c218c2cae08772f4e82e0db322e59196a385fdc652e4fad1e589ee2b7323080d0b0e76646113a62ccccc8c2b543cae0c770ffb824fc3e7e0a2f0ef2b05843e3a083f351c8230cd2cdfe9184f9857cc17e61fb30639825cc3bd608eb04f599ccc1abaeae105669c2db4d230b930fc9830cde2221fd50fd98246d2521ea9185c9857cc17e60c7304b9823ac3c567784c948c78ac12e60bf3044d82ec4d1ea0ba304989031339230b9306a98266c3f6609f305d8878c4a31e0ba2ca48c5cf4197acc40d248d3c2c15a9c4918b04bd445a1221fb306858322c131609cb04cd9bbac3c62582b05d17424610020b9304f98282c17623a170f24878c4186268f505d182714a31e0d810499821cc6e0e0ca4cb88c2b542b9e15e5730871c4615aa1dcf045baec462bca7176ed88db72579c2a3110b2e83254179617cb0fd9831cc4ed216eb757068c462c7a335106689a3d463867676ee88c36e5a0019d1185c9bc4449d2a1fb30f2a89f33ea230b930615858ac3c561fb30b39825cc1396099b0f058226c1aa61e4904e282e8c12662c8ef888c27cc18567a6705d86444782220a6d058cba30382230ad50b8ea384419ee0c9d042f85794544e348f7520638463e3a085f0b48ba903ac230b374b08c7c751981e6118bef9863c2b9dc6118600878f43d6a1fb5043a831d414ea1f170f1b834dc1a3e1f5f066f8277c10821e410bde829f41632dc10de08c7c756c81dc11ce7085c7520220db90f8e8317da002165f48008257c2cdad01105c1880444da60a4d0ef582c1c3f660a5b04f985e1c17620831213c740465882441ac808c2b54139e9ae106248279533c2165f0f8e85b2415aa1793062f85a44c83608c3058385c1c3e0e088706439a2e414b61e5b06ad82d6c3eb61ec5049d85eec19f60ba706dd8781c2c76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d30ae9831dc18fa0cd37e94828bd5552caa937fc6aaa7a552caa985c19d0acbb9261874cc874aa6180216c9056a8268c2fba1e93055385a9c134e0da7052d8796c16b61f5b062d82a1c2f0e0ac706e387c9c3e8e167b0443878ed99a2083f639482b34db925dc95e70823343e7ea3110f578231411f23a9b12be85c142c1a08b906b085d843d460a1f058e82eb417ba548f0bf4833243fedc729849f82b542eea0b4d320d93444889ee329045a823147d521eaf0ffb95604e0e5e3298600833e411f21f2128267f4a6e46667336e8894b8d2002083f0bf5824fc170655f90f9f859ccd2ce170b383987fdb0a5316c90bc9a572417520c15050a858543c2a0a3705478347c133ebe297094d9ccc3bd617eb0fd9859ccda61be298b67a168599a2ce28f714c21edea422832e714c5c7c1186d6290b489de8bac5377a3040082e4d3852c629b6e4b70a4176217b11d0b8234412520b0b0b85831cc2ce6176b0539825ac1b02096d0bd0836843fbacd5116de770a6a29e09f2ce14c300415aa1e3d044f85dd5db928fc90516aff25a0520d2f26998b9acc14e261b320d82d84bfce49e71c0182ad413064817047c740a6ab0253a9049487d442f6209f30fd98f14b7f930ad5046287d141a5e0daf29d48c94b1f930ad5064f91b642cda0b070b838221c190e0a5b0f2d82d6c3eb60bc706dd8269c3cf6daa17ee4823e4116a0cb529f58264c1b2616e3257b7f72615aa1e3d3cc582ad49391edc9856a9cea4c30e0d2f064f823142cda544ecae4c5b242f26d8c90bce8217418ba09b70b2787d7c197e0b2959649c8ccce66dd11480082f7c3bd617eb19a8828fc1a7e1fb30b39832bc2eea166d59d8827cc2e1617b1049482544916a17cd0efb87a1c130e0d87052d8796c1ab60c5b05e385c1c19b66808d964c7f3d79925dc92a82a33443bee9fb1044e9474b79930a3f5c649541417be8cd1389f85dd4691e0a91062d8296c2fb617470676823b413c60808dc64dd0adbf61d8c98600878f56c9208c106cc82e642f321f99046b8253c3f021fbd4c9082b541346d1490607bf524159a6dc978f09772579c2a31105c18583c118a0b79043d831ec2cf60a5b0f2d82d6c174e1ddb0bbd85c9c134e2c2106c98338c104622b10f02826543fa1fd498bc7822742ceebbd176a4c2b54118616910bbab6f443ef21719043d859ec3cf62e9b052d82d6c3eb6093b0483858ec190e581b066495ea48bce094ce8a4dc8ccce66dd1106c785fac66a2178f0b398583c2eea170b7598824a4e66a54890b3b6d9278c22a24906dc9c8ccce66dd112971bf68466a20b832c3c82275e492b4b12eeabbc03e4936ea3045b87b5c9f460b652a4468926180216c95dc4879c412e20d7105b882edc2f020a41056ba21c508920c490fa482324c13255053d1c611262c7a0d573a1599e3417065505049485cdc1a16170b0fd9859cc15d617eb5c00b1c442eea4fa32a4789ce4fd66424f051e85f5c156e0c030bb28e60c137a464d0fe987df42e8e0a5b3dbb6ee2787120c493a1599e34170655050494a5c441a1698b10fd993a3415d6b800e1c4fb6254a621e776668ad2c4ac628700f6c4c78f42f260ac30b618270c1b7a0ad3041782fdd0b12ccd14b886162615aa170d0b488230d25120acd36e49772579c2a311055782315bd121e5d04948342cd7a61fb304f98e85bbd1308010f2e824a41a160b0b0b8587ecc18e6167304f985dac14e6096b05d88e85c1b02096d0bd0836841462086f0fee8b6f46e3a2ebd0b0e64a26db1e61872ba568a263d6a1717049b87a3c123e0b5f046f85b7d2222e8c10f6785c75f1121f1d042f8227419eec4898b868d6dde201f889856a87794113a0cf6cc44c7da43d92f7090f5a85c5c126e1e8f048f82d7c11be16df4888ba3043d9e171d6538b2f443eca096505b294cfcd8a1f709860085b25f812094106a082d0413520da9042b8795dd612ca7149847ac262e3a7bd30fd9877acce66b641054e8325b2613cbd10f6aa242599a20c97748487b9d200267336e8894b8c16ca1f6504cb8cd442d2e0b830ff39e10c2ece15e70bba82fc4c8560a5d362e7a4262d221767044eae1c31213ccd1064baf8243dce90016e8894b8d821309970b4b82e0d84c1be0986dc8230cc68e409f450482b34db925dc9056aaf3842cbaa3110af397ee4118a1e650b6e823e4182e0b3905f3878c555618a098b4b85dd4af52094d04cb9818c13ea09f30fd9923bbf8131e3d0bc9bfbc41afa0b7d04b18358c2ec61ed304e98574c18eec4096538aa0238813171d3de987ecc3bd667335b2082a74107da8098600befc4145e9001391999ccdba2252e30f9f820fc3bd63351049f82e0cabf2166d0fd9833cc13e64e4d0bd882a9c134e1ed1052d82d6c158255eafdf8c36e42d920ad565e8a17c56be2083f046193934154e16a706d38296c3cb61f5b049d877ec3c7617a97af887fdc2eca0aef0b4a9fe8bebe3445d161d6d7c62e1a45f72a82bc784193a68634cc8617c6dff20b8304619cea4e856083f3ec887abc3feef1e10588822444f76445d049f97e8d64e20c5aff78c5b242f26b0b16308b59c417520c15050a858543c2a0a3704cfa6e842e3aca7105c9b0bc42d9e90013399b7444a5c61f830ef582fac66a21fb306399972c1a366114e178c36e599a2171f046182b5597a21ed5044e823dc2d22df7105669b724bb92bce15290a8c441a5e08c5305398e2c8c5e0cf505c6a43c43dde1e6504b782fc4f89d90f1a85b823e410f6325b052d8784c3ff60864efb8c227c2eea09ed5f38825bc3cca1eef70b88297536e20a5b043d82c1c5f7646d906d79dbbcfb019b71860082b5418b61ffb0b2382f1c1ada9971069794ea5dae208b53065877c419820d89045c87e93dae3f971236c85c1c190e1e5b0fad836ec3e8e1e7b06769f1ac3be260f6fcb8ddbbc17460a2339ac665c615aa1e3d04628b9acc14e50b70bbe825342d060864f0b8c2b5456526747069797e3c8db1be7184f182fc41a4a15fb0bfd8296c3eb616470663948abace3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d9048fb0f63b7b399590f5a85c5c126e1e8f048f82d7c2dbed3d9e088ac76327b3089d6eec82d153241c3d985a2a6e8307b3163d047eb73837bb31f6755207776773b20d9104b382c5c1b2e0a57044b82d1532b2c5d90b73bcb65d481c5d986dca6565e5b2cb40dcece07641b720d456308ac765ef4209570fb2a820363b399590b8b858dc126e0b5f0b6fba30303b399597b6c87ad42e2e1637049b82d7c2dbe8e410f677db66168ac611496cbeb641ace1ee73d83bcb65bcc1fad9856aa6565a5b28ad90fd885adc3f6ebb10c56cecb65b241f2d98570ac7a365b39de958f474b6619aef6c0c96cc325c166e81c0d16cc5c3585b320410f8eb936569b297590f3b87b3c101e0cd70b7382b3dfd81b4d9864c8323c3d1ee758f26cc3515d1b20c99047385d5c191e1e8f2d27859dbd1b39959606c87ad41a2e17170b1b824dc2c3e0b5f0b6fae90381b308010b1ea656519820a990b4c87d9c19ce0b570fab87c3c2d1ed7598627aeda32eb30db953ac79d66168ab640d3acf8d6576b20c9d0bb3b356376b3163d4cacaf5643d6a1ebd068b85c5c2c6e093705af85b7d2221e359850b830dc3c3e0a9f05a296a1b7ab3080176ac832055ab1ed59d520ab566168a45f6e6acc2b5532b20c9d05b387fdc15ee0a77067b87ddc1aae1df70af282d14c31d99598f1e85e4c2cfa1e7d04be82b0c2d861ec304e18774c17a61f97042b836dc176e1e4f0f4f8237c117e09bf06de821f42ea60ad3053682d141632fa596d2c6196694d66df6fd2ce47a41486bc10ed2cc5f7c2c7a0b93482c83124e8560b837b3489b4c99963c690b7082f849d1a17b30439829cc6a020acd0fd9831cc2ce6bce10fd582c6c1516170b06d582e6c3e9a752b347a8f96c19fa09cd0b2e826c41aa66973056e859242bd19059856a82fdc3bca099d7b3482b846a32082f0461a9c649d1a0acd5e7082cfc10020b934ecc85ecc10e60a730fd9831cc2ce608f30fd582a2c2e160dab05cd87d34fa660d11055085a843cba165d04948354d606215dd0af467667d332080104f9857cc3f660c73064587aac10d61f4d3e9983604154216a16e14956cd606215e8f4ccc58f521320ba3347a8f96c15fa08fd7a4c87ecc3fe616cb0f2e9699c2d920ad504f69dabcb86e0aaf04378eef47146371d5158895dc103e08ef0f3283094122a0a5d714c85ea4fc561f5506589632c4d7a0a5b0aed87f43c5330c0104f88be0c1592095104e8820ec1b620a5b04188316c19f6763afa4cc2e4c1a16172b0f3582dac123667eb04b69dabcb86e086f1dde87c8c6e3a173304998207c3cba6af70b0e6426610020b1b0b8d87ecc18e60d0b064587aac10d61f4d3e9983604154216a106d8823441252b0313bc569c6658822ee1040082b5448821fb306858322c3d56e91905669c18c64621fa3226b87d342e36089b0557831cc12e608c50435878ad456208ef3f6b821bc6e3a081f0f329f4cc1b020aa10644836c4ddd608d15818824a3d233574b0b1f828b48dce2a7933738c95473699119de0cad8643f6216b76f0cb7fa42c22e418ef0cc2b541b720a110f088255c166e1de577806d8662d920ad5410c828443c2223690539835cc2ce60b730ff5ac8643d520d572aac87794cb51b21985c9979fc12a616bf0fef8b51d4a018219eff485845b031bc198600878f43f6a0875063a829d43c6e0d370f0f87d7c3dbeaad0f20cf60643f6208290b5b85eddfcd20956ec0cd8f342f660d730fd982dcc16361feb700c821dd15d19019afc58d0ebc033d1e90b5f97a74185e17f716a3bf603bfd3f7e973f4821dc3dbe1fdf7520830bbefd31fb10f1b82cddd4820cd6f3f4c30043c7acbe90fda821d418ea0a75069b8787c3ebeaad0e5f4c5b2415aae5e90f54830dc2e6e0ad72ca6857953bd20d5704ce9a20468759de986249332c78d217b3053987ecc2ce60aeb0b85914cbcbd3c5e9054fb0da38bd30ad54cf485794e27e0bdf5298667a615aa1fcf7b608573dde021de5108d6c7a64082e1e8e8f4cf47d23d31f1d4f60787a61002f2e9064082a041b22096704738585c162e0d970fcb8315c14ae47eb04f985fcc3f660b730ef58326d15d20897056a89c5c2dce15e53f839c4fb15d33d1f0fd17cba62c7a0b936fb482af42d7a086304a98595c2f6e08770ba785e7c3dbe16bf04df87cf410a60a532f4e82e0d91d20a430fefb63a41892099d72c8763a62fee4ccb0fb2822749d99c8e9861782b542bcaff690bfbb03a43fbe5f07389f703a6193a46cb25f97fda618921e9d72c877da61002163d6db48260419320a990b4c8339c16ae1f570f878223c2d1e0c4f0f27aeda6169e9490edb4f55a417ca1e170feb830dc191e161f0f0f82a7c3d3e0b9f41b4b0da6e31e0acec1b4dc8ccce660b1f0ef587ecc18563d870b3287d9412ca0b65305f755a61002f6690f4087ec41ace1757041b878dc2d6e0db70fdba79a412aefe6906dc82b543bca81690b8e8267519820b36c0b4f1225ac21fe69856a8335c13caa530cf34c2b5418928e6972988335b1cd3717f38ea7d9a615aa98895144b11a5c8d2ca693d838303cce6617eb0b39877942e1670730b3b729a78c220ad50af282b543bcafc690ffb828bc99966b5125c57f1a798d20bf704179d0acacd6dd112c3c731a7c2520ad70f3b945342d9e089d7460791a6f60ee1290f73711a6180216c948d48350416820c5105288794413520da9042b8795c188280690b8e82a75bd520c96c034fcea5c2521ee776d485a442ece4ccb04948342c3f660aeb73d4ae0042d2de7a98bbaa1ea44e720996c3d4c59b4113a7eb3051e8288c11ba0a5d06d6966842f99f3a9c1d487b9ce466dd112971a400582120c96c1d4c36e5bb52ccd13b65776a6c68eada976d4f3344192dada9840082e4c2e1a409f6f30b96a58c521696f2d4c2b543c7a57a90bba8265cc836d0290af3823159f4208f904c185df42f8e2d8f3095646a73d52171d4c90b18453742dea9054ea0703bd5372335b2067aa63c7a17934294835f416fa096306b182d8c3da6) (ReplayFast.packedGroup 5 0xcf79060790bac40221feb05b9835cc14da236958f473de61b72de790b869ec1c15aaeb790b078231532b20a6d58f4a648415c2171d5ebc7ade614da99210b8eacde500721676d9bcc312532b2dbd176a487da42f1e5e813b57930ab7af30d79043d831ec14f6167b0f3d8296c3cb60d5b05ad87d6c1276090705d38776c2ef60c070b938781c2c7609a70643aa0e411862c210b3b8ce6c1b26257705648332532b2581b7210779e61b1e0c6d5e087b9e732b2170d7520bbc031cf38a79633ca99e4192e083f05efb98434cf30c6d7edc719e62e3ea2790636a196374f30d45753cb29e4112dea79d93c82cdd94f30c6d4b08629e618be0c6d63086c9e7c4f24a6b0b8fa09e3c4f38279513cc5c7c18daadb8c13cc29b538f20c97041fbd1e338f37233746c83234c5d5cc798fb387c3d5481f479ccacbc1e368f316c94cac836e560f21fb10b548259c3eae0c37049b87adc14daa8395edc85915e0f391196db46c1e7bf720be50b0b820dc111e091f0b4f829b55072adb8efdce6565d4829bb905c1829b52f72084f06afa47a43bbd97b9ccac82d1563d2e3595eeca4ee4112e1f1d5dac66ee732b20b450536ac7a44082e3595eecb8ee52773dbd9488c78ee732b20d97044b93eb545b1fdb98f8eab5637b7316c94cac87aa520320ad6d6dcc5b2415aa179305d483054142a16150f0a8245c146e0d1f0fcf822a411ee1de561ec85c75c3720b8305a2a46e4c1d616cec8dcc230c92c5e1b9856aa656539720acd05a2a6e843e3a171f6c1cb0ae41a5edd110b6782314c14eaab931158b1045a2245634cac9fb5c1b5e462f067ab8ae3557399595e70a94848c5e0cf5515c836bdc573ee2911a368ae62cba422ee15cd7a057972dd110b676f2e61b7276af226b672e6113ef4b90b8f82d143e3a9ba0fa5cc5c35087216cf0b4882d15b6d29ba1589cbd4e58e720ad54cac827b42eea8fc95f3899d1c19ba526704b79dbbc112a0daf29d79ed9c3e8a3e5b04a6827d491de1fb304f987fcc2d960b1b2d33a0f643ccaf970e39cc2b5532b20d2f04629829c733ed2a1064f8986c106265cb0fd98342c3d560a6b24778874c1252174d1a8a8288c1a46162d39ac8222410aa7c1afa9ce65642eea8fc905168b1050a720cdd2467614e615aa9959069793e2ccdce60a706d782534468e5fe72ca76c4e732b21ec9561c87ecc2f660c4b0f55829ac3bd6174d531c85dd51f920cdd3ce89233c13ea0d2f33739829c1299a639860082b5532b2177547e4828b584720d2f04629829c733e094d130d82d84106226c31a8a836bb84731f150b1e83374f6b251673dd79369c1379ac39ccac82c6c3f46177547e4827b57ce20cdd04b78257494cd843986dc835153071b8399a8cb6da3b0730ae16db4660e7b6d226d330756a0e61892803906a2a40e4151e091f53ec640e6f4fe1eb50f478227563b18039ccacb1f65afb21eb50b8b824dc3d1e091f05af85b7da7b21eceebece4f64151e089d61ec69f66113a9ba0e3ece8b64193a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1e3d4cac823159f4208f904c1ae8141619ae05856a878f532b2516705f387d1411f253af0f9c8f96c161a1f7d5d02d2fbc1a0dda05ccacb0983340b0c495c027a81774f28e78d502e8814162e168f0f0f85d7c3dbe0b450536b1843440b163d05c9a6565280a0abd0b5e8218c3ca60c5705a282c6414dab1e90570a4463280bf3f905a2829b41632fcf96c02a8013700b089d6eec760161002163d4cac82604153216990fb382d5c3eae1f0f0427b5d63400bb1e90570abfe41a2e16370b0f8357d50720cf6d7fce6fe5eff2204143fc7dfe732b20a5705b38225d63d2ea41050885b9b0ff3bbf905cfbd1e377f3acf90fdba6be337f31fb104b3830dc3d6ea83906ab7cfe787f209670fab824dc3d6e0c77457c70fe615aa1e3d0bc98779563f2096306b18274c14ae1fb705a782e7c2dbe0abf05a282c6414dab1e960b082b842e3a445d767c828bd1cf208c349609393363f30b4560fc8213c16320a6d663c707e7d5f2bef91020bdbe37df3b2f9058c829b563d21e110570bb9e410bdf6f98536a6be414520b1958f482b85dcf2ba79044b85b9d85f2b640cd7cc2c65b9f1eaf986ce8365c16be8af985a282c6579f1b2f9ccac8345c2c6e161f06afa0be385f3171d5a3c60be722221ecefe7cc31b545b1bcf98536b73e7b6d20ae17a3c7b3e614dab838d67ce656414dac6116db4aa0e415c21ff75b0c793e618021e3d0460832641b320b990bcc8239c15ce1757046b8323c3d1e164f0fa787e043f7a) (ReplayFast.packedGroup 3 0xd6706738785c2e2e0b970b2b8795c18821f2905a282c6414dab1e90570b4a14192ec2d9119cba813a50b170d4d0285d9c15aa1de504cebb3e43dce694d428285a5d79c209ed056a878f532b26881204fb1c14ed5e15e70462b3e8411f288850bbe8200c3e725c3705f3622163c7a17934cac82f1c2f8e1fc7052d8796c1ab60aa70fdd82bec3f4e2c2106c98264c19c61e830be9949ac15661eb30622826e38e0b0ad50f1e8268d32b22d11226b8b1042bce7ed70462b3e8417ce08f917dd87ce42efa0bc70be387f1c14b61e5b06ad82dec164e0aa70fed87e9c10922c2106648364c166a0ce372906141732b20acd6d028265c13da0cdd0bba98d1c813e641b50828579d5c0a2c4124676841615aa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa8f048f85a7c2f3eadb8ecc2ec61417ca1617041b8223c2d3e179f541c6c617830a0a4f0ba782d141632e4f8e0c2c30042d92aa0504a082d041b220c510528859441b52) (ReplayFast.packedGroup 0 0xb190536b6615630a0be50b0b820dc111e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 18 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 65, 84, 87, 93, 97, 106, 108, 113, 120, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 27 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h27, h65, h84, h87, h93, h97, h106, h108, h113, h120, h128, h144, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b13 b32 b42 b43 b46 b48 b53 b54 b56 b60 b64 b72 b106 b124
