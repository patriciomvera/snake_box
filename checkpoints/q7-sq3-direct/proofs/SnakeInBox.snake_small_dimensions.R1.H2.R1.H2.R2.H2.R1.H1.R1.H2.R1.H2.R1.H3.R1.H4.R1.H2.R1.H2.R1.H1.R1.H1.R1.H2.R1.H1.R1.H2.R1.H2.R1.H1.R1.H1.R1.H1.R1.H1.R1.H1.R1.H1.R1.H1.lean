import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 4496334851)) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 1171471)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 113811198697607) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (leaf 29138736029701))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (.fork (leaf 48932092846103) (leaf 48929945329673)) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929289)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 6107144219) (leaf 2080595987))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555))) (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 86322065875085)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 31338833174565)) (.fork (leaf 57727112241189) (leaf 31338833174537))) (.fork (.fork (leaf 31338833158153) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (leaf 59926403964941))) (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 131403384938639))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (leaf 33538661834789))) (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444)))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 134702859460787))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362575929)) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 124807791796355) (leaf 124807926014083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (leaf 42336097181701))) (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768226848834)) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 1646665)) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59929625468941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960662733) (leaf 130306155323533)) (.fork (leaf 131405666967695) (leaf 139639713815581685712470158))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 1744981)) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (.fork (leaf 134705007206597) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 122609976631495) (leaf 122609976631447))) (.fork (.fork (leaf 135804116164807) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (.fork (leaf 67626206978075) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))) (.fork (.fork (leaf 122609976598687) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 106390194929471083827036192) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134705544192197))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (leaf 128108608643239))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (.fork (leaf 131407143362735) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 2023543) (leaf 69827109511223)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 136905775554745) (leaf 136905641238713)) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (leaf 8389615675))) (.fork (.fork (leaf 8523833459) (leaf 8523833435)) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 16980598971) (leaf 17114816731))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4210951) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (leaf 4276505)))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (leaf 4227393))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4342089))) (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (leaf 4211055))) (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (leaf 4211063))) (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (leaf 4211071))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (.fork (leaf 4456841) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4407703)) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (leaf 4522397))) (.fork (.fork (leaf 4407711) (leaf 4424101)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (leaf 4456879))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4555189))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4555191) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4538831))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4424149) (leaf 4440533))) (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4538839)))) (.fork (.fork (.fork (leaf 4424157) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))))) (.fork (.fork (.fork (.fork (leaf 4473319) (leaf 4424169)) (.fork (leaf 4506089) (leaf 4424173))) (.fork (.fork (leaf 4440557) (leaf 4456943)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (leaf 548875))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 1794059)) (.fork (leaf 1138779) (leaf 1794187))) (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (leaf 286739))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (leaf 11678146606))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (leaf 548883))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 1794067)) (.fork (leaf 1204315) (leaf 1794195))) (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 745507))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (leaf 1925155)))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (leaf 1335411))) (.fork (.fork (leaf 1990819) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 11677425710)) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (.fork (leaf 109962840309806) (leaf 15772008494)) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (leaf 1990715))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (leaf 1794115))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (leaf 13422518344))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (leaf 1925211))) (.fork (.fork (leaf 1925339) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa36404144bf01599801ec04602a40f5f82b33003d0a92078942d34017a007a25f80b4c3b3c4219900c01ebec0172007a15280ea0077003ce83cf80fb40fbf03f23e6c824b219817966400f4255015280a9c0a9e054f815400ea0075203b801dc80f3a0f3e03ed01f6c1f7e07e403f2812940cd43eb942dd350ba007a15280ea0077003ce81f681f7e07e47c67400a43d281eac0a36097e7e250401424b2ff15082404140225012a40e82074603a881d540eb40ebf03b00146c12fc05a61d9e210cc7fe60eaf5e8824099fe3416447f98074342b3219580a9205ca1f8d015990bc0bcb303a4ad54d3efa075842c58ff400c56074a428f0faa00b3285a918d3855e00b0a05c0427ea17d90d8886c5427381a040d0a3e490e970bbf42f02f2cc2af0cae6090a087e1ebaa1d250b740b7f7c173ed57dbd3fbd43aa03cfc0fb207ec03f88146c0b4cd6de177e8cbf5e598feb90bd005e9031c0199c0ebc051b04bf0169876788433032b3bf69fbf0146c0b4c097e1f8f0fe6d08008bbf5e5981038098404c30262013140e88076303b281e700f46f38a767884331fc9219580ea6077303ec01fa87c781e2a0cac3f831fc704159fc3cf2cc1d7c074247572ecf163a4087e0e913f8543f1beba9f8ca3bf9f97411840e80077103bd0f8f03b14fdd90e80076503ba81de80f00051b04bf3f1d82b3217810cc0865602a48fd250c78063d033683af81dfc07aa03f181fc00ffa05f0028d825f80b4c3b3c5aaba10cc0b7423291f8d010051edebede461f87d750e6c8738439ca1b980dd606ed037281bd80dfc0702037a8124d40da0494447faf31828d8fd110f46097e02d33ebc9f968fd0420acfcea7e4a897e02d30ecf1088004331f7087e682d3012557e5c893f04bf0ecf108663ee11f6a83ab90e90bf205e85097e7e4f05cb03ac81fac0a36097e02d30eb150866faea7966075303b981f600fd4fc7e0b74fae66b9e1ec20b4af4460b4c3ac54219bebd82d334209e59816986b6e3ac55f1e010cc0f22efa2080285e0426081318098e074503a381d900ecc079e03d001e987dfa079355bca43dd1b3e8688034381690252eecf209e03ee256d6015990b4c3b3c5a35210cc0b743eed42bc0fbbc0f048b7f7c410c3f165004fc827d237fd0e0486e6037581bd80de83ee41f1e3ee385bf8b07c3c14fb643d14f2cc0b2231d265b93ec91f6c0fb641d5e0fee7bdb05a571f307dd5f61a1695e4e414687da08eae42d281101d9e4fb1d0e820770077f03bb90b4a2fb37d7507e742d2b5b79f622ac700fbafb067d8287dd42d2be6c82d30cca01d5e0fee032b3eba83a201e719d34f2cdf54c1259796604f01f4c21184094c074003b281dc40eea077a032b016987c783e70428b8efd9d62c178179660718438d21c6d0dcc06eb037681ca40e74073803818421409fab52509f8065e9f47215280ea0077003ce81f681f7e065602d30f8f1f364f2cc0cac31d21f3ea51850b4c10561e598146c7678bcc91ebb0f9d57966075907572d6ede88cf2cc0a3605a61d9e2415879923d761f3a0f615dfb4f2cc0eb20eae58fe3d11824b2f2cc094e3ba50ed1049642b3219810954054e02a801d480ee407db03f2812940cd4078942a48f5e90b743e57428d8d431187e2f610fbb05665e59816740a36351b57b081f757c42062b03dd2d0801ebe851e1724be468366836f81b5ca57a796607de54ab2c5f50b0a058602cc0f2cc699012f8693f04851f10213c00a3405401f1aa1f69f19cf4447c5a29b9487ba367d0d1006870951bac582002f2cc0af8075503ba81e800fd607f00202810240fccb6144219bac59e598f6247c2a857c03aa81dd40f4007da03f581fc07afa1ec27b6a3d7c42dd0f82c0f260f6f03a48f5e50866051b758b049542b3215200a3605d51d62aa6e508660487024504a4d08680c1f034121a110d060685069f81a900d6a069c03700128909663dc41adb8f7b01d5e0fee077781fd1adcc10050acc85e043302f74d0c7a063e03c007d750ff48736439c2162c539806e603758f6280de20725038101f1d0b70851d0a0b84abc242412590bc0bcb31df4212a40eb0957802c5896fd0b0a29cc0d18817d97b143a4f0e97040145dfa1781796604c6026381e980f582937427e215702766bd8a03260b93029ac12590acc84aa03a901dc81e7c07db03f283d7d0fba8548061f812550acc851b02ea8eb156a368433024384a4d0b740682434221a0c0d0a07de469f81a700dc0058b02512f6450a3a07c242af3d8a9e598167453983d8a03e12bf680c561eea08b8766a7a228b7e1e8281f69ebd4f2cc0af8075503ba81e800fb407eb03f80d731ea84f5d50a36d1aa0a36d46e7966051b1dc63b3c83a233a69eb2a11280e80075403ac83af81d5c851b1e598f5a40e90bd2a63a504f01e59819587a54cf96092abd4a4278014686b6e3d501ea8a126c0ec28540162121a590d2e8681034281b180d9a06ca06d7043dcfd241959a91cf2cc0eaa077303ba81fac0fe0d05679663d4142be01d540ee6077503f581fc067841ec20a3635b71e89af4e50e82074956d60f4a9aa9c159979663d145e99211840ef20efe6d6305665a35a1520187e3d2943bd83ff86862843376793cb31e8d8cef5749c2b390faeabfa50e70853e037583ebd0e041417148d07c78200a1259796604650233011a00f00edde0eced0da1d5e0eee687b0591082b0f3847a043d051e6c81e0d0f60079203b381d201ebcbf860982079e03d033eb828d0f3e90982074503b201e780f4032010f053cb31e78215f00ea6075503b981dd40fb007eb03f833ef820022efd7966341f42610130c098804c503a201d180ec6076503ce03cfc0f48eb1a16fc074203b081e280f043cd903c1a1469994413c079923cd445bf01d0de6042efd79663cc442be017a80ea6075503b981dd40fd607f06b9f0e9f03b881f641f7c051b5c1d04005e60a10299f5cce999f5c159979660b7e03a101e440f16078103c501e200ec40f1e02a40146d7d9417810cc085f202f9818880c460624066f0337c0eb8075d03be01df40f4e07e003f701fec1ffe05a6028d825f87932859179372b1c5e873b3b422038fa83faa15990cac3c8a54dca307c74a0938d0949a10cc0f6c8680434121a110a90f1e60acc8f1f42a48172874a084331e40a4a5d271aa6de0f6c8c3f1e01a1fe178b086cd4367236790d020683034281a380d180d5f037201a700d5806e0024aa1599177e8cbf4637018ac0c52062707bf227f80cd293db428f018140c0828a803e2a4ba00fac855d033ea176462d4128a177ebc4c436421b2d0d0206860348018ac0c52062702f5a1815e0e4f0990d008682434221a040d060685035d8357c0dc8069c035601b80092a856645dfa32fd18dc062b03148189c1efc89fe0334a17ad0a3c06051c7c0a2a00f9c87c5497401f590aba053c0d57a15b50bb265ce0b520bbf5727818a40c4e05eb5e0c21a390d0205d55f9b049543458bf3534fcc5ae0800840142c58bee8581e8586020c2108c11fe081e561b0114c117c845902d1a1760177c85d502e02bf350d021b12780205a977fb06cd434081b100ba2efde77f0868106df0d3a12854a6d60d8805c069d13bce1df4211840ef23bef1dcb221fdde24159909e0087e022001d851ddc854965b93bd04278021f808801297434021a040d763bdd43b883bfda10432fd77ac866803ff019880fec9449655b3bd447df3420990a21f712868853b65b93b96443fbbbd8200a178115fc0aff02c001dd00eec07d903f681fc5ad4c1255777a8461024f01de40efc3a580ec3049642b3281b10d0086844343a1a040d0a0688036a81b801b3e3ba4425381dc41dfe07684acf8b5e90a90295e08ab816e825ea297627f73b9c0acf8b5e9773e8fbe5e893b9d07af2f4497072f6183ff08b611edc87904a248307d4f84ee4077188eff03f881fd963a43dba08c2077407772c7483b3c10050bc0bb83457f02bfc0b00077603ec81fb5ad4c1005092c85665db2a119408cc0468025383bbd0ed09f7e02a4015990bc085c70abc069e43e7605f64d188eda90b1c0cff02dc27744d39417810bec9a3102c70bf5ca704ed8d1f7ceae60accbb5e42a40c7480fe8e312092a856645dfa32fd0f6a07b2596e214ec0a8c36e542a481eb50f0685d50949a10d0087229b9434021a090d08900e434081a0c0d0a055c035d834fc0dc806e002b6aae010aa8096f3b4d10560200212557616840a020581128127e074003a281d400ea8075903ae01d781d7c040302030ae690d1c8d1e468fa1a450d020683034281a201afc06cd035081aa00d8406d81d8a83ab90accbb1402e20d7183a44567c81fc4a0021ee103a0c9a23ab90a760540053f014f58f241599177e8cbf5d6ba17a00bd20638033403afc0efc0eff03d581f900fe207fe07ff817940cc40664116c2307c75ca84f0030c0185c0fecbaed42a4817284b82cae20f2085d502a007f050b7405bd1016a12cdc5a43db90acc85481d6e81e4175bc33b90fed0b7e389f3ad842c88171852b21b4e410935bf0fed040045dfaeb15081c04c102610130c098804c503a301d8c0eca079c03ce83cfc0f4807a703d5373f9d56a15280ea20edf03b881e780fb007d907df01f800fc63ab817e28f5e938309c7d0fb886cd434081aec2868853b02a0014f414fcc79e080084955d282103408c2074103b201dc00ee8077903be03bf808080407024c0126c74aa07615d2c213c00acc85491d49a16e80b94341f1ddd3a47077726f6c74ee1934045fa2efd74bc8685035101aa00d6606c003610367809f089ef5d3e2c7e5099a22e502f5a26fc3b74e9c82074845d436aa1a04345caee10a7a14e543b7289e4cc5ce9b82d04076c5172876e9d2f21a140d4406a8036001b081b3c04f844f7a40e9133c06d54bbea1a0409bc068b08bb068d06d701b8008ba8c6f4318a53482b321d9d0a8ee3120acc84851d288e3143b3ccb78f3d4e915d244139dba6419810cda07801aab81e455fc2e7520baa80b60b2214e364d9049542598125c7448857c03aa81dd40f4007da03f581fb80fe035cf1a0aa1ec10b743a2b1cb98195871228540029e829f80f1487d2517287ca82b3216f00b7605bd03f321e290a92cc86080284965cf3a104c0828044d044f012a00952075d03b001958742c39a4741f05ba137721a040d9a271f17a10171c757c16a47122ba045ca603abd73de84f0061f811200e86b9e9537305665cf8a9c1837ba2f4303a4a69400e86874a57b0014780e9694a4074f214f00e9a855602688a65028343abd73dc34200e9304f0061f8d54d73d229b94b9705d40315b6a482f021981736485f5031e018f418fc066c0336819b80f0039da1cb9b9d382dd09bb90d0206cd138f8bd080b8e3fba73a234201edf04f0032b012590acc85a91c48ae6d871f20fee461f87d750e6c8e6e439ca1b980dd006ed037b01c440dea04ab5cdb81e4514fe0f9f455725ab919492708dea2307c187e2f441fdd049643302e3746b6e397c42a702a78153e077203f0819586a3685ba1cd1a14edc61cd4310accb98142dd86f7416fc1a5003c4ae2450f74af60028f01f09731294154372a1b9d0dcc06e8038801c54464a07d1429e01f2508e4a4f6294807d1429e01f2508e41a7a57f429be038841f75187e05a91c48ad3c12e5ce5d10b7426ee434081b344e3e2f4202e2343d9cb9214edc65ce32d08028496432b0e52508ca046602338129c0efa396203b429c7d0a800a7e092a258182780e52c729c076254dca29fc0a7c0c1f0dee81db51dbc8eef42f02971c2af01a79032a07d4d0a72858534a504924d8f26f74d37c1bc94df0597e092c86605c92a1734173c07fc1c9401ed5727c0f1e5c7cb87282f02a6e514fe053e060f86f740f9a87d543fa2d0c50c9014f04372a1bb10dcc06ed039101cd80e5a05ae432ea1614b4549c7d0a801254539505e043302e3c50c420622031202f7c723834200f6d056642780e42c1e3ea9b9453f814f8183e1bdd03e721f596dbe8648031583df90a3c283863f538fa461f8112021fc856642808147871f007ce429e01f590ca8048014c689628247a84e809fb07f557b0af4282b3215580c90047202688297d4ba4404e682ab8e81c76a13c17d94acb05ec207b243c62e0892f54164471c684f012f52e37995c4bccc65b8997203c1aa6e5183e79de0802856642f021318098e0766079f01e980f50346a42dd0d0805ec2079343d12bca0718685487195065671870c3f1c5081e0914fe053e3d9905481799afb282d48e2d10b7405c90fda81e240f160f1e03c081e400f22074303b101e081e3ed056716087a703f703ffdc46c10050acc85e0465fae245098204c60263813240f4007ab1a1001e4d0a90389d70e70496461f8112029da13f20acca9b9460f8e2490ab4055c02af01e6d0f2e8654028e9ea19c0136e49c45a1e740fb407e4065fadb9dc39c10050bc0b87e42be02bf815fe058003ab01dd81e7e07ed03f881fc9ad4ce1c10f4807eb03ff0e1d13f6a8b7e14dca175070aa579a197e8673706b07f44d90343182f02198170548638031e018f418fc076003c001ea80fe005665c28aa6e5527c0c1f159c8175070aa08bf4230211706840045607b7a4bd40a904ec60d1c8681036689c7dabd412550acc8cbf43c8a152446523835433a819c87004b61b42ad0157012dc068107d7a77550d602325424003479147e0714434185bcc0dcc0f9f4379126b9c19022fd08b4e01a0d1c8d1f434821a040d0a0686036281b2dc094e00070408ebf077f851240f20a2d84ca78307c52b2532e197eb3a60af321a391a3e8690434081a140d0c06c2036281b2c701e0673094e02ef95ec2170208008bbf42be815f80eaa07751ae78d05528201ec2080095e7434081a00df0c32fd0cea582a080084964fdaa2df86fac8c1f116c0ce985372875503ba81014081207e65b0f240950aa207294395a1cb10dcc06ea0375817500e200736039f037bc0e780e1f0255a42146fb807ca42a90c8cc3ddc15990a8c0648023a0297936c494e20b3a0400424b21599177eb6de4251812906e8e85ea07ef81014081205e603f32d7300f60b61e43f4215440ace058b1bc1215d815de0ade02a3015100f9487d242aa0154811de07bb5ba4233b80bb22a6a422c811700f8685d00af4017810cc086b403718de5d0c980652032c019f525d88c5e026d8c251603e870b437401ca80e7605f643160670954002cfc0bc08460468fa1a140d2e048b4312814900a6284db1bc3017d90c8c2c38497b065a831a030790a2c95850e6114dd0abc069e46eda07ca4324011d06ef205d46e910cee02e80dd2834622538439b239b90dcc06e8039d042140c4ab0e20aa80552024aadd212bcc868e468fa1a410d0206850343034f80d560d5e036d836f80dc60697035401af413fc2a59583a012d00ba007c34245a11a40a4a374a027aa68c409b605e05b4685f682c2819182d8cbc9865fc1001177eb73c42610130c098804c503d4810200bc805e76725056645dfa32fd6dce8639031d018ec0bca066203fb28b616d7e151b07d72151029ba372907b7253c1add4537434f2371207cf219204b8e04741b8ea57991a3c868306b7aa388200a789d0ab4055c02af017401f5c87c642d8a19504b925596080084955b7f0d86d3c4e868104b7012d40d00068a06bf077551a3c86830359014a10b1204ce0279010b040f4159c2bce86810340034f82bcc8d1e468fa1a0c0d0a06b2034b8dbb03b3484004243023b8422e14aa08008495425a01168588a122e537285d46dc929360acd0bbf4af3a1a040d9a2fcd3a2136d60acd05665b6a0ce986d7c07e6077783abc684007b242a435b9824b21599177e8cbf431d018ec1d7e0eff0255a1bd90df286e6037681cd80e7a108514e4215101f5c88ef0b5ea57a035a412590accb3a61b558dad10eaa077503e5212ad0a8c965a5372b4201b58368c82a42f2f8315817500aaa8d6e4340b57a9b43a1d545372b68c42aa015486840056643a4a15200eb095780af402efd0bc08cbf4355835780d9a0dbe17e6827f80cd285eb583a02fb80e969a3102fb2139c0c6854ca197eb61b4f13a1a04157e4d2e0800b67d1b0da1a041b7c367f420281025b0f432fd3ba0789e092c856645dfa32fd0ace055402a90d91c537295e74340834f80d4606ab06af01ad00d9a0dbe094e0bf3413fc271f02f5a19a560e80bee06770d97115de05481b2421da00c9855520802849642f0255e027de1a3102fb212ad0b1c0466023401da10ed685b8427381c950ef086e6031a01cd8a93c56442b3412590acc87750255a1bd91bdc8def437ca1b980dd006ea037681cd80e16072b039e8ac64210a29c8456f015100fa488ef0b04857a0197e869a069f01ad01b7c06e3094e0ae190cd2845c067701f0d2776864c033ea317984a4d8556c3686816c2f0495434701aec5c9a22fe1b7c29cc2c1505d5647f0566595c22bbc0ae4054602a201f290fa4887e065fa19816beeb2234812a19640ba815e74394a1cad0d0206e60375036f80e7c073c0334a33b80ba01ec10ce10495465fad7710ace055302aa0154809449005434da1a750d3c8681034181a180d10068e03460357c0d5a06e2045fa27f80cd29ce0022ea1370288412550baa04a24802a1a6d0d020683034701aec0d1808bf42b6a156c22ecd7300b4c097e682b056642dd0d70c0f148b7e03f321520291e14f063a5056642a38d6f80fcc844863a529f54a30a82985ef45ad26352cb720fea2fb20f65040142f0215f015fc0aff02c001d580ee8077603ed81fb41fbc07f204bf0d5e50b74342003d8ad681090a2f6103f3a11217eac15990f16a9b9549f02dfc183e07e742ea815204b7e843303f4ad62c0ba005d405af216b908d206481ac1a29fc3e5c19810e448723437301ba00e4a073a07372bf8824aa7ff1092ab57a434081a380d2c08bf425a048b97e6afce832b0d5996ae2078b5a100bd086a4484480fcf29b957f08a32153560c1f03f3a14ec0a7c0bbe42e381760f7ecd48d09e02f4203f3a30fc59f2a8c8453f8171c0f9685d002cca19200e32a3310b5d05e04330218f00c7ad0ba08028496420a01138113e04a903ae81d801d5ea9ac1aa0aa3210a7c05c718d383a79282e291a0e97074342e50d3a10ba831a71718055e00bc0875842c5896fd0b0a05f64315815990bc0874a428f013f50c1804e703a5aa510177c85d80faf8168d250e519e0acc851e26bf342017a101d241ede07b103db01da00f6acfa2092c8660425501538153c0a9f02a801d480ee407db03f081f94094a066a1a858c8507afc159909e0054817a101f75187e34f34a7821120088806e543c4a1b9851908710053f814f80b8e07c943e8a19203e8aab894329a7ff9a752171051908a7f029f01f250fa28648032a27ff83c4a1729a72c18a452e82e195f83056642ce8d3200fbc858b1a6aa15e80af034715a4a013f90b0c058514ab237fd0dccd27e53ac34751607a17810b0c058502fb216380ca4059a5a5c21b98693e1f7a0bc0b4b414eb0d2350b0c058502fb216380ca407de5a5c21b98693e25aa54ab216a8f35c1bc80e6c049442d6865d82b3218d80af405780d8b8d2500fbc858b14ab2b03d0b0c05851a4fa1b981bbe06fd038301ccc115e04da431685098200a17810dca0729020c217d911fe04ea03290a3e10b4450be0bc08718438d21b980dd60729039c2b1594eb0d208581e871a438daa5380dd606ed039c01c0c563213f6080285e0458f016380bec84d6032301061538e06e54249a1b980b6c4a220e36a94e037681c0c27e415990af40578027f21c0d255ab9760f16d0ea0802856642f021318098e074703b303cf80f4c07a803d60d130689a84f017a101e8968a4078242a3830fc0b9404fc46ffab08c381415995372a8c8460f81521a204c8503c9c10cc689233ce0f2704f017a101e890890078254dcaa321183e053b053f814f80b8e7b321dde07f507f7343283c881d881e3e0f1e67850f6f03db01da00f6acfba0fe8d0560ff81ed618cf87b582b321524683c342007b7abd081fdc85ca061f8197546520739437681bd4b5e413c190a418616bd410cc682c84f0138c097a51fdc8c1f02e51bbf97a11b1b820022efd678433ee4202810240bcc07b0428d0cfbc0fccb3f842a08185c62c6994802198d0000f14a5ec0813183f865faa1b14e5a0caf4677819a51b7cac4a0dc533e542198cfc80f1485401519b3c082b3215240b945342676632fe67d4ad7a430c0146d7a14146c0cac33df19f28c8503d94159965b8853b02a3015240a88cc7e086633ce03d92cf60537205c212e08783860f8cf450baa29ab1392214ec0b8e79a60acc87834d52997192f4a43dd0d9a8d9e46cfa6ad50d020685034401a380d3806874e1704f0028db3bd939e02ef94e46a3ee0acc854819db230fc63a494f042e21322865fabec90fccb3a7143821b050d8486810342836f80d940dae05df231bd0cf44baa183ea82608008bbf420701304098404c30262013140e8c076303b281e741e7e07a403d381ea8081005e402f38146c66ba85ba19b601e49670e843312f4aa5654b82078142a0320482b32195866e0078142de82df80a8007a1596e215180a8805d503cc21e695fc68681035301ac40db227364244814a9284c19020acc854919940c9b03d0c159909e0336502a40ccd916fc20a00f03335f03c0a2df83ef207a14a4794f082b32151d0534ccd40f24b34e4219815990a90051b1053017540f02a740453f81e614072333a0f43056642a40ccd90a36333c03c0acd0d0af005c60b5a051854f8417185ef4299642e305ad05ef094614c6505d5043f8a6a4177c9c620af49c9698e907a18278014680b4c332003c0acc9d0a76053d053f01e690f30a99503d0a11013834c8090c2e1026030c01e850b9425c165b905406407331503c701e0d2892078803b081e280e84051a02d33214824aa32fd662205cc66150e9f076f81f600fc40f5e428d0c764a1a41255177e8cbf5978217a00c74063b03af01df81edc8fae47cf214680b4c05d5197c8a8cc251410010d36869c5380a1a0c0d0a046b035a81a10ab9ccb9d0e90851a02d30b138177cabad43090185537b4146c0b4c32e143b981ec15466a8de51908767562121a5963a6aed220ac32b803d801e480e90076707af03db80b8832d1425f32c882d30146c6592b2c854dca307c5c601a510f6732c718ff078394dca307c177e85e0431b017742af01a79171809c1c4e74b27902d42162c3c8496fe177e8cbf428d0c9b10bd005e9033401d780efc066202d301710080285e0431b017740b3a326e116c2307c41fa31fe03c82b8c04e0e087e02ea89c912af0273a4d3c8c9e40b50858b12dfa16040b0a05860d18817d908308423151e81f190800a02d42ef011700abc1dd555352789d2bce8d1e424301a040d0606800344835bc103c84530a53083f839021c850dcc06ea039d039bc210a23534cb8219790b58ab32097c31fe0f2105a603158c82412fc0400590e8c88064ae840d02e20c9785768325859248496860f843dd0d9a8681034b0c7f064001d860800b25142058ae690d1cb1d35ffb0400590a21014081207bb42e201259648eb1fc5909102583c5221f80fd0858b191f0c88c3ede84ac0af41005860f840950ba807294395a1b980dd4073e06f781cf0210a049642b3232fd0cc0b0fa42598579d0956868102ac036f80cd28cee02e8019c10c887b06092a84b3024bab12874f83b7c0fb0c7b20a80053d053f0c77063c831e0190a21e2164261f223338c5920b94c7d60e52872b437301ba80de40def0a728125143ca124e12fc320618ff878182a0021f82f369cda10fc9d024a4c13da5662a6e610fc62120b94194d150a05668cc585394b51c195032ec1001092a846202322bba8db028f98204a87294395a1b980dd406f206f79b618a1a21aed0d0206cd087ba6ea83e821e21532a1f223548074243a728fc43a641d850ed8876e4d51a3f183c521f29532a1f4a0d7686bc434081a140d9a10f75fed106d21ef056642a4030fc633e31a942b32c6a10af0057902b9814740b88270717180c69c0b08127742cca10050bc0957802c702c7832e085f6420c21cd91cdc8646026b01b980dd004fc437f01be80e5c09df4300a7ce50b4205a026b905c45e4905c45c63066046ffa1c092766aeea437301bac193ebaa6092c866042e702e78173e066b02e203fbd0accb194428f319282c58c6440c561efa5c92059942c30161462ea318958b4819489d3410050bc0863609e684ce90bec84fd4395221780dd00e3e039a9f9e82b3216650b18058d175aa41f80af42e5d09fd04014a2524e4d1bfe8634037301b940e3c0418422f05a3824b811554be410050bc084ea030704c9420c4a6dd5fa4c04d0b740b7f03c5225f80b4c059d02ea01fa10acc8cbf43302162c61ec857a02b8015d015dc057802600539512fe2fba037b237b91bde86f8437ca1b980dd006ea037581bb41bbe06f2038301cf80e160715070f01c140e7a30fa42ef0c41c0f86b128434081b540db80c6f42e80beed19de06250677032b90ce08c7f0ced0cbf433021ad01b7c06e30334a33b8157e06705887a317819de0625031581eed5fea07d242e802cfc0cec8c7f03258ae900f94b094117d2ffe033ea1f490c98048012e4896292d2e124a197e855e022e0a88d0d020694069f036f80dc604b94334a11e90c62bffa0baa1005434081a3980d432fd60de8681069f01aac1abc06b406df01b8c0cd28cee02ea84015253804b3055f815990c4a062b03dda27f860e807c3428e0c23d15de0ade02b90150c0a8a07d243e52bff90c9a0c5e1854a1b981bbe06f2037e81c180e30072218648174185e410050b0c05850bb9222bd11be0490423b023fc09728418584a241a0373c16656158049045af211d80b6604b9422c8c2510e16870d437401bb40e3a0e3f02ce05a3846f8a58408e2684e092c8660437b01c280e7404ab43382237c175c3094025ca11d8092086f3437401be8587084b2463f81140574822fa092a8459025a0145909b6b92a0802849642b3217810cc0a9d617dd05af10de486f3437301ba00dec073a037d01c8c09568670446f81560175c04b25838822b80bec8418447fb073822e1354822f013b547c416140c9216c60acc8cbf434701a981adc06bb036a81b700c560c6f43dda31780c4a05d5180d2c0ec0cd2afbb46dfa1b850a18055e022e01a0c0d0c056d445f2357c0d5a055102aaa114013fc0522050fa136c09b807d242a181200215886f24379a1b980dd00704038701c500e0e050002900bcc0284c1599197e8cee033d818c419de056d43e1a32b90ba00b3f02a8815550a380c7f0293022f957228459026d8c07c2d7886f24379a1b980dd0070a17082c3882b322bbc15bc2c3848340516824aa12890d36a90e034181a30167ea5f20b48062918040bf805fa80caf45df2b26432740c6f57e1afbb865fa12f0097a115a49a0a4015521c068117dda1b70fc0415757f541a390d228681034401b341b7c06d8536b06844dcf040142400949508e20472020c222bc0a4005094537213ac2804193433ec146d7e7c159909a205560296a506827f41a680d68564a527cb5ea0db886dd434081a140d94283e177d2c4442c301615762c16e10dda1c9e585e1e2e0d96a90703430bf101b5e31be0b4ca3220c4e4f6e092a8cbf434d036f80dc6129c02512b92c334c1f657074befc65fca438520e0bbe42eaae6a97dda19e819de10ef177d1347197f06e54374a1b980dd406f206f785394b5e416956f1cbe6508662fa142d28bd0c5e8485ba14ac825f85f4694614396a1bb40dd814155f452de403b0af448777025f80b4c20a603c62a6e5183e05c23b9f097e02d30bd9c1ddc2f7c460f8a7c00f1885d502b32170853ee15780991056000f88af86428f018ac3de4a8044e062b3803de21f315190855217222a49c526640a653722f750f1914e5503e1b4e8b5a051842644a7a2080284964d508523c53e094614394a1cad0dcc06ea0379037bc29ca163540e32f4317a1216e85ec28761504fae6697a2af4497aa0bd550d0086844343a1a040d0a0688036a81b801b3ea57a40d8bd360d1c8691434081a200d9a0dbe036c295e8200212555b2ca6f9422d81170103c84513ff9059237bb29b7581d0b7e16bd2307c0c2206140acfa1b350d9c8d9e434081a0c0d0a06c10364035fc0d38b6620b2205a65e5f29d808310adf14dd0c3f04bf016745d5685ba1728079a977fc6f7020b269be0cd295e81b7d27071718015990bc08660431b017745c529578158ca9ce90af20573028f01cd91cdc8e6f437301ba00dd4073a039a039f80e4205a842c587dbd581e858502c3068c40bec862e14c3218cc0ce086444e83056643158189c0c522ee1577b81e110a3ca80616fe13db4301015990bc0a70717180b8a50a3c157803dea17d90b164f120bc08dff438121b980dd60729039c017d90c8c8d4e5db6856654dca1da54e0e051e5c53056645dfa1e110f1a858b028f0b9240b32858502c30bb140f0a91820637a1b550d0206cd0d3f217ad09b6060209e684fd8200a512927268dff4273818d00dcc142f437281c700e3c041842ce011780b4685b551f1040142f02bab809fc84fd42698426c83f437fd279a86e65caf2e9e1476aea5839d01ce00ce0864446a7056642e10b9403cb213221714a1479707c1001092a846202318b9785cd885c4171809c1c5ce60bbe42e8017605c528566431b017740af00573028f069e42af0273a55660ac650e6c8e6e4737a1b980dd006ea039281bc00df4072102d42162c3edea5bf45b7296940b56045809650566436521a140d2e048d429f029fd732c1d850b90b982092a84a2494e225bd5124a7c03b0c1db10edca5f6428f018ac3b4c6d385ca6159a0b8879e21bfe8702437301bac0e52073832e106e503948a6f5203c4a364df496b402bcaa22822429f0838c265a14aec25b82b6c181427142afcd57c14f029ac1c610e3686e6037681b954dfc12555c7004a2434d21a710d020685034701a1025261dd5548e0460865fa11700abc12d31494819a50bb2a4b64e0eb8a60e30871a437301bac0e7407380842ab1a8200a178153ee15781711213f50b0c9cc2080285e054fb855e009fc84fd52dfa163808624bee0d34869c434f21a040d0a0688036a836780dc4a6d60ae2145a0c561e12092a8cbf42a50152c0a98054d03a883b7c0f38079e03ec01f800fc407e302d30b6b05bea8c1f061f81f715af485ba05bf01e21294e51fa5bc407dc56f6a16e816fc132203c4250554f84b5e90c22159f4366a367d0d020688034701a1d6d1c1718a28c16f96d6c15995b82857802bc82b7c0a3a07c144bf0b6ac0adaa60203e8210050b881322032a05a5429e013b3032f27d0052be0736473721e210dcc06e8053f81c500e5c07c8532c0a4d027e41710264414f015cb01f414c0426fa03c4212f80ada86bb43408a7dc2af02a01027ea56000f7284db131a07c1830b2d7a82a40566835da1af50d0206860366836bc57369aad212b097e1036073284c18078842e306fc026442b960da705ad14f4425f85b2a2efa40d811820800849542b3217540ba818cd42ec816780c5626f60251211840e82076403b801dd00ef2077c077f0101c0ed2876742c5014780a9005944219aa01824aab3ad0a76056a02b58b5c509402c4e15d68bbe8200212555a5e846102310118c093c093e03a081d900ee0077403bc81df01dfc2d5a03b0ab57810feb4ea1b5c8685034b821fc2464b5550a7a0a7e03b72ae1c3b641d9d5a928433169d236b90db08685034401b080d220597459f046094f82172428c2948f0394a1cad0dcc06ea0379037bc29ca15b8103681db10a781dba177e8cbf4637a65205a6485e1117184d2164842efd45beac7e34ff2d0a082b012555a4cad25424e881b10d009fa90d052d2314ba0b3ec5df41255177e8cbf424e819985a300c6f568927d110d0206c12bcb06d546d7a1a040d0c06c60365908b85df21b210d948681034281b340d841a7f0bd70bbf42f08b3d045c6105605df21255177e8cbf567da12740ccc05fa02cba575c360ca0f90d02947a080285e0457f01dd80fb2b21e177e85fa103621a010d048681034181b041afea1c6092a8cbf42e601255197eaca142a50152c0a980e9f03a883b7c0ee2079e03ec83ef80fc007e3024e81998599a851904bf015b50d7686be434081a200d9815d6177d056645dfa1ee50a362cb703c4215240b8c2cbb07af2b2ac0c4e19e802f5a31bd0c0e0608165415ae82b3214782ba614e5593504be02b6a1aed0d788681034281a000d2e06c20fd0024795896123a1b3eac3d434426e68360a1b0d0d020688034001aa8328627be0a36b1ce1bfe8702437301bac0dec06f4577714a753330cbf436aa36bd0d02068606df01b2c0cd28678177d0bbf465fa65200cd298cd46df217e80d0206c10b2f040142f022bfc0b00075603f683f780fe42c1e0f170bbf465fa1b050d848681034281b341b7c0dae02f5a9708334c6520197eac4f436aa36bd0db08681034301a200d16069a035581b341b7c06cb0348819a5177e86270315817ad58b8897e573509fe162c0456835002efa092a8cbf424d825f8177c867c059f8167820eaa5f212fc68ba0d96868603482b9a938e0400834081a200d2c06c8034f27048235881e8a25250d82ccc1001092a84620231812343b0c1b351b3e8681034401a1d374c19810e76a3be0e3c8e3e437301ba00de40dee0a7284938200a17810af80afe057f816000ea80774079f83f780fe4051b583d06e6037581bd80de814e55777056642a481718580e84bb0a72a1bd90b4c06e6038c0b034536e2bf5560701f9d187e166640d869be183e059903f3a6f752b3e90cb40d905a615fba307c0fd2866055e521bd91bdc86f9437301ba00dda0736039301cf4577e507657202bf30fd307b1494ba5e983302af290dec8dee437ca1b980dd006ed037901c880e4c073d0249a12514ba20476023901f4d0f96853c02ea0af6d19dc2bbd0ce10bbf465fa19a52e860dbe46dfa1a040d0606d5035a831bd0c4e05eb4304018180a6a855c25e1066055dda1bc90de686e6037401c940e74072315de819c10bb6065016dd064402e805ae8821849683b6215494ebc14f414fc076e4adf876c834b21a5d0d0206850366836f81b5ca6d6092a849c15cd21a390d228681034401b180db07dfe197e868e468fa1a040d0a0dbe036e819a519de32ba4bf831be0800849542258113045f41255197e854d076f89b847af41504fb8445690d38869e434281a201b3c06e256b70401484085e082e4a2e5824aa15b50aa60554025124a7025cc32fd0ab82b7b42b6a17654e04157011de12e6080285e04263013200992076403cf01e800f4a07ab03d60159956d284bb02ba015e15accad890a76056b02a0014f40f04ab4d0f37097e02d30a6e44bd48782494ba4ae12cf4169052f04d060b4c29b912f521e09252e94e5495c01bd90f2a86e6038301894283c15990b4c25e9421981100252e87a2434021a110d0e8681034281a200daa06e006cf831bd4b9a25cf42b0879782199bd4853f814f80f9887d44324049d53e7e741e21ee85401397a367d21944a8e0ad4054003d803d781edc079203da01ec90b4a29b942d2818601ebc0f6e03c901ed149f4169408829c62546832fa0acc85e042bc815d80cbc8cbe4329136785dfa17a80eaa07da03f583f7c0bc605e602e08ab680b4c2a32157e2125509700abf02af02ef90d9086cb434081a194cc4abc455ea853b02a0029fc0f60a05b0f950566551981ec10a90aada0acc8cbf42bb09c1c53ee1578156e8ab7c177c86cc434401af80ada8674148381f0d2b002a330f61056655132adb82b32150054721ec216fe05a61564214ec0ad0048a024409c1c2af01f5e02ea0a92454d495e825391a3142c284f310b6896fe0accaabd42af015700f8687d242a20a7dc54d29417043f07b082b32aad454d2887e03d82aad90a3ca3f25402a3f20acc8576057782b780ae4054802a3015100f6087ca43e9221f811de05de15352116408b807c343f42162c2c12056d42e8032fd0cea15e7434081ad01b7c06e30334a33b854ea067d43260aa000bc08625059f811811a3e8685034b8122d0a480531426d8a9e50c6805f642c28191851ea16660cc087294395a1b980dd40736039e13b4828b21c312a5c86ea54d70cbf462f033bc0a6a84db028b21c312a5c86ea032901cc060f4a4a8eeac32fd4e0e15780faf0a9243baa868e434821a040d0c0d3e036d836f80dc606bd0ee8015b50acc8cbf42e8017780cea04b94334a23bc0fa4864e032a019f518bc06310a8e07c38200a178108b807c343f42162c0b32858502c3017d9346204184276818d02ae486e6285f051e51fb062b0aab087e0f3f09e3c24ac19114abc21f8fdaca8a50d94868503690a8ac3f6a887e5153054002a10619824aa2ef912dea89610fc7eb6507c868103471fc282f02198152bea5be437921bd5288a858e037301bb40bec873a039c8190c9bc4a82d0af414e5437b21be50dcc06ed039b01cf54e44178135e219820acc8591030c01ec10a90097e14fb0a7f54f7ca7dc0b841578099129bd828b814600a3207c343dda51290b84525e0a36a7aa0b740b7e03c52a7c1384650560b92827653d405c20a6581e2916fca3fe086605c252b3040142f02825452d484944249a1bd91bdc93ef447f81b980dd005ec020c237fc1bfc042221eb04cb0a4f04014394a1cb50dcc06ed037901bb009288493423895a1865fa2afcba2429f80a7a959a41d01982080286f2437a21b980dd606e5038d138a82aa0669839481c0c080285e0427ea7dc827f469bd2526868054da068494bc0c6f834081a140d0e86d5037001a2018de8d9f52f11f7d1d5f06c84ad1a8d9836421b250d9486cb434081a0c0d0a0686034d01ad01afc0dbe035901b080da40daf516f15d3532d06d306d7969882e3296a82e523f1838321c1d0dcc06e8039481c0028c213fa1bfe8702437301bac0dca06f6037a23e78200a17810dca0729072f010610bec905e058f813a860f41001117c84604212045d85dfa67d065fc1bc94df0826a177e8cbf436421b2d0d0206860366836f81b5e19f418df209e104d0124d09288401424b211f811fe13222d4b040154ad85e089911ae392e68c6f838d24ab94ac42ff808441366183e77a6355812520c8c4e82080285e042cda16690b0c058502c60163483d410050e30871a437301bac0dca06f40249a125110be42ce177e86c8434081b3434fc86053a210b7e51990496433021538153e07ba4d3d07c9879f1ebd82a2015203d7413512ea411700abc0cbf42ef019d452521e274eeaa12202b841a3a2526848a2b65069a434e21a040d0a068e034204a4c3baa8460548e018a83dc4100108b67872329028e2465fa1a710d3c8685034401a100dc412930334a18c5436432fd0d34869e434081a200daa06e252010cbf436421b2d0d02068606df036bc514419a60fcc887f4ebf28ed431587bb824aa79f83f5a128a080286e5037715a4833021c610e3286e6037401ce81cfc06760ce128e3434d21a710d020685034701a10252626ee0c4e202d946d01255197ea8d905df2a32c0cd292d344b798f29467a1b210d9486cb434081a140d0c0680034b81a4025269d1e092a8bbe42eb281194652712943904958acfa432cfd041255197ea7244949a1a010d088681034281aec0d90069c037002ef950e68495465fa1758cbfc1001177e840e0261013140e8c07aa0204017900bce288214522a29c510206560c330abe0a210542030ca21fd38bca20050eea2820a30063118df0cbf43d0aa20d511806694338818a80f289f7902e204c8829e0288e502d831fc0f308a7f02aa05288fbc81710a39c18c40f2c9f7902e204c8829e005d50ac9050643cd4146c637c307d43b421fd3a041599197e8517028e8147818de879643ca218a8997421fcfd541628507a887f0b2d066942ec98f290398593820022efd0afa057e0b272740429d815a80ad0054002a1029fc0a7c275e05df217400bb0283b460f831bd0daa8dae436c21a040d0a0688034001a680d2e06c203488a0f03dac05c2142083d7c0f260f6f03db01ec40f5a87ae43d9240950c9006540394a4bdd19aca0f4187e07e64e8f05d426870c3f0f4327164ed3283443d381fb9409c1cd93e7e86e6037294f0940c83d7c0f260f6f03d881da00e9207b003da81eb50f5c8401424b29da40f64865402e207d0021442596032407d7834f2065d439b21b980e4a8d96502c84c103d02813940821d180eaa05d513c584958f2084a2824b219814fee854e054f02a7c0ee407da03ed81f940fa287c953b481f750ca805c4032407a8d0cba8736437301b940e28072910430a6f8200a12590acca7dc420b0119408cc046702340129c0eea0780076f21db54ed20eef42e2019504b8e0b6f429ca14e10e4a84e902b701b983d7e959e0800849542b322efd4f14859113dda15f00bd407eb03f8010240bc605e603e921f293d368681034d01a8c1abc04e302e0897d9364620390a4b855e00a3a1f3943e1a12b0326a144a0baa040142b3217810cc0a7a442fa018f00c7a0c7e033683ebd1f3e85c40faea7c450e6c8aae037307a8d4e4486e5026a25d393d0a1fb40b887bf6092aa79e43d2279093cd89e394e0e53c20800856645dfa14744f2284c30262017900bce1e9e0f2d04954f2089c8c2514125540b607980f209ffc93af89da40f4207e707f701fd00f9887d453ba215990ca8277513bb098490a3c07bc431509ddd0d024d0e4e46743e0b844ece0b8477a618de86d546d721b612bd20681034281a200d0006970348a747820022efd4ec01a630af486a65081005e70e461c968308a7178e6f87e685dfa1b210d9486cb434081a140d0c0680034d01a5c0d8406d20348036bc18de8bef13a5a17984e2c1866177ea74742f389c5c30cc1001092a989c0eeaa11813a0a128a175c19da0a361fb5024aa79f8ffe41b2138fc561a0802859a42cda2c78ab2c1001177e84c2026181e490a3413d60b0a42924e3ea72b356b06dc4ad1a711938fa1b351b3c8681034281a580d3897ae0a369bae0a3657a60acc8f6f42a41f5982780146821ee97a60b2e8596420f010a840f41469382c146ce6541001177e857d02bf059483089c21836ea1b790d0a0688036501a6538241255287c929704b798fe82e394dd82d2818612f5497ac5df413f5410c13fa0d34869c434081a140d2c06840951891e8da7209890361dd5837301ca4a30c1001092a8bbf42058112c089805eb4cc088be824aa1a380d9071423cfc7f060b4c9b960d4c06c142f912a342b106873287097e0a1a297a532561aee0bc0a632133a81f710b4a26b7426d813a009d204e503e0a14604d8226c203c4212f84c888dff438121b980dd60729039c017d917dc2618434081aec28688a7f135d07c88a72a6bd8200a17810e7493010e79108502e48431d309c42140c8e06540cb7056642f02198109fa8dff438021c050e0486e6037401ba80dd606e5038701c500e52073a038881c5c0de8268704bf0146c4d3090851330219440ca6067042fb2967133241f214d28078842e4a06d85bf021fc14fe1434435da1af10d7a8681034281a180d00069703481fb782b3212ec0ae014e503c42146c16fc087f133b81f210a400a7f0537250d108ec12820d79065403241eaa931981e21097c05a61322237fd0e0486e6037581ce80e70108502e384360197c93b34322253e8557813540a5c85360af70566433027aa90c8a067042b1815ed0a5629be080285e0426d813a009d204e5020c217d90f828bee026b0161c4c308681035d850d114fe07c8432381894300c13f9282e04fd530901f0509b604e8027481f210a30107e053f850d10f7286bb4340818a130c45395314410050bc086f646f7a1b980dd40dff037481cac3e8613fa0bc0a6144372a1ba50dd886e6037501bb41bfe0736039e01cb409fa84e902fb2172886c42efd0d9a1095083385eb82e505a55036c178109fc84fd493aa135409d241e608008566428e814780f8287b942302775508a4045b103d053e029e01e210f90844802e51b6082b322efd0a3a051e03e0a46943dcc8f9829e012754f9f837fd276686e603288194c4b388d4e0b8a6a8a3702125609e00495465fa94b90b7425d64250815280ea2077103ce01e781f7c07e003f18198c0ccc251451f2214ed1e7494cc20ac69be0a748483083110a80e250480032a05b89192a4d8085642efd254232fe0b80979a0d8b04830275853a838a21c550dcc06e8039b258d862f8c6f82b321524a6847d782ccc17812d681025099106b8d0de486f4437aa51150dcc06eb037681ce80e3407390842816650cbc8bff2745047414bd0401437281c94083088ff0b7105860239816650b628b5e4322016c8f79c1e550b3a68460bc08660439481ce80bec864a0ce106f646f7a1be50dcc06ea037681cd80e56073d4b17072a039d84094d90c15990ae014e546f7237bd0dd006ea038a83878b3bc1005092c8566420a8105808ca0467025301df40f00081f020881db50ed485560324029790e208711437301ba01bbc06f3073704fed46a611260e20297a0802849642b3217810cc085cd05cf01d6c0ef607a603f681ff01ffc0f1e43e6a1f550f7c864802ab011c816be87224391a1c910dcc06e8037681b940e280729073701c4c14be89af04d7017d908308653047f013b9205417810cc08729039d017d90caa19c20cb8865d4842a6a1c812c4ba865fc1001177e84c2026185e6c4f741001177ea51d42610130c0f3807a304f728c2520441bd91bde86e6037501bc80dd2126e092506d5345d056651ab094590a760549082b094511dcc90e00b84943e197e8663033301e210a808f92493ca50842e581e941f7e07ec03fea42d9281215280f3c07d907df01f8d1f9c12590acc85e0433028ee514fc053d126f21738173c07a603f681ff01ffc07cd43eaa195009000b6f4392a1c990e4e86e6037401bb40de40736039501c5824d6857a02b80197135f2853a432396bf8200a17810c6c24c4420b8131c09920f3e03d401eb017bc05f103cca1e6d492006540240014e50e288715437301ba00e620736039d81880d90c12590acc86605259090d9153c0a9f03e4a1f45464a8654024001c510dcc06f2039b049ad0af4509e0bc0866042fa018f00c7a066e03b0017c01f3e8faf524808ca40900126b437a21bd50dd606ed039901ce4c994415849262495124b890d90fc624910f23079e1248878282a5092443c4c3ef81e3c85404773049642b32198148f885cb02e702e780eb607a607df01ff01ffc23b9429e81f550ca8048005b7a1c9548821c9a0bc086605234a17d40c78063d031f031f80cdc076003f181ff4465223b9453f014f41f3e8faf424023308200a178148a684c7026481d1c0f3c0f3e03d281ea047728a7e029e81e650f3686540240014e50e2a86e806f705394adfc12590acc86605216a1528153c0a9f03a903efc0fc223b9429e81f450ca804801192a1c510e2a86e6037401bc80e6c06e70395049b8204a132a0927077103bd1a6f9216a1f640fd80fde11dca150014fc053d1174078b91e52415847e623b9453f014f448048591120408c050acc85e043ae817b417be07d643e72192008e40654024008c8d46520aae0248a57310de486f5426501b980dda09ee438a01ce409b6065c42b8853a865fa1a990d508681034281b28e8a4125547ec86d546d7a1b610d020686034401a680d96069110c004a28d1701fd41d5e8bae0ea207e047af23e6093706d81204a87294395a1b980dd406f206f785395036c1bb1299a6c8e177e9434435da1af10d7a8681034281a180d9a176d0354036bc32b017ae329e07dc51e7050d10d7686bc434081a140d0085fa14fc053d03e428b943e8441584780878842a0050d10d7686bc434081a140d00856247728540053f03c7c0e860786432423b7894308df85df41599471a86c8436521b2d250c9245034081a140d0c0a7e029e81e110d9a0dbe0354036bc0f0c878742ab031bd0ca80c5e11c781e31466aa350439b239b908e806e6037401ca40e221025052fa1328135e09ee426d942f85dfa8b8cd40c2ef90ba005d811bf28de80f189a2e424aa1b550db08681034401a680d22217f09450cbf4ca407c1d45b44a7208028496453f014f40f0c8787432a08cd50e6c8e6e439c21b980dd006eb037281bd80e4a0729039181c68204a235d02d8a11d008ea04ab4fbd21061085c7dde080285e042c2816180bec841842c81425824aa1264093469be0e52073a081290978200a12590acca335439b239b90dcc06e8037281bd80e4a07290fbd21c4409569025026d81588090409ee426508cd80b729f14458f015d0f6a417703c6c15990cb8865d467f95a2837407238239012450de490e8437302c780e4a16e20acc857a0a72a4d0832e41950090014e2092c8566431b01950090016ef0248a1bc90de886f5437301bac0dda06f6038701c503d608732039c812ad09b6065d4fc1227b90c4085752b9b06a6435421a040d0a0dbe0365036b83d0831be34a00401424b2159945d022eb4226822781d3c874d43a5219500c9015bf42ab015e80af0065c473721ba00e0e06250a13194f03e628b943ea41d580fa687cb424005bbcadfc2efd0d94868503611a8685dfa68900bd68c6f485686cd8340819e882dc2efd197e85e802f4818e00c72063a031d8199c0cd00ebf03bf03bfc0f5607e403f881ff81ffe05e202f2819880cc820ac4278086b943d822b142dd08ae1456e05c6109f8790915b2150115948acc0b8c22a90f21217002e30790913c08ab50a7622aa28932273114981e410baa0400424aa12890d34869c508101a040d0a06960353035b80d7606840315813e113de856d4a5301555103c85250214848b8242889e929ca8def437501cac204a227907d7289fc205a9e7f434081a500d6806d30adea159c318e055b2d31069a434e21a040d0a068443f5173b2cdd06543f3b0495424b8897844c0227042a0014f444341e4242e0079050c1a1a140d08217e03fb240950e56872d437501bb41bde06ec0a72849b8b37414ec42e051260acca22803c82150016fc07f64812a1ca50e54872b439621b980dd006ea037581cd80e2a073c070f84214448a854602a203e79422c3eba43f021fa434081aac1abc06b40369815990cc0a22b0a8d03eb9343c06540637a18ac0cb8863244ff019200c88045c050fa14800ce084db3f0705670c6386460637c12140acc8549110fa5ced0a7a20af47d72247cb77c65340fec85bb110c214f4415e97191f5d05664b37215e80ae014e5437b237b91bde86e6037401ba80e6c0715070f087e043f48681069f01ad00da605de110086878637c18c92dfe045c025ca5a9008ec16c31f5d068e0353195d834021a090d020683034701a980daa06d40eeaa27bd18de8a1e0c65043310f2216e810fc07904a24865350d9465a4c94486c543c285c642070495443f01e41252e8680434121a1143928681034181a140ad004f3036401b541abe06d4035602ef918de896f03192287d0c5627fa092a8680434121a040d0606c8035a835fc177c85d8025b01fe540e616bd07d721950090021b60ad787f68812a162c0e5493230b7304400fed129743402423c341484bc430c853b02a0029f80a7a079047cf23eb94344843302e320fd90c9817182d2a167605df28668205a95d50d37049642560662c08e414e50255a11f4248c12550b8c20fd4d91849b80fec9c4605df225bc3baa8d1f434281b08af2c85cc0f20a17642f50495468f81b28177c896f3bab06a80361013e142ee27be289205c60b9da0f88ca3840082198172441e465d6092aa14d424b9fcf8200212553f462150434081a000da62158434281ae00d7806ca06d7015b5177c8c6f425b018c9091c8698434301aa409f0964613df0400434b81aa0123c848e427c227bd083a56b2092a869603641279843f084fc205a869a508101a040d2c06a606b701aec123c84f842b6a18acad6c1001426a8685034201a5c0d50091e4247227bd08d456b2092a86bc06d7031bd096019180adb040042b3216e8420e853b0a24a15180a880f9e47d7284580baa102d434d21a6d0d388681034181a140d4c06b50342054c027f884ce103d055c0477854690d6886b5434081a0c0d2c06a6035d81a080ada92a309fe21494245c839041fa20f94a65821f83c841a690d0206a6027c2636c4f7c150014fc07904db00f9e906920f79079879082b32198141be20f10f21166e4cc594e58b37215e829ca86f6437ca1b980dda0736039e832f90cbc8650098893ef8219882cc0f20854010690687818dea0da0c8c07e7caecc57650d0206a606b707a6009f089ef4af2102d820021255092e1a1e0315831bd2bce8b3f02ef01a0408c08680069f01aac1abc06d3068f2347d13fc0632434181a1408b8055e050fa35bc0d501e27425ca10a42b6613e2090a198b0a7285ced14fc053d0ae00f9e82b323db940d6079042a388271282a86ec437681cb428c205c62645209d503e85ad0a30c6d38cbac81e440fc81fe0de49076412b16b4099106b8d0bc086f2437a21bd5288a86e6037581bb40e740702039c8421409fc84fd4d29865e8200a42982f046d802cdc8f9e429e05a007d741718cbac1718da7453951bde86ea039594618a30a1cad0dd40def0a7281718b5a41001084c162a09568493424a211f0859c6164200c68bc200480390a760568029f029fc1f5c8f9e5016080f108662059024aa17540944869c43429e9f82e206c8cdaec12550acc8654043f84a4d086807f6434021a09187e05c4034081a0c364613b3034701b200d480d5f0daea505c177c84e3028f01f1912de0a1f47bfa140c45f480dd4072202e0fed0c3f02e21b5e82b3280b80fec8c3f02e206c8c36ba851e03158f7f82e89c478ffe049582b3216e816fc048a03fb230fc292e15780a47819200ca814f0032ea7ce536ba8736473722ab808e8051e037301ba01efe87110d210297d18de84f9026a83178a17c12550acc85d502a407f3d0b740b7e03fb230fc292e1def0abc0523c29e0158003e327fa03ff615e90945056642f02157808b81dd5434721a040d68151a07d721fe50b16059942c2818ac0bec8f7f42748147827ec4a4d08680487034021a090d088681034181a140d1c06bb03520357c0d6a069c0356040b52d7a055e022e0138c0ada88be450fa14084ff412553f829293434021a110d020685034701b200d380bbe4816a25bc167e22fa092a9fb5025121a690d388681034281a380d2c0684023027980eeac12553f5a0bbe4c65a1b2d0968068603481dd5824aa12d812de78ce0b14165a0d020683036401b540d8e1f7f177d0495425c012d4c65c4228200443e02b6c18d42d1c15990bc08660431b01bd91bdc8def437ca1b980dd006ea037681cc40e6c0715070f01cf4210a065c4324017f80c8805200310219c10c16056314df056642a21f7c86778caf8f408c6f861f8768861f874982b101208b61c7cf424b415990a901e4a09020b1e0ee9a16650b0a68c609a604d22149061709ed13220abc077bc080284964d28816652b34058502c3012ad3462041842ee012043ba686443de71f4f0cc105e04330218f00c7a19760bc08660431e018f40ff4858b3ba70401424b2119408d068560e30871a437301bac0e740738084281979197c865026d706480a5d06c63d0304fd4274813a097dc4f002b341cd935521ce20dec07142b61064602c285b082b3217810ca815590f97019750cbc864602bc817d909d213f60802849642b3217810e6c8e6e437301ba00dec070e038a01c44095684820ac2214e109d004e90290210610bec86480da9211d409b0057314bf1ee94ab22144cf5a412590acc85e04330218f00c7a0c7e03b001e003da63ebe197e866946df21b810d02068506cf043dc32b6191e319b040142f022bfc0b000fde03e9a195016dc87254e72072682f021918346205f642c7053810b3286ed02d501c9c5b7412590bc086540aa9855910dcc0736032ea19790c8c108549f7817d90e7684ab42c701ba0090407260b7307f4461f87b58f600a5f832ea1cd90dcc06f6038a012ad0ac44cfa0802856642f021318098e04c903c9a1e650f368648032a1eb783128676823a841882f02191cd2c410050bc084c6026381e6d283613f23d469eaa02b984fb824b21bd80df804ba0957049642b321bd80e2804ab42b1053a86ffa1c090dcc06eb039d01ce0210a196e0a5c94120cbb04fb49c58a6f834212938288235790d0206d1036a81864637c1001092a868e034b01a800d4c06b1035d811813baa8451022a012b412bc05290245a15b509a004270c7184f5865fa2ef90bac4a26197e867a0bb5068e2b4b04954964a257c22021a5e0ec2854031091e6a0ecf0400424aa79a50d9086cb434081a180d00069a0348012890b4c787e27421976264453c2092a9ddf0f2ca79700944869a434081a380b4c579a0800848e448f2109cd32c12cc0ba01e563c7b13220a78049b83c1c14f814fe049645dfa1781264414f003d721eb50ca806480d3c855e00cba8736437301bd80956847402d8a1614ecc41255197e896f02ec9e28824aa4c8829e0126e03c1a16983c6084b604b7817783baa848e49408d1f824aa32fd177c85bd0f0d8789d12dc0abf096992ea8200215b50d7686bd434081a180d0006900eeaa118108b40453103d0400465fa159c0cea1e0e46df21b8125a686810342811680d1c068437c30495465fa19a53be884b4022d057990800868e468f2347d0d208681034181a140d0c0680035801ac81ade06da034b81af4103c848b420e9d6785dfa77550d1c868103719d40838c21c690dcc06eb039d01ce0d39c25f83b9e861803fb03ab80fb807e603f981e841ddc10f74366a36791b3e8681034281a200d1c069c03439dd482d308bf82d31992832ea16e527461cda157e4baa0acc8bbf465fa700d0b4c1d0203fb03ab80fb807e603fa81e880fe607dd03d083bb80f649d1c42de82dfc384605480a4b8757c3b3208bf496981a390d208681034301a681a7c06e3035e840a53b381da00ed2815b50cea1d400cd3055c02af01f510f8886543b2d0495465fa4a7109705dba0ad0048802ef04b9859f9d9282fb21808e9fc15990a3a04e502b09ced820021005092a8566423021a391a3c8d1f434821a040d060685034301a000d3406ab035801ab80d640d6f036d01a5c0d7a1029425a0116808b8096e040f21f1113fe0419028e81061085c04fb42650759d0ad20a7f028281f3109a21ef2197e848b42b6a11ac0cea0a3e0320818aca0241255092e189c4347234791a3e8690434081a0c0d0a0686034001a280d2806a306bf01b6c0dc60689034b81af43a3a1d3942ef01255177e84ae025804b1d3a7c85680d5782fbc9edc10010916856d42138157423dc12550acc85de0257012c0258e9d2b02b6a1568157c055d03e221f510a3a744a08008bbf42b4014f8355e13db42c4819380bf205f8033ea20fc0c621408103d095f092b05d5065fa57990d1c8690434081a180d960bbe4339929c827281950e76c2fbc2f5c12550d1c06c8045fa1181177c896f04af902986ffa6bcc65f412d008b41a6509190400424aa184416fc1cf942050102c0896075e37eb0400424aa713c20ac1cee42060103408c40463024626aa8acfc737ce6541005276604fb421001061085a053a438a21c550dcc06e8039b01cec84e418c422ec1001092a8bbf42be815f80bd407d80202810240b2886c1436121a040d0a0d1f0365022fd08c08bbe44b78257c802c71c82bd21ca5436421b250d9486cb434081a0c0d0a06860340035f80d9a0693034b81b080d2008bf4230272a83966879c2b3f0400424aa1289382204b40c65a123114fe041b08db0400424aa126439188408353f0400424aa2ef9393c84990e4621020deec1255197e9c9643ce012740ccc159f4aea86ce824aa128912de08bf4347234791a3e8681034181a14e3fc1255092e1c7e05df2257c08c0868e468f2347d0d020683034281a681afc70e2092a86c8436521b2d0d020685034301a500d2e06900230212b4acec1001177e9bdd4261813100f3804080e3121b210d9486810342835f80d84058a02c10594824aa32fd177c85d3095621a040d1c08bf44b7812890d3696844341819e80cf8068c06af8144022ec69985df42efd197e85e80333819a00efc066402d4871152c101b2e092a8bbe4e1521a040d340d7e0e1aa257c08c08d1e468fa1a0c0d0a0693034b81b08e0941255205a896f045fa34791a3e8683034281a4c0d2e06c2382304954347022fd08c0896f04af85a10816c15990a90523e2b3e86cd436723679356a8681034181a140d2406960360835fc0d3806e00e0301754080084954251212d8091c848c453f811b50804041e02c50594824aa32fd0ba64a4237fa07b247b701e480f6005a537bb05664dfb21eac0fc80fff03c82151ca28c1698dfa46608acfc6fc00f02078a0dee878c82b32151c37d484c103ce81e9ca28c6f9d0f401bdd0f4514154372a1b980e6c1be003fa9b1c8a6d881e8deea1f680fdc4ca62b3e95e80d9b06150309018600fec0eae03d083bb8cbe417810cc085f402fa818e00c78063d031f031f81d7c0efe03c001ea80fc607f003fe86e10374685a6028d825f8092a9ba607f7218602b3e8f6f4366a36791b3e865d434081a140d100736434701a580d380687037301b94282a079145bf06ad5374a4b8e33386e6e08c09a9f326b097e02d306e540f22851b0dcba6e690a801b991edf1b984dc894f08d090f6f87f722df8d324146c37200f6f4a0aa50c0372c159934248a7e07cfa19751cdc86e80388869400f80855602390a5e82b3214ec15de6dfa091c92c9025b04a282b3215240a88065a42a401e450e6c8f6f425f01b980a3406f103928169836d61b6907f722df833d068ba0c300fee43fd210050b160b6e42dc21770085a12120ca8148629ca6b560acc9b3e0bc11b2329e1040142b32178136a41b194842a33fc0e7493890373037fcd5cc10050bc087364d5e873882b3217810af405780a72a1bd91bde86e60375037fc0e6c072b027f213f50cbc9a53197d1b3342bd053950dec8def437ca1b980dd406ed039b01cacd6446b88210a1acf0d6c817810de407360d6aa32f91bde86f94323819140dd406ed039596568374a4324d67c4214d7c41fd108901ed60ed084481ddf07dd26450f6f42240fee865f2695cd7cc10050bc09ac70d7f23d7d361686e6037281ca435f2873843759aba8200a37fc0e6c04fe465f26be509a8052c0396a12490dda08ff037604188a72a4fbd0dec8647037313c28d6005e0833021979197c865003228670837301ce8842c5ad026441ae3437921bd5288a86e6037681ce80e721085032f219400ca44c4a2d1210060e74873c439ea1b980dd406ed037901ba40df26b560dcc06f6039486adc080284964249a125108e008de252905e04372a1bb10dcc06ed039b01cb4350632fa0bc086f2437aa1b980dda0729039c81979197c86522cfd06e6037581ca40e0404fe485304fd837aa1bb4d42c1b351b3c8681034281b200d384d26177e860325d30bef177f0471046f92c2899e86cd837301bac0dca070224eb05ca0f0705ca0e8505ca0ec305c30f1905c902e3878c82002125508a204ad040f2109c246432fd0ce60400424aa68b90daa8dae434081a140d28129c434b81b08092e04ae02cb21231085411ee20fe1cf20bf4165e0bc0944543228191cb2b468d02f5c36f8ca14181c2cb432fd1b7c1335455f06698268852d839121c8d0dcc06e8039d039b8210a065e465f21918d18c2efd197e9a1e02ea031bd0c4e0b3f02302659c347425bc45fc106c40f468e8d1741255197e8bbe42e90174c25388681034701b54117e9a5618df05f64322938984b7819e82d08128a0c004fc209d217da0b0864a608008495492a0690822ae8dbe437021b890d020685034401a380d08069e24930400424aa1b550db08681034401a000d344956080086d54d0f21a040876043621b30cbf4637a317c975417812af04e8a08764b56177e8cbf4637a189c0c521a24462f8181c0cd297642b5f0bbf465fa17ad319a86cd433d133b8200212550daa86d8434081a200d00069a0348999e83b6a19202d8422bc285c64d0af3410050bc084c60263813200ecc079e03d001e940f5004100cf9067fd21ee8d9e4342866710d38456a177e8cbf4ceb245692682869c434f21a140d100d9e03710189c0c52454a0acc857402bc0130029ca86f643730377c0e0c08af0a0d040045dfa1b551b5c8681034281a000d9a06a803610650c13de996402f5a13800c12081e42c1902285dfa32fd338684500cd221a040d1c06d50230231bd252e8627031481a110d0e8685034401b801b3e454a338086d5434099a4824b215990cc08c6f43128189c0c520c5e08c1049bd0f2e87064384a14700dcc06eb037b01c280e7406fb028a215b80ac805650255a19c111be0bae09650400424aa1a000d3412970c9a01181331a22fe21ee86cd46cf2367d0d020685034401a380d380687020021255271a143e42302536c08aa43c60dec8def437ca1b980dd406ed039b01cac0e7a65e208c086cd4340868e8251219d4097015b6177e87e60814a4a882f5c15990bc085492cc7056642a496a382a984a282b321524a71c1781204a0599465f219790c8c060d0bed08df20c1106229cb06810366836f88a941b551b5c8681034281a000d5006c232ad04f84c5109ef85dfa1a980daa09ef43040c6f8a00a27bd08008bbf44cf817f421fa207a29c614cb4812a1cad2d6886ea06f794e583398cbf82cba16590856083e103d15ec08010495465fa19a52538867a033e012c0211031be197e867a033c031bd21f632be12de128a0d1c906d24c705e04330218d80c78063d02f70188032ec1a040d004a5e0b4e166e080294e30b51a40950e52872d437301bb40de406ec21690bbf42fd8189809f0976d434086a6820022efd197e86730c87213080f5204f84334a5d9035342efd197e98fc04f7a1a990d508681034281a680da60dbe068f819a50bca04954c7e8626c2514157831942efd0c10050e0c7b013e131921a9a092a98e60c75863c40baa128a0d34869c434081a140d1c06843145049542ae025b809c8964d0d470400421406324b2641001103c8680434121a040d060696034a989a820021a690d36869c434081a0c0d0a0696034a81ae80d081450040f21074c4d42efd22fc32fe091c959e177d068103698632820022efd0daa86d646d7236bd0db08681034181a140d0c0688034001a2c0d28069a035181b341b7c06a1035901b680d2e06a8036101b140dba06cb0348813e113de905602610626030920cbf4c5097448c4f8400820021df808c088bf420e1645824aa257c2304122d0a6011ee08008495465fa19900cc20679033e02afc157c055d05df261ac3108184705dfa61ec0bd68609027006154c3fc1001092a846202318122c3b0c125509449846425715ab820021255177e85e102fe817f009c88cae0203810ac085204a248110174c095c048b0b810400424aa2efd090a185d02f5a13910bfa05fc02030101c085610220657181582002125509c0184730ad04934859023f820c4117445fc1001092a85bb02df016550c80083e040f2118808c8062b029484d08200212550896118208008495440f21289099c05d303211773820021255177e8cbf4bf9215303014180f436aa36b91b5e977d434081a140d0c05e4034001a680d7206db035401b080d8a06dd0365813e113de905604cf817f40bf8081e426e826f8085610220c09a19e40cf80abf065702ef9094485d30b81176d42b0217482ede5b72197e8c6f433d85c6920ac600a08008cbf43f50102430000c6f433d85c690d060dbf25d50495436aa36b90db08681034281a200d1606a80348827bd117e896e0286845d865fa5d8d0cca06660677019840b3a062b020022efd2f44857c02be815f80bd4075503ed01fac0fdc07f00202810240bc607bb4bcd813e113de84ca0be8236b90d0a06c208110538c3f3412590acc8cbf4330231bd0c4a0cef031881f0d0a381799434281a880d4a06b603610134109c8902203f32111824dc86e54374a1b980dd40ddf037901c181bde073c0a72819c10ab2050b4228022bd08c084b10348212450d0c0476035e814cd0a4615b6197e86270bbe831bd0cf41798027c21aa10d0a0d1f2bcd0400424aa2efd098405eb4366a1b391b3c8d9f42ea81a040d060685034401a981adc06bb069f81a700d0e09ef42b6a1289294c081e4214010a425cc1001177e86d546d721a040d0a06cd0354017ad098413e2195c17020dfa0706026c850b89af05c0833a056d85dfa32fd1b7c06694a1a21af10bf60685035404f883408dbe865fa5d402e9087d803f5017500cd28dbe46dfa1a040d06068e035301b540da809ef4637a18c9143c22fe08008bbf465fa13080f3807a3027c24bc835342efd20ac1743031385eb82ea0669865fa1b351b3c8681034281aec0dc0143425a90bbf465fa17a00bd20638031c818e80c760668075f81f900fe207fe07ff817940cc406640b8a05c58205a869a434da1a040d0606a606b701aec0daa171a027c227bd18de95e40adb06d42e3104802ddf06a7036b163b8aeca1154901c125509660497024aa53400fec96f042dd85bfc2c90891f0b7783eb92bce8681035a01b4c2d7a96a40319012d0b24c159c0ab8055e07d7212002dde15bf07cf25bcd0d0606d4036b1698820021a4c0d6458e22db85b8a0acc857a02b8053950dec8dee46f7a1b980dd006ea039b01c541c3c5b0e2c9095e7434081a000d680d7e2db504954b2216be8200215990af405700a72a247c0dec8dee46f7a1b980dd006ea039b01c541c3c16c307d7250fc103c858a0a6da165920dc347e0ca80538432e219202904182c2fb412e05df41570299c1005092c84944249a11c411be047e047f901c8200a12590e52872b4396a1b980dd406ed0379037bc0dd804944249a11f811fe1685095704dc0a650401424b2178129ba165f024a2124d08e208df020c211f0b36c18c8637c10052184125a0bc086f2437aa1b980dda0729039d01ce4210a065e486c0194c2fb41251092688ff0b3ea11b820c41a69211e1a6e09b8061813df0480032a10d2832385f68200a125908fc08ff0255a59d020c4148029c41b212b541b2e0dec86f949f7a1b980dda0587287915a02cab04ab437b237bd0df286e6037501bb40e6c072b039e84214197c86460322165682f021bc90dea9445437301bb40c8c06440394853802fb417542bd684954259859210abc096e0b25a1a040d1c22fe0da6063209660c6f8315858a07bfc1374ad9c10a040f41b210d9486cb434081a140d0c06d30354036bc13de8c6f428706328294214a5083a11b20bc088df024a21bc90dea9457437301bb40c8c06440394817d928c253820802849642b3217810ba0160b07b72523c0a3c15d30a0a812ad0ab008df09ada1251115c06f2437a2515d083086e60375819180e52070202fb2518409d413f62c0c056d435ea1a180d20579a2bd00400434001b4c2bea081e422d050f91a3e8691434281a200d5006d804f7a31bd09ba18ca2bda868306b78529809f086a843428347ca6dc3478a6dc10e09fec1754205a869a434081a38167e11820b3c165e0800869b434e21a0c0d0a06d40342018c909ba081e42ea94a6834d01754816c1a040d8c176a0d0606c70bb50def437501ba40e5614150a3093768265011c80c900a5f438821c450dcc06e8037281bcc24dc1252097286811a7d0fae423901920add414c90a6689be08f30480032a147f823901920291e14570a0a84948a53081e82b6a43e034045610255c1b040b3c164e0a4a15560852207a08f6122e0d020686034d01a40205a845508c10432083106810d351460204b08ff08310c1f2997138f177f10ea0d2f048c448f214f823dc1bd927de86e602c281c600e440728039b13d6829f159082a413e5820021255177e84c3026281e700f4604a242ae023bc298c1a04802c1ba8386415990ca805620241053a8200a15990bc0851d027f213f509ce04e625f705664394a4e250dcc0cff27871530103d040142f021c600e6c065d4a93a19100c8c138902fb2163809da059942c30418824b21bd80dfc07140392812ad0904053a42dca1638163c277a092c856642b88158c0ac413bb09570401424b215990bc086604a8021cd91cdc86e6037401bd80e1c0714039481ce81cfe07110255a42140cfc04820338214e90a7086440276013ac0a4085f6420c22abc09b0047514bf1527497b942f84df011e029a417810e14870b437301ba00e30072a278b05e0432ea19790c8806460842a4e240e7685f6437401638a7a41584a8cc157011de14ce0802849642f0254010e6c8e6e437301ba00dec07290391812ad2a0a84ec0275817d90830864602c2811cc2d8c53cd285e84740324016142d8c17810cba865e432201918210a9389039da17d90dd0058e02760397c60f41c380e28052014df040142238111020c437fd0e0486e6037581bd80de814e5093804ab824b24a3c2b3449b90dd894cd29bb0660439c81cf49cb4159929b4178208a611820dca86ec4a12242890dcc06ed067f0327c0e6c072d26d1126e437624c890dda072d204b056642f0252e912fe047e0a3aa124d0c8c0644037921bd5271206e60376817d90e740739274f049642b32178129588646032204fbc271204ab42fb2130011be065208688494824b2159928ea857a026014478a4794158266013382aac15990900065402b0813940a748714438aa1b980dd00dff039505184a0bc37fd0e0493f5437301bac0c8c073a039c109782f021b950dd286ec437301ba80dda0736039e01cb4210a1461032f25091197c8c9f26cf140f0923049642b32518520a8872b44bf813000dd40def095714450835144d82f02198128c014610a33a1b980e7410850338219402766138226cb05e046ff81cd809fc865d426993a2881005e0833021ca50e5686e6037501cd80e7810850a27067082f021bc9288a86e6030f0186c97cc4c88a0ac26f809ba15820ca01972080293220a2290b4882d132d82b3215243c8432f9268412ae0de486f5437301bb40e740739212f09be287b1297117f055c0a650718039b01cf40b32908502db065e838da1bb4381c1255197e854b02a6056d897b865d82f021ca41cbc05f642c70c1e82e0236b90d0a1b160c9019720aa8149e090616e60cc086e54374a1b980dd40736039e019c1210a4f060ca84ece28221c020ca813b302b3214749fb41005088a044208310e6e43740711881105c0837921bd50dcc06ed039d01ce4210a19720914053e024401384216415b50aaa846b0a550400427c213d9084a043e103d12a309f10401424b2119408cc04920ec504e509fb05e046ffa4ecd0dcc065225f3060e0bed05e0437b237bd0df286e6037501bb40e6c072b039e93a88200215990a76054403d72157011de0535425ca10a027142efd0bd686194366a1a04368c16650acc85dd0323032f90cba8cff02da02ebc9e644f2c2f0419182d7437fd0e0686e6037681ca40e3605f642c28599832201cd865f4191065f41ca5271286e6067f81cd832f419810dec86f9437301bb40e6c073d09b5865a86ffa4d90381417810cc0863c0987a1f1d0cba84e6039c2407427ec17d9210a4d9a09fa8b6e46ffa1b98392c19482fb44c4038d417810cc08718438d21b980dd60729039d01ce00bec867048428327c32f417810bec933a49b50729830a018442f5c43dd21964a5e26ba37fe255016660cc087294395a1b980dd40736039e13798200a197921440738437581c0809fc84fd426910a38842819c10ca0197a0bc086f646f7a4d490dcc06ea06ff81cac09fc84fd4269905f83220670837301398836432f90c8c17da0ca4197a26be17da0dcc06eb039d01ce084e44d743794134c27f4327865741b9838a411cc259415990a9208df024a212c90de686e80df50631055f05118200a1bd91bde86e60375037fc0dd24c0a0ba80dbe0cd3115a177d067a177d06324334a1b510d0636fe0baa4a7225ee1bda0ad8115a499e0c6f82410538834086968856869a88538bbe82f0241f80bec84fe48358729865fa1aac1abc0dbe04ff019a50c6214420c6219a609fc84fd4273907e82bd065e8374a1bb10dd406ed263706e745b721ba039341b950dd286ec437301ba80dda0736039e01cb40bc086604851242140ca40650065f217d90c8619c20dd61ce2080285e04330218f00c7a07c0432ea1cd90e7086e6037581b940e04121d083106e60375037fc0dd2072b027f2106109ac17da0e5217da20d613fa0dcc1cda0dd039ba0acc851d028f07b88340836f896a41255197e85d402ea92a782b48159c29ac19cc334c181033ec159909ca0561027ea4b2828a41001177e8611030a017ad0d9a8d9f434081a200d1c0687045f222fd08340436103d06290cd30dbe437021a040d0a068e034204a4c45fc1b61253a22fe20d61c2a092a84ae123d0495465fa1a681b7c112809450401424b21c610e3486e6037581b940dec06f408308418834021a110d0e8681034281a200daa06e006cf9157842f84fd837586f48376871b82de8174c0ba4129c177d0b1e083104a24334a1a790d101b8a21541002200c367a0c60063102f5a1898334c1a20348c1255197e869a06df0495825141001086a043a103d106008310400421c810d040f4495c251425fc098012ae08028493424a210c0859c19e8334c1cd832ec1b9838f41b210d0206cd087b926a824721a1434bc1a390d228681034401b341b7c06d8247d048e425b0bbe82c20171c2cdc100509fc84fd426a013a020c4237c24a448902b341005088c04430831047209230bbf436521b2d0d0a06860354036bc92e42efd1a3e8691434281a200d5006d804f7a13e118de860802fd85eb82e901764334c1a44924c1001092a86cd46cf2367d0d020685034401a380d380687045fa118108a4045421e306c84365a1a040d0c06cd06df036bc21ee455e08028493437921bcd0de886f5437301ba00dd606ed037281bd80dfc070a038a01c1c0e04071a039c810610832122202d2043f024381fd60a1485730a110517028c814681efc87b6426904fe82b3247d515be0573087f210010acc851c028f01f1513bc07b644bf011000c3011f80900827bd09f084dd0265020790a148680422801a040d1c1182080086a6435421a040d0a0680068f8207908b622fe0a7a07d6432a053a88b0a15ac0ad011e607bf247b109a409ae08f387b682b3213f8202687b642ab029f83e7445e8237084ca027f01ed90a7a0a7e02788133409e807d643e72471523a886cd434081a380a0811820acc8bbf42f5a18c00f8a8561028aa1164117e868e4348a1a040d100dbe036c1157820022efd18de86d5434081a000d9a06d0040f217ad0b10060a432610ec82002466d0daa8dae434081a140d000d5e036681aa0103c91a303db213f5231004db03e2a4589177e8630031405eb82b3214f4087007d644f72136c09ba10960f8b05664637a18a00c54118203e2a46200f6c853d03eb215840a2884db0220027b90d4c86810366836f88abc13f509fc84e5026a01f590a781f3a177e8cbf4318018c40bd6866946cf21a1437041001177e86180308818500f6c85eb427ea13f90d9c8d9f426d813500d06068803e72357c0d0e053c040f21f5909ca07c546370116c28941005223c84ca0210845400f6c84d221fd0495425e012f425142efd197e8c6f4314018a80bd68c5f0cd3049642b321860224e062b07bf2142521d6055102b7012ad09661139434081a980d7606d5027b215b518de84db0287014503e2c1001092a8cbf434001a681b7c081e4251210e009f086a8434281af01b5c056d4637a19ec0bac19a6092a84bc025e812892030869a421c01a040d4c13e209fc07b6430c043fd08a0097e02b3218ac1efc901342ab01f39088004604347234791a3e8691434081a0c0d0a0688036681a840d5006d8027c231bd133c40ce0d0a0d1f08c1050803158f7e8215902282c310fa88768dae82cca162c3fc41a0435dc2efd0c2442d60acc84fe427e214744efc128908b4207a0d948caf434286dd8324065d88748566834286ca82ac05098200a15990de486f3437aa1b980dd006ed037281c440e720418432e211c00aea297a0d00207a0cc09085065f219790c8606510ce10493437921bd50dcc06ed039d01ce484e4367d0d101a1e0dd4073c210b05e04376243000dda072d0bed08de0238101c833021b950dd290a2437301ba80ca20736039e019c10c8632fa0c2a17ae09288471083104964249a125108fa046e095706810dab048002e284938437010f040f41ba838441a043644135409a805f6427504188372a1ba50dcc06ea039b01cf0210a197a0bec885f0394a41a4249c421465f4158428a42efd1abc06cd02f5a180c0c0a14420d020683036401b1c0bb42efa10de043d103d0daf42b6a1a1835ec15990cc08cff067f0670826a0135483d41ba8395c10050bc084d20269810610bec86ec4376872d8373072985dfa419d0c6006090637a164d1b5c86850d8506810d9b0dff09fb06e61bff08ff092706e60de506e80e1706300637a14410daa86811abd06e60ded0493423e04ab827505f682f0230f80c3817da0daa31be09cc13f6177e8610030985eb824aa173065fc12590bc0854a03b881e780fb20fbe03f18186c0c3c05f64394a1cad0dcc06ea0379037bc09268494423f0237c255c31bd0b3c0bbf42caa181c2c542efd0a340c6f4819a17840bf4058a20450bbf42f5a182013dc89ef453f04d0824aa32fd0cce06680945049543f981f70251415242b3417810c3a061a0bed05a5030c0595830f0186c2fb41bd10dd61c0a083084ab4374a1ba86f7c1001092a87e003f701fec804c17810cc0862103120141c7bf41001092a8f5e03d801ed0103c84a2434221a1434e41001092a8680034d020790fd4128a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 12366 16461 == neg 8 ||| neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 12366 16461 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 77, 78, 86, 93, 97, 106, 109, 113, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107 b124
