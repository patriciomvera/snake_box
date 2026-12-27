import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346057))) (.fork (leaf 48932092846103) (.fork (leaf 48929945329673) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))))) (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))))) (.fork (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 31338833174537) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128152926073696271925018760)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 31339638464533)))) (.fork (.fork (leaf 64325255864357) (.fork (leaf 64325255864341) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 65424767508503) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)) (.fork (leaf 135801968418983) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56629748359175)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57730333745223) (leaf 48933166964745)))) (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 59928551661581))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 130306155323589)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 130306155323533))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109789777520525452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 52232104534031) (leaf 52232104501263)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 131405666967751) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327403610181) (leaf 48933972254741))) (.fork (leaf 64327403610133) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 134704470319301)) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134704738771093)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116164807) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800609))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 149311194236051052899713198))) (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867061) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 69826975162423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513)))) (.fork (.fork (leaf 66528440164409) (.fork (leaf 66528306077785) (leaf 66528305946681))) (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300021) (.fork (leaf 136905775554793) (leaf 141303956283625)))) (.fork (.fork (leaf 141303956283609) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4424085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4424129))) (.fork (leaf 4489665) (.fork (leaf 4440517) (leaf 4407751)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4456913)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4538839) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543666732) (leaf 16308863020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 14698266670) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 14698315828))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 37716295688) (.fork (leaf 38119047188) (leaf 38253281302)))) (.fork (.fork (leaf 38387613732) (.fork (leaf 38656098346) (leaf 39461732434))) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))))) (.fork (.fork (.fork (leaf 42820592185) (leaf 43625996859)) (.fork (leaf 44431401533) (.fork (leaf 5505687) (leaf 45907976769)))) (.fork (.fork (leaf 5685933) (.fork (leaf 5767863) (leaf 5849793))) (.fork (leaf 5931723) (.fork (leaf 6013653) (leaf 6021709))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xc276855403b883c581eac07ac07d783ee81f7c6162428f028f8147e05200290815d80ae20ae70575185d109280b9b2d0522f5c0bd9766ac276855403b883b981e2c0f5603d603ebc0fb00fba07df03efcc2c485762f9e83ced0aa45f2cbd390aa6309da15500ee20f1607ab01eb01f5e0fba07df18510bd48e13b42aa01dc41dcc0f1603c603d580f580faf03ec03ee81f7c0fbf05cd82258bd388bcf033d5af5b09da15500ee20f5603d601f601f740fbe05cddbcc8200a1849c214899f04d381da00ed40781078303d5c1eb60f6607b383dacc0325fff4264013240994099602b905b110f3286be46bf235fd0d828d4e035401aa80d580dfe0387037b81c2e0aa702249844917340b9e2d178f5e832c218f06ab00f5e5c68932150ba457dd0f6104014250b83b50822082602260259c0eca076903b903ba81dec0efb03bf18064c1ea8896077722e78b7980449b95b067a05cd96f30bb3c0ece455396bec09f17bb6c1d48f1e03f3600e8308a1a29c140865a065b832e80ef80f2e03f8182a4c1b684c804cb03d19742f6efe173642a0431e18358b9aa3f5e0b420aa60292982b9c15660c5262b017b866704c4c07bf2e9e07a0c39f205032ccfcc02c3eaa0c248549054b91e811f5487ce433c10d04864896e2072da397977488710071381a100cd80e76075383af80e7c0621427b435f87a32e85c133d625e10cc05ee7545051e051f028fc0aec0f8e47bf37354be7a0aa6b18d607905cd972d4c0206087304ba1e501fbe5cd50fd5609543b25ce0833d181f8c12087de2e6a87d9b04618229c11288961e3f07962ecf0f47adf5176780f45805e080086114268026981d9e078003c101ea80f6362d608e20764078b81e50bb3c3bfe080284a17028a23a811d604b203b201e081e2e078e03ca03cbcc032099e302ba2e680b9c0b9e03c921e4108940aa702fa024e90e428e47439221c400e2a0e2e075383af81d0e075e94f15bcc055381124c0a460290f2105f4bd390612468b219e8154e6028469583be80f2c0f6a03ef03f381fbe0c3b300c8267817365bcc2d99a2f3c09f004490200b7bb50c923e95475ba3aed0ebc8710038a838b81c3e072503960397c0e48093e6129024fd123f5986c03163c6133c600f45f501de81e4e07b203ee01f90c03204f82df1b735408920b9e2de65eed82bb5fb585e7de9cb0085b7d83e723e3909d20566053da55e58e242e7ae5b41126ddf416080ee80f1b07ad03eb80fca0fcf03f418005132c0576079f36d5ef50d7ed417376d660802861244cf8269c09a809aa03b401da80f020f0607ab83d6c1ece5fbf42d082a98bf9a07a545238225813fe8e5b4397239791cbecf1d038801c481c4e071507a721c941cce071e072385b88803407b042e71696d179e5fcf2ecf17f110ba2299c5787b7781977417b09bf21e664516052504ffa396d0e2007250b7102e6cbf82067a2ecf168bc3ccc1748adee1ec21ebc8b9e2c78b72b5179e0aa60292826780892525913ff0401430921478147c0a3f0290014840ae20ae7057517e6d134e04d404d501da81e0c0f6707a721e959e3a5f9c07af22e78b95a8552a80b0896b41704014250b7e1108280471025801d900f040f1703c703cbcbf188896055302f7ef4e41e41173c5cad6d12212500aa4044905e7ddfd825021a29beda8556055701dc00ee4078a03d501f581f5c07dc03ef012900d1c07b96e6a81f65173c0aa6240b172b509293ccabed68b9bb9cb5f68477382e6eec9410050942df4c441301130113e045004b381d940efc0eda476ba2a98bea4cf16444b026781d9c867a2ecf219241735157e1ddc8b9e2e56b689109280bcfaaa75f3e43ba01de81df4076c476b37354154c077645cf17291825448160224d8c4af9e2219ae26c19e8154c0612468b37ca9187c065e03cb17cb40fd88b9e2d1237678179e5e233fa95cf845e782e6ed12410050c24deff42c2816181e3607e607bbb7c0d0b4206492d0103f190b9c5a246ecf02f3c1e7ccdf0571fa26780e828e8743a236db90e2007150717036991d7c0e47075d81cc01a9c13cb049f228190da84d680d1107e145cf17291bb3d4822bdf08f272f46b6304bc6c8bcf05cf5a24ac6097bc51e3e8f07640b1494c173d7292bd1ad8d345e782e7af1bd7a84bd485ee8077701fb2df341285173c573b2f1bb7299179e05e82f6f2259c0efd554ebdb887f1bd07099e2f6c37a0d0b817b120cac0c1602e017a0d1efe85251bd4b5df00e428722472321c400e240e27039281ca40e3c074c24e4b5ce05d3410050c248d16465d81978197c061c061d81a441a4e05251bd4b2a880e428722439221c400e240e2e073f81d380ea40e7e074d81d440ebc3a045f4aa10380c783a0661894bfd83ed37a7d173d5cee0fc28b9eb6ef07da45cf15dd6efb4128509f05e8d4238812c40ec80782078b81e500cf45e8f2ecf01496efec1738173d75eebd06855403b883c581eac0faf07dd019e817365d9ebbed067a2c60979f160b6de7d45cf5e36aefbde36846b178d9173c5cb6424a179d517d5614a0940868a6f34a2aa815560556055701dc00f1407aa03eb01f72bc4d7394bcc88ee703f216f56e29c149409428d166c4c217e00bf2077a07938267872c2caa2254881f51151e5e53451f028fef1652c096ab08deb437b237b91a9c06a80355036d81b3c0d9703851791195308acfacd1068a6f1621ef90a080566256ea2bb91c3e8aba038801a411cb6442890435a24ade90fd62c2981dd80fd407d903f001494aee88a3e051fd8d3ac60978a41fad634eb96cddf72142a26780f7cd2210f8d0612468b378051976065e065f034ac0efc0f2f030e01a441e8e8f7f47c7b73e08558532845af8dea50e428722472321c400e240e27039281c600e520e7e074d81d440e3c074c22153a068250b77f4bbf68967aaa704a142595bebac608c16dbbee3bb3b1a75de4b96d04a1468b212d0155e0558077301e300fb00fbf04af034a81e768aa72eb322f3cbbc68449182da267a551576d916be5dc2bbbf0c9a9199044904cf01494954456f70309230580f74cadd470fa1c450e20071203908396c1cf63061474f03a98127edafa0503216050d040bb60310a31d8178c85c00c15051e051f028fc0f8487ba4224826785e1c8e5b43880387c1d4f2b761f6edda003ed376a50a3c0a3e051f81f090f74844904cf079e508d32c3ab5f285e802248267895445da24292cbfd83dd2149258c41684112ee4c6092804f82ecb97648154c5bfb02e05d93ae5b22f5cb9540fafbacd0525bb150582077501e381eb60faf03f203f38b7bd714ebaaa5d732ebaa2f3c93865d7b2ebb929050c785d7f647b0eee868b375e51a5648dc0fd904a1425949b7aebb96ddedf3c28f8147f752eb9c8da24b4b704a1477301e300f5807d807df825780fb48fb7432481748baca8bcf2d125af98200b0b84baae85120b8821d050e88da844388038b80b000e36039812f0c46fc1f09ac26f2c216be5d1b451f028fcb4488bcf2ea11752d1dcc0fbfba6706126ea2974f5187c0c3f2e7c07ec8200a1048104d7466080284a14413810500963746609428d166e99974a917de05f802fc83d9c0fcc5cf91fad04a1468b22abc0ab407ac03ec01f690f74d9f20f850401430937484ba3289a7026a026a80f4acf1e1e9d04014309216140b0c07e14324c2e9a520a18f2c15412850c24dd0c425903cbc0f2087864cdf01e110c920aa626260cce089ed74181ddc07ec07eb16fe8154d634e09428d166e7c173c517de05f802fc83bdc1e4e07a242f602258154c3bb3b0610612468b219780efc0896055301924fea410050942867a055301924acaa58c1422803b5d4398d84c2d7d383b8767d8bfae6f211300ec80774077d173543bb413e0b8e45cd36d12211c40eca0f1b03cb03c7d112c067ab1835b772e5c373310eca0aa6033d0225ad8dd732108e20f2703cb5b79ad2e30a910cf40aa60324972fd1e5407f1044b592c844b16d111e5e0bdf24abb580879616c721ddc0f1fb3c305a1b95b099602bb01d981e7c0798079d01e840f336f32b9465ca62e522267c0ed00f5707addc7185eb81e6409f1727e0f620fc71d1996f943d0c1494b8d45c8a43b801dc80f140f1703d501f581f5c07dc03ef03ce9abcad9a54553028fc904807b96e1a920589d641001b8e8840a040b011300ec8077403bd03be8b34ad8f14553018f0147c0a3f03b623b59825448162e3aa219ae1ace362c61d62fcb8e28582b8a759a56c78a31ec18fe0aea2d122e3c877f42f3c17ae0766076703d1c1e7c079803cf03ce81dfe07a2055310384aee8ba79051f028fc1e6c879a609511054b1801e2ca5290eea078d01e380fc80fce2c715be1adfda2e78b87e5c3544cf81da00f020f5707ad83d981ed65a24422482f5c3ccc15500ee20f1607ab03ebc1f740fbe2d122112417ae3cee08800445022497078b85c8fcf03f85c15ae12a16080ee80f1b07ad03eb80fca0f3e45ebd9aaae0aa2fa80ef40f2703d901f70b7f81e8a0898076503b481dc81dd40ef6077d83b3917af6892b8065c0c423881d900f040f1703ca03cb8b7f83bfe08028415470fa1c590e200e2e075b81d580bdd25c20cb40efa03cb03da80fbc0fdf07a3a2f5ecd3d102c112c1ab60cdf08a2c0eec07ea03ed03bb80fd807d907eb03c7c0f5c0b9b2bb7d9e1a4b722df823883c6cb1823c7eb0a00fd6b7c90bd7b34b564caee90fd65cc5592cadef02e6cb79963ce179e5bd503cf217b017ae07e045530c548661b63060aa4067a2de801f81112f63069886b05b696115d99bd0c1320099204ca04cb015c8b77a8eea03c703ebc0fc80fce03cf21124154e0525b12f04f82dd9211c40eca0f16079381e581dfc8552022495932b9d45b110d7c8d7e46bfa1b051a9c06a8035501ab01bfc070e06f70385cb73a8f3b42a9011240cb0863c1aac157adc98d6e4d1dee0f2a03f881e890892067a2c6083f596ab05b02b6f05b7d4c56810050942867a055396e0cb70088ea047581e41127486490292817d213e41fb10c9257dd71fd5b7e6d7d8eeeac60d774876703bfc1e8e0f3f4553564c9aac065882c103bac1e360f1e03ec01f980fd05b5944cb555483f0ae3640c924df05cd7a1d051d0e8744438801c541c5c0ebe072383aec0e6013cb049fa1a252d4888ef03303bb4ada7a2f3edab4112abc3d6d51092955521e7cca416461818f08a5e1f860cf45b494433166a9b1e208970fc304f80553163c4b6884a41aaa9063c2d9fa1f980fd045610fc304a1468b36785b65e59a442fa16cd117de05f802fc81fc6bfcd63cd0c248d16465d8197ac7fc18491a2cdb1d2c28232ec0cbc0d2b07ef270040a4a05d223c1a3add1d74871007138387c0e4b593616be05c0b05504014250a2098113e045004b381df81ddcc9bb2d7e329050a4a5b0945af82f6c98e808de42e8d82a83bc2174811bc8e3a438f21c401c4e0ea7072f03a18140c8bdf1c8d06128767217d2aa9c291ce9ec3b980f1807d807df813e0154c58f103ed21924112c5ab46520a2f7cb58e0fb743452f2c10e828e8743a23584c0e200715071701f091c3e0ea7075d81cc0b59207ca42928f2bc7fca07d043dd2159863888db646dda35380d58476706f50307d0c209742469bc8cf866d05b72b2a42d7cb5864a4c2b1a299c83a0a1d11ac260710071701f091c3e0ea70398014947fca563403dd2184117f722fa1e7685f425352e4c516be4c9b2d4c16a75166e5aa042c002bf8b4c2da840503a2c9c164c48ee472da1c42d47d2a88b4ca5a999be1299c6b7b923300a4b64aeb528184a0c24899e2551169f5164c0621431808ac1192f323608028612470f83a9c082a8621448f827b819dc482a42e52b94830921d051d0e8710038a83a9c1d77319695445a7226f823a1d0e88c8e6038a838b81d76073026340a068200a18490b3c0b3b0310a139419ae0415652a0387d127c871002f1171783a2323981c5c07300a050580057f0281d0e60976dac3b0f3eb349040143092269c09a8076a078301eb01ece07b62d12963c41ebc85252d1f329050c780501472da397d0e200715075f03aec154c13cb05ef880590d12be681a2d079942a90267813fe8e5b472f2397d0e200e27038a81c940e3c0e472d16817c082f419240be932160ba405d103d82bc3d5338cc9b2b7b92332a02d63c5145c10050c24851e051f028fc0a40052102b882b9c15d45a0a44d3813501354076a078301eb01ece0f4e43d2b3c74b416a28b4224966c03ccc2a984ffd6680b35e5a0043f301fa01e7cd9b022b107e182e9100c85ab412851a2cd9ca2cf3a2abc0ab4078c07df83ced0f7487c26cd801f69154c04014324879e5903c2f0e42330396d0e200e1f020aa1388a4c419e8b348d9b02cf0b6691154d67820f21669a0c248d164324967650cbc0f2f05ef9fd48200a1285b39658504475023ac08ec078443c335ed4af6007894787b5eb24d9c3caac22410050942889f02280114412cc096703bf03b391db48ed76cd803bb99e2c857c02bf13c010c921fed046f217480ef0d7ac076fa17c8b0989de69187669610cc59a12cd51669d8ff83b3a1e7c9ab66226d9a5a3fe59a483f6592f82d0d54e87a383bfc0f4563ce8ff83cee0928596942d09553918f6063c055387080b2e059950224d99483ec55548200a12851a2cd97e2cbca2abc0ab4078c04af01ee90f849e7947dba7a843c5638ce4e1e811981cb6a1ce4388013897ff418491a2c865e0797817c4fea410050942899e2986223a811d604b202f8909f049d41005104c077e076d23b5d08921fed934704014c5696589104c077e07772267a78b419e8154e59552cac16568b26087ec4324d90683f3164b43f0c12850964592d0f21078c03ec03efc080284a14309234590cac067a0553964c1155e055a069301f690f7487c242fa01924133c49971787279e5903c560c049fa396d0e5c8466038801c4844208e1f03ac830dc082a86512da3592e07eb58f3ac9601926c894eecec224100509428d164557815680f1807d807df81f690f7487c242a902678ac182f0e472da1c401c3e1e7942fa01198127e8415441f010850e742a9cb20c55540200a1285b1e688ea047581e41133c05f424b7093a830923459187c065e079781fb10be87f52154e58f42c7881fb10be806490687b0ab00ebc8e2e039237a9ac78b989827c1638ac7841686b7a419e8154c58eb43249587ac60c10010c22d7744583816100fc0d8e31c00c800831e4c5f828f028f8147e0aea033d02a98a5b458c12c641634da9068c7b031e1230c384163460f78d8c60f8958cf44cf530c83cd23cd90f40c4150f1592058b18078b21eec8f86609512058882a52bf2c60588782d0d850a9c884a1820021845133e04d004d301da40f00078207ab03d680f640f6a2c5222f3cb156067a05531614d17ae42850f3158a503cc22f5c154c07ae58a9330d82a952c2a96d819e8154c585342d096248b0fe07986c4ca2bf80be2deb20be2576624d8a17c46f425764582dc3418250a1478147c0a3f03d321e91882a412a240b14afca7220656060b0237d08dc9e2c045b02e99433b4ab60a4a5879454b815241e9ed50c0f5105ee18a91619cb0a8449507a7b31587a0c315a199c01e910f50b33f2bc5a1e991a9c056606db31c4825021a290944585507a7a11e40ab8052e46d32369d1a9c06a806db8379815dc8c1f430821a84bbc512550c790a92b0a01eba705032a66f2304f8055301924b08958821a2c8e5b472fa7fddac968710038a833aab1c412851a2c8bea05f7817e00bf205fa03bd03c9c0f6407dc03f201fc012be069205ef960580f44899605cd81700b046c88c45af81494b042482254ce23268192e06f251582353abc3529050a3c0a3e051f81f190f7caf0e439721c481d361ea80f4122c9912741250afda57f9428f028f8147e07c643df358305e1cc81e04cf024f9127e8e5b472fa1c400e2a0ebb0200a18493d50091f253927a092576083e02110894e793d5fdd0b9d22329118852504cf02d7c0b8032ee432701ef9afb88b3bac8504c90265015c80aec16c4435f235f90d828d4e035401ab01bfc070e070b8f6b90b9c55eb991557d74388129c9164e57bc16af061243908396c0e820b57459302c9caf9206216be095969140c8906057f093f8200a1d510eac8712071703a780e2c35cb178f04014309227b80c741ab9082b074143a121c400e244a72474d812085ddc2b5c4ef289e7072da7228543413840ac00a6a53dc0a07abd408c651bcec5b92e2d0400425028c650de48de646f3a35380d5006aa035301af81b0e0d86035e15e4d0910092a021302569acc084569cc904004250224d9105e0479040da2569084b20ae0d7c06d4688904a4034754d6a77b8f3e825031d940940868a435f01c201c36174204ad358143484387d1c4c8710071381c841c9c32a66f530b9eab6f5761443315db9173c56f445e7ba79878f95dac17375daa132c62b6a5840f3f6520a18f22274ca998504e76e6f42305b0d564c1fab9d226580bdc0b9b2b9d83c7c0a4a4a41431e0c54899085754246107bcaba281a297b32c495199c131300f98b33f2607130200f88869042b30326c4e72c7120c9c4495199c131308ece07cc599f82adc0f88a739905b0bd7ade905252b7dd7308200a1285856408bb0f163264d12d48482806f0b9b2b8515bd8ae10c97f079fa1e69882a412a240b078b1117c56fd431e0c16d0c8a31520753a1c401cb64807079b219611bfc8d4e06c7036580d9c0dc703740141016b605c66681014550a2c859802b309e685af95bd8adfab05b4753a3aa90e200e27071d039382dc4496c294a079aa61d931583cd4283cadce8b5f02e701939d7ac2f3c717ed54e431e031ec18fe355846f5a37b91a9c06aa06ef81bc81bfc0d7faaf70b9b2b44218f0287216c0032c237f91bfe8d4e035401c201c360e1a2b63ac16d1d4e8754475523aad0e200712071381c540e780e7b075b839dc1c9c0760039c05b8827975b161e3e16c494d5068a468b35539179e05e824b603bf8741a56ab079b35ac8ad1c86600335034bd1a7e0690464d923624ac412850ae005662545a1e7112d6404512d504a0434535a650aca05816b4e81e71159e0ace0348225690d30096b2643b05aa6612279c0cf00cda663b0d166b47233680cd40f374527834bd6388056e03ce2279e63141a291a1cb05a466f01a60a3ac1a42acd2d6830a1c85b00aced553a18f60c7f1aac237ad1bdc8d4e0355036d81bbe06f206ff035fcaaf68bcf2b0f85b1098763152199c1125498983d06079baccfc0f38cb661e6d4c3b1e7f0b9e063d831fc6ab0b7d746f5a326cb21d303c20ac1001103686a646a70357c1aecd19a1cac0e5b050321409148e13a2179e6ad60e8287444388038b81c3e0ea70398441c838f4bf78324d62183092396d1cbe8710038a83a9c1d760621466bc2b18200a1849ac760a0745032271829aa4aee1cb6a29243885617875f03aec1a5e866a856306f246a701af81bd60708070d812810c22868a6b1181a41904c476704ad35814186c8c465bb30c9a02e04822ab0f02f7eb02530ec77f42f7ddacc396d1cbe8710038a83a9c1d76e06a1c3e0ea724dfa40b8b9541d050e88871007170387c1d4e0730667f07214723a1c400e2a0e1f07538397d99fc15a9c7cc1494884f57ee0e828e87438801c541d7c0ebb09e5cc698200a1849989833382afa22819164f15820802861266260cce0140e8a066174a2cec0862679e0d14b322464d06fb10d20860571f304a043452155015540aab055701dc80f1407aa07ab81f581f7607de05cd82a98ab9a863c032481f65aa9c8bcf05eb83ce963a0c276ab6c07d96ae2a2f3c17ae1aac079d29de261dd553918f60c7f1aac237ad0dec86f846a701aa00d580db606c7836781aaf566617ad566a0a4a0bdf0d560cc3499280f9f618d9105c1e7489960577236d91b6e8d4e03540366c98983338262b0281d140cb33f03dca26ac09d207c1428521932193c1906aa755635132e42511d96814941e7485f11d2786ab0992839db1bd0cc1f82929560974aaba1a057721524152e0f9f43e4b208028f21f0699284c8047cfa1320133c0aee42a48f3a825035581099204ca04cb15584aad4095a423881d940f020f16079381e581dfc8aa60224cc3b822601d900ed0077103bd03be85dfa07665d09cc3baaae04a083082307daab485fcaaaf0774078d895a8c191555917fc06056faf068a64ad0bff878f54d58767226780a4a044924d1100c820021281a9068a8e057502bac0ae00ae62a90211301134089b02270227812ac095703b201da00ee2077403bd03be8128e52db27e434620aa4416aa0308219611bfc8dff46a701aa00d9c0d9b037802ffd192c0a17076b21490902c0516a6fb16aa28798658820021281a9f484710239023980eca0781078b03c6c1e4e07962a8503bf90a920a9703c423c3992de8866066d017ba6614112498768be7182dac5481d4e8eaa43880389c0e420e4e19530dc6c84a40f0e45478788825021a29a9a054ef42fb02fb821aec4104379235380dd10bae0940868a6a6a221988548855402ab02ab80ee40f1707ab83eb80fb807de025201a3809f054d942a483e7d0a4a440a99290f3a6a6b2442e128c267a7995482079f418450cb08dfe69180700aa638196108008dfe4380235380d5406a60371545884331530d0aa80fba854904a043453528d0c98065946ff21c051a9c0d56035301bd009f0416b086b952a485488556055701dc81e2e0f5703ee01f780948068e0292c31e8200a18490b0a0620078f03eba875410050c24d49a42c2818801e3c0fae03f292906875419611bfc870146a7035580d4c06f4027c0435c85488772078b83d5c0fb804a0434521558155c07de025201a380f728a47863d04a04345219e8a8a88bea05f5817d817dc0779077b03c980f280f6607dd01f941fbe04a504a7818390de48de7437a235380d540d56035301af80dd00deb037101c040cb0851e051f84021154c48162a2ab516510cc416b24d907a18200216a10b528b1785d542ec0c2304a04345350810aa80aaa055581558155c077003b901e281e2e0f5707d701f700fbc04a40347150ed147e5432079d250e9099009979e6507b96a13150c81e748aa702f88291c6e4a32a6a46909960577236d90db88d4e035501a980d7806e220b5812719e5c24de0a3c0520029082a98902c52da9901061168e1a1478147c0a3f0290815d80ae2536b4613150250ee20ee6078b01e300f5807d807df81ee90f848aa6291b94f6079dd4f9509280aa729fd210050c2489a7026a026a80ed40f0607b381e951e9c84499e3d04014250a1124133c53eb290414f98a7e2844ca4171c200200a12850892099e29942105011d408eb025903cbe86fc1d96929d4f6ca7ba53df29ec03cf81dff4f5e0ec80774a7af0471078dd3d783b401e040f32d3caa73153c845af94f400f440f4703cd23b3a94d54f24a794cf23435e21aa80e00701e90134b0608994a76154c53ab29e103d1c0f348ecea77b53bb29cc211301df40ed6640b14b6a9d4418450eca07960783b3c8d902c06bc46bd34ea10d540d56043301c001b8c05a946270cae83bd03c9ca7301e8a0942d3a007a383cd90f3487a06095110569c954e751df40796a731537d29cc23c1d82544415a72b42a329c7a3258657412850f0a87914f1634e09119edffe0d14d2c146a7035d81bbe06f203082307d2edc060505ffa1a412ed91046080284a142330233ca6e025aa080284a143b623b591dde88bb20951105408dc84660467825a9158c536d427104b12956d26aca6990b56080284a1695f27014a688844c03b201da00ee2077403bd03be80ed88ed64777a2a98902c412a045d94b64740e4415023721198119e041544b521388158c49ab050da14640a3009ff472f2e3351c4e06a4039f37fe8250a1700a5ce5308424a02a9ca66884b4077301e300f5807d807df83edd133c05f1961d099e0200a1285a6508827020a023a811d604b20797824e90bdd25ba080284a1690414c810824096703bf0e3164d2410050c24d31a44d3813501ecf496e1a2cd30c469583f791efe8f8f42f7022ec9326848002411299c94c0846608dd05ee24bfa1ef9a4461f1a0d14d2a3297601e881e7c0f4703cd21e640f408efe077f83b38154c412a220a90a8c3c5888be2978a35380de40610469b8cae8308a371c0dd00deb05adcfc28200212810d14d2d0696651e7843314b8d089252d01e770449296314b400f440f3e03cc83bfc1d9c0aa61d03a387d1c4c871643880389c1c5c0eb703b001d5a962410010940868a63fe211c811cc4f235a7aa1af11a6f3be60f2c47fc1e8f305b02f71aa382f8b1388353105ae3fe411a695cd479916be5202293394a92950c1285882a44160237225a9116c0adb2956a396d719a87100653c9b08200abc3960b68645064781d5990288e2e027a398683b883c58a3d03ceea51e844c03b401dd00ef40efa076b22a988254481602f70e9e4882a0656060b017b862a4526d98ad0400425021a29a4fc880e025313c8d1dfcb8f246bb235381acc06e803840386c08c81bfc0d210656060b147a00f440f3e076703d1c0f3485ee03cc82a9882543a7918a91205898acc415266012a2560b68ba64753a1c4074b410050c2484940553948f5134e04d403b501eb01ece099e0224827fd0bdc0e5b472fa1c400e2a07250723ccc38200a3c9c0f2c07854783b11016e4a4415182da1914191e0ea743ab21c401c5c0e2f03940396c1d2c071622150618640a548cd1dcc07d807df81ee90f8485f104cf01126911cc7424d942678a4100449a4570d4e0355037ac0dc4506d186d04a1690301700a43e87f103df21f190be24aa2182d92b75238ebc3a0be252171bd0849181efe0f6e582d86ab199fc12850cac0c1602f8926c91f1eb7a947232dd5d1c4e095b1b544a8883bd03be893643b5a1dd607e69e5b096703bf1268d0be3268a080284a144138105008e208ea047581d901e5e078443c322a98a3d2844904cf024e90e428e47438801c541d4e0e5f182d85a91138c8b4a1dfec7fc6409c16b834534754a3b88dfe4380a35381aac0708037a0ee5834854768702032baa3ae8d4e06fdcf25870d8181435141a29a3980cae464f2e0410dfc86a003540379860fc1a291bfc870146a7035580e1006f4034821a8060fc10010940d0f5466f146190812044c044d0226c089c089e03b201da00ee2077403bd03be8100c040604a393f210d14d18828cba345c0d300c96032ca37fd0e0286a806ab038680de850a7287a13f050990099604cb81d99154e0be727f05000832c21a291bfc8dff4380a35380d500d56038401bc00de80690435001839a1e62ffe192e058a705704004250343d908e2047204730239c0eca0781078b03c6c1e4e0796040382038128c04a6288821320132c099702b9015d01dfc8aa7289d94555a2c68b5f0e15a325c1bfc8d4e035f01701b4bc19610d148dfe46ffa1c051a9c06a806ab01c200de006f4034821a806f86183a0c22b801032c237f91bfed14706a701aa01bd60dbe061b2319c0b4c85d4163f061146ff237fd1a9c06a806f58369c1c0e0c36463393be80bdd3cd60c22868a468b8e0040cb08dfe46ffa1c010e028d4e035401aa81aac06d406f581c100d640d9b06e781ac00de8511f464d141f8186c8c6702d4213e021e41164a2288c9605f39445c1e0e85240224c97f8308a1431135f3dc20c228c36431a029e8673419610d148dfe46ffa1c010e028d4e035401aa81aac070806d381af00de84f2c2791a307d154e06a003483429c14be0be70787233688558dc6e37ed0a920ba943760bf8e3420d148dfe46a70cf5d1a2e05fc285383318192cb78a0802861242c302c38161e0eeb03f301fa0103c0c3a26fa0f3e849d217c64b7410010940868a67a4a345c0d3050374238811c811cc08e7025401d940f020f16078d83c9c0f2c080704070e004a0d2065946ff237fd0e00870146a701aa00d540d56036a037ac1bec0da7070381ac00d7806f4283ca1888a14e5088434d0297c1e1c855128540307d0990099602f71327c77f4181285241a290ae80d3a0c21068a684422fd80d34060c052f93c8d1e1c8aa705f38241819b4509002d4a1620177e8e9a43880dc6d0e4aca9a10cc39f343092c1680c428cee031b0e3a264fc18415bc4899602b90331c1dfc853e078722a9c99181e2217f6058a030722db90b82169a0c228c366833a2fec0c20899604cb815d05bc486684297341b0165e16a2087884fa05978c6b864b032680c22868a682985aa8183e8610469b819651bfc8dff46a701aa01b8e06e806f5836f816b60c36458f940e268141320132c0574077f22a9c17ce5042032c21a291bfe87014354035581b4e06f4030721a6a79a419611bfc8dff46a701aa01b8e0dbe05ad82c7c9f8e8b870b4d4fc14264013240994099604cb815c80ae837f74200212810d14844c044d0226c089c089e03b201da00ee2077403bd03be8100c040603b322a9c17ce4c9a27f014000a02486e243550379c0e0037f10c1d06584308a37f91bfe8d4e035401ae40da80deb06df030d9163e126802d3216a50ed88c6a04334f3c8308a1a29192c065946ffa1c010e0286a80355035580d700d9b06d381ac00dc406f4047d0285c0c1c8ed6434d13f980b52862902990dc6c76dc21980878cf4a076da241819b53f2a0c22860c27e4232580cb28dff43802b7890d5006aa03300331c189e062806cd81b881db6c81502d4a24181dac8866049fb3232630419610c228dfe46a701ba01bd64d02186d4fbf4b5516c5a152210010940844c044d0226c089c089e03b201da00ee2077403bd03be8100c040604a3825381ddeb6d54308a18109f3e86f2437a235381aac06e806f581c049a0442f40cb306114345218411a6e069a069d019651bfc8dff438021c050e048d4e035401aa81aac06ac035c81ba01bd606b806cd8369c0d6006bc0371036e81adc0a170577332601dac8565029213408186c85c002f713db80ecc88fa055382678993e0edb4299213640c52043c0b530d16432b13d4910cc0aa620951205874f0306d662b310541a0c0d0703228c16d1d4e8754475521c400e240e27072d83ad81d8e07602403834bd1956351e0c2285a9424e224dd0c52047e4246214e852f4136429941a290cb08dfe4380a35381aac0708070d81bd00d20cf3642b91327035141d9909140aa704cf0dea814fe3b7a9938307e0ccc0a5f264f8f0e8292813e074aa0552292144f1080104499def068a43082307d0d3406a00d212f0e571b8b5783452345c888c1001094084720473024d877f427fd1cb6872e438801c4899128e67056342d58200a1285113e0450022883b5d1db488960237238e91c7687100389039ac1d4e0e67088787fb50af00af6051b227f850dce7910edc910f427083a9d6fb0286e0b12169a0d540700195d04014309216080b0a0586058702c3c0c400774078d83d680fd0081e061d02e6c9be8851e051f028fc0aec0571057382ba81f0e8f7742a90267817bc04a1460b1391c9cb24a5c2533937c09d560fc6445d9381408dc88be0467825a90e4a87264727a1c400e240e2e039083a381d6e0e9e075301d84127c893f49e593979121c060402f0818291a1c8d3f02ee02dfd0c944eac060f33ab91a9c0dfe195d0d8704c397788e9506f2825021958182c0b5f2731a11489cce4cc3449f224fd0e4a87264727a243811de07100389038b81d2c0e9a074f01d840b800ba6046fa22f89cf24e86060f21bc91bcc8d4e035401af81b0e0d8604c3ce6883452345917ec0bfb05dd219a81a5e8d3f0c4721a41130e8709435406c4825021a291a2c8604030281818178c8ceb0697a1a600d208708470ba35380d5806c20360939904ad41c856eae87109c0d05fe12ed04a14237211a4119e164e3be50d1645e33340519d606501a5f0ac6022e1394c9bf00656060b4e518324938ec5abc1200127e8721472321c401c4e0725038f01d30882c77ba0c78377503e93388d12d60ac6022e138ec16ae07e166fc138b07e341d051d0c874443880389c1c5c0725075f01c780e7c07300fe3a4f2c140c851a0b0304a0463d8d56138360dee4355071ad1afe0bf62d734a5c05ab81f856ab08deb437b235380d500da606d50bb389b3c8f97438801c841cb60eb7049f224fd140c8a074487023bc09d209ab053fa14c919bc06601a1f07259bed0d166553a174099e88e3a471db299d194e0710038903af81d1f37ba654d330e09000601932b04a15c054d13833d02a9c0be2099e9bdf064916af0b9b9bd90d2f46030b7e8308b35950c78377503e93360c9b2a4dd945af8da9d70528c460379262651a9c06050567837ac1c36e3fe0940868a47e330ba40fc2b55846f5a37b91a9c06aa1767036981b6c06f206bf81c281f2e8a8f0292936a0183c8605030301a4112b48698055d025ac15dccd9e42b301c401f0e8721072b0396c127eccc34b52223bc1c9e89ab0274214c91c5c08bb033001d842796d16a17ec49954240136790e200e56072d85a9109d08a0f3d2f04a1468b21c941d7c4d1344b53330d0c121e2d5d710d16617481f856ab08deb46a701bc899b0872543932393d0e200712071703adc1d3c07612666a87b82b902bac2d888d7e46bfa1aa00d540daa06f70d5600fc2852505aba1d051d0e8744438801c541c5c0ebe072383aec0e6013cb049f21a21140c890e066f013a453fd33641f8c9bf50200212810c22ccf10b550442c0cb08dfe46ffa1c010e02c2a346a701aa00d540d5606e381ba01bd6070806ad836181bbc0dba05ad82f699a568bf6060b9265511de090607cbb34d467aecb63590d212e4165e05a2021502d1c186c881b44dd041e83452345c1a6e0d3a0bbc323601f0eb7aa03e922a3d765c1a290cac0c1e57fd218100c0a096b254881a4194ce0698055f014949a1e4d13438801c840eb0093f6661a194811de4d01422909768250a1c940e9c4a6b12d50611445d811b9117c4d02061b232585bc48660066383e5d120c056093310b2f0b8d0d164392a1c991c9e87100389038b81d1c0e9e03b082dfd178c86004301046902e8131d6645c5aa899d885fc0308217a253541a29462c91080250218450d7c0dbf06e381ba01c360b5b266d01814772a8c1e42e222fe818ce5e360bd0e11216bee0ba1a2cccc34390a1c890e20071203a703af81d364ccb0697a303c19d62f1a0942866a05dd22fd80c040c1e44b521812535c4308250c19e09946f41a154c3a78220a904a898acc9c943228c16d1d4e8754475521c400e240e2703a503ad80e64074602d713299119c046802348236c25760a0e26ed04a1423727f1e4e5cc16d60b48ea74352c2b3848303368854d0c2e0c0a8c5e1935323619340bfb705904004250222681136235e0940868a42ab02ab80f1404a4034743cd82e032ee85f3c2a682e8163082e71bf68250a1c949e6c33680cd415920a4b292e152e054903e6331f87d34128198f61a2a19b4170e5e383b2f855502aac0aac0aae025201a38a48529b85cbc38e9252e0612471d21c791c7c87100713838b81d7c0eba6e814c610d130612457f82bec0d10868946771e26833c0a878335494382b0431182d082a98987c4c4326259314898740f764523931300bdc33380d5649bf828f028f8147e0f8647bb2bc390bdcc56a10cc446f4370a35380d7c4c39457511131d0442f3c17ae079e661dae9e13bc426580f3cba0805f3c27fa61ba21980bdd256e84fa079e44cb02f5c0bdc1aac18ad0cce0667e0f8642928f418892a07d147cb2159863888db646dda35380d5806e806f5079882e2410050c24c27724b6224fd127c8725439328af9123e07100389030dc082a8e5b072d01084b59c1c211a9c0db618e221598667e1f120c0a0acf18e2236d91a9c0dbf06e381ba01c360b5b1c7cbb95a5fd23ebc1f9d2c6e97ec8f5607b54b1ba02204018200a12851a2ccba7431e12eb10ab0055903b883c581f7e095e25d781f696ab08c7f0320837ad1bdc8def437c235380d540d5603560e52c1b340da606db038181b2e070a03690355c0f948ab7259d92f050e428e464723b2dc00e200e27038a8387c1c6c071e072f8ccfc08dc8a064217046a8200a24fd127c88ef02410247c0920041543e82387d151e31c443880ee310acc1037464d81416214c1005796085d294db37a94392238b80ebc3e9564070401430923459221614390b5512dfc96ca865e065f01a580f2c0c3b06938dea595180721472321c401c4e0e7f03a701d480e3c110c1d02219618548840e048f837f985cc85e446a702cb80c080dc703740307916b6e046080084a0444d0226c089c089e032c237f91bfe8d4e03540cf5d1b360c9b02af0a178390a39190e200e27073b01c7885524aa703e821f090accc71296c48f169637326f3a6704a1468b329a99636855802ac8196160b6396006ff237fd0f948d4e035402adc1b2c0dc7037401c201b360b5b259d92d200fa08490217ac2a9820021a29638885660567814140f8486905c6c1205508dc89b6045f4b1a8200a1148116e4b2d020aa429d1c3e8490038801f41206eb1c444d581598b5b410010d148424048f8206d127c89b60390a14310a128710064d814151cec069042b490aa463881f4292dcdea6103685980b8d4b1607dbc97fa58721740962087ba445d910542384408d6fa6dea6954404a1582d925fd12bc07ba445d92b75882a0e1f4388b2b94237412851a2c8bef02fc017e40bf407f104af81e891fac899e218903f6d154e4a9103ea32b380f7c8524045d92a8895b885d0220a8c16c08dccadd470fa1c450e20071203908396c1c6e093e57870247c23552a98200c100508e08e3a471da1c790e20071207138387c1d1e0e4605bf224f91656d72e221614392565217a2152410010c22868a655112a6160b6056605678e5850cb08dfe46ffa1c011a9c06a80355036581b8e06e806f581c201b360dbe03710141416b60690640aa26d8136e081b458f830d90b342e4f169f05d02c5f49bf472fa1c541c8f2a6e08028ea743ab21c401c5c0721038b024fd127c84826b974a9103ea2c7101f36b96144830457182dc19e00920093e42f227a88390c16865354128194fe256a0a4927260a48045c023821c791c4e0e46049fa24f9123f258e0cb0856806ff22bb91a9c055e0ba11d33830930a34279605ac482a8e050344410051c3e074e0b92041589960749885b841fcbb2412385e3d0b288548867a593304a1471d21c790e200e27039283918bb8c1005949a0415652a8e1f8250a1d051d0e8710038a81c941c8e5dc6154e534a080287214723a1c400e2a0e1f07439e63848fc95982e8c8ee8b522396d1cbc8e5f43880389c0e2a0725038f0391c82f418491a2c8494215222f3c17ae05ea046b126d4945c8c3f069581a580efc07ec4292822580c92431291b904a1468b217002d54431224e19288517de0ef703f302a9877663d08911949e303c801f841ddc07da03f4ae9e074f20aa602929038493de8c8f182da3a9d1d5487100713838e81d1c0758072701d1816bc4a0503de222ec700478b2080284a04250a1a290cac0a0f0b6002569937404be060f2db5912d48bf6068b81a60193608ba03291236008dcc04716ff3d99646691e8062b43338224a81ef1667e07cc43e222adc0acc50ea939e8ee603c601f601f6e8aa6032481494112c3cb043a0a1d110e200e2e070f83a9c0e6049bf199f927183dd42a980c92452f1e84495784b52182204f4128508e0c03c37c707c2432c2ca96457c3d79451606490292c9428200a1849140cbfe1140f06491ddd04a04303126d44ad41e410c9326ce12d640ce8ecf05f292af372502f8c96c8200a387c1cd60415427a0a3b87332399d0e200712075381cb860b6281e9344099e20190e3a438f238f90e200e27071703a9c1d7c0eba182db81ea188893f84cf01492179c24fd855c2eee080284a1449fa1c850e448e46438801c481c4e0e1f039281c600e52071e2159011b912d48465020aa138a16bc10050942b15224b7026787038b732049f224fd60b684820755210551c4e091a612d305b455742d6093507216209c27c9bd5909f0127c893f4200a1285091c091f0d5637928200a128508e09065071d210550e2008fe6653063c769d0d37195f048e85d1055e71e704014250a149491ec4942246e124f1154c04140475023b80f2485901e5821d090e240e9b1e75a2ef90c000cd73d1f040143092269c09a807b0646705018200a184991b80aa62491216140b0c081e061d03f1916aec03403a0a1d091d0e8744438801c480e2a0e2e075f0395c1d76073009e585df4344c12817db63152077781fb80fc40f5f07db01e441fb40b9b247c0e07c0f408996199c112547a0c315a23d003e691f4eb33f1ff281f151ef48a3e02b302adc8ece0aee46db236e91a9c0d56035f0371c0dd00deb03808256916b6e41a2dc4936b824904014250a227c08a0077842e90f2c120de237a0802861245ad216b1164e0b2602ce02ce895bc10050e828e87438801c541c3e0e47049f224fd10be591a0c248c3e07978fb6c7ef432bd1bfc8d4e06e381ba02ef08b5b03030231c5c7477a8657cb8dde5842a9a461418450de486f446a7035581bd6385d43808319956742f5e413c17b83558315a199c3fe5a424922588ece48b745fb920e190125d0a916ab8c4195f48b005ffa307d0de086a81bcd37db2e8507ac03ec01f691f6e852502f9017480b200b5a43a0a1d11795e0710071701f411c3e0ea70398015240acc16a4450322bb984d00ab70f9504a04345219309106856802b481a411c2e86ac0360c70f8250a34590bf205fa07950257c0d240fd642f93dae8308b219490f20c1f5c8281bc92d548c3646a70f4e243a521d42d80065864131ccf8302818450d1486905beba1c251c2c8e17431901aa01aac06ac037481c380dcc06c18e2504a04308a1a290944485346a701bc81bfc0c1f432c21308181c06905beba1c2518cc06a806cf0a2e8308a1a291bd60708070d85d08186c8690460fae3e4b55418450d1485ea060b91d9c906448384326019383a6ab6d646a7037ac0e100e1b061b2e3e4348432bd0e029d3346ab02d7c0de8e0a60ad005690c4705de11a9c74d60940b32088330606130f0401470f81c69b56d2092226c1281181d1c3e6ab0966382d70b5f68d905690a290ad704f3c73487332399d0e200712070f83a9c0e5c3a077fcb412a2dc50a3f71b5132f13ff068a435321aa51a9c06aa0379037f80e14061062850c1f86a701bc918cc100511761e2c4233010552576139913ff04004308a2c18160e169a8e168a8e0575015c015cc0a9a02a702a5c0a92475e03082307d17ec47ec431e077a832c51f8d133e07ac07ad83d9c0f6c47c507af22f7de36410050942c7d344130259812ce0769077501df88f8a0eee45ef8fa587a103ef01e583bbf8250a34598f708aaf02ac015640f180f5607d781f601f7e07d043e531f118ec31e920fb4867805ef83368773a8d0f475ba1c401c3e0e760753909a0543c23580a4a478d23c811eac8f6007ec07eb47a3a3ce11e9c8f468f6a07e7479d83c101e387126c44d0f2107b203f203f598f391e760bdc1aac1d0386ab07a0c39f276c7444d716f38c40bb5acc7c2e02065846a701ac41b3406e10f59311bc71f111360b040f5a23b207e182d0822588eee478743f301fa2389d1e091f568f9e5e3802f7df4ac12851a2cc77942fc817e812be069205ef88c65ed751d9917bef41a080284a1420a023ac08ec04b2079781e251e1e861245ef819e085e21ff7104a8e1a02a2d1d94250508f1db1c128a145d11340cb0b8c4716f475f1c2238b7863fc4828308a1bc91bce86f446a701aa81aac06be03670371c0dd00deb070d81b881bf40701032c232bd0c780c4623a3a30b888de321e08008611638ba267c09a204d203b481e081eac0f5a03d903da80f508f4f428a01e9915ae09e7052311c91740e8e1f471321c401c4e0e5b073d839380ec005004b7104f2c0b0285610533c20a868b30c9186820e5b472f25b880e200e27073b03af80e7c13cb20fbc35f8308b1134186c86328e250bdf78f304a06387218188516256a0b88b8f90df80b5b820021281884c450822aa11b480fc207ec07af01f800f5c07da03c803f581ddc453122cf21bc91bce852506a701aa80d7c0dbf06e381ba01bd60e1b035e024dd8dbc455e44ad2215c0850096b206921719171e857105adb16140bdc0cae431e45468250305b80980090f2337a25f88b140b3645c7232b937f8454916b746c244cf81eb01eb60f6703db08a2c8b3c8de7435501af0126ec5b905ef82a980c92eeaa0c9204004308a23588cc8c69d42c102c1c0b080eea03c703ebc0fc80405020411a7c0a4a08962350a1bc91bce8d4e0355035980dd006bc02e221719126e8606223caf255147d15ce4632441a0fc5052003210658a2cf210010c2286f246f32379d1a9c06a80355035980d7c06d406df8371c0dd00deb06df0373c0d78049c449bb19b109a209a602020203c0c2a0c2f027c01281166c466f1e4aa25698514847a04b7812d8147c0571058f07b5d14f68b5b4338115242dd412810980097e171f0611487f914c1195c868162a92189819be30da09428d166323215600ab20ee603c603d581f5e07d807df91679112c0aa606f3a1aa80d7809374487116e40fa0867802a2239d91cee871003890396c0e22075478ef04004308a13e00a4a0896231221608160e0584077501e380fc80fce030a030b88c5286f246f3a35380d540d66037401af01bf40937464381961147c45810b8d231903f1217b80ba4059085b304004308b17d909a204d203b481e081eb407b207b501854185e0aa622cf212850de48de746a701aa80d7c06ce036a01af01bf409374643824380cb08cae451f028fc0f4c87a44f1c0bc392dc40e5b4f5a01c401ebe8e7622a4b12351a7e096b093d38cd82e0116790de48de746a701aa80d4c0d66035f01ba01bd60708035e01271126e890e02f7116e48bc245ce43f4452f8250a345917de05f802fc817e81dee0f2a04af81a48154c07d45ed7219e08afe85e4451f01d39862a1f1a154c45be4250a18491a2c8c16032f032f81a4e3e955de923add12b6071003a701d48ffc516dc8b58b3381c2b0c569e2b412200913157a62b43b551e5801de18afe8a3e051f83b6973c8a7790294c5a98d560e7c878f8040062d1a243c0910081b447b07c882503157912b48489023c87c883082307d0c0c06050bbc235381aec09376189a35f90d8086c1628e01aa01aac06ac06b381ba40dcc0e178a5104a04308b157909801783171f0611464b9152537f830da0800842888f304004308a1961195e8c46115821938193417bf4633010a070bb11e60de48de746f5235380d5406ac06b301ba00e1006bc06dd817190b88bb5d049ba2bb90acd11e60c920bdf8a5f0b262ab71fed11bd0400425021bc91bce8d4e035501a980d7c06bc0b72881b83832d98e22341a290de48de746a701aa80e100e0e034821a64e2ac1a2946328c9a854f0aa6030306ad47a229aac1cf901f316670315a1ff28ccfc0f7887c4451f82adc0acc0caf457730a2819361c211b6d0521881910ff0d0104014309216140b0c07d80d5b02a9a174c10010d148605118c81a4116b60d3702e3232bd08500a3e029084648200218450d1486be46bf21b051a9c06a80356035d80de406e0070b824dd0c208857059b218c80c0a180b195d04006270a1af91afe86c146a701aa80d580d6f06bb036980dc206f203548385c09388937623781841183e977b2276911340b5285a8441d0215c40dc10010c2284d004d3010100d1486050bb701a4108fc8d3a034d0a5e8200218458898446f223ba267c09a204d203b481e081eac0f5a03d903da8101e44b75d2ca1a29154c0525225e10c4d093886f2423c835381e9e8708066d017b874f231520302912550d20b05b434c305a86bb21af11a9c06aa06f39e62860fadf550de48de74487035380d540d66036701b501b8e06e8035e012718902863c0553012810a4a44941d039125c12b4b4442246b05b812fc07a8473b228bc0e2043140f4d047907a7a17b9cf941c450e240e772246a11e41e9e85ee736304a044ad2d11082dc097e03d4228bc0f4c8678056b8279c2a341485d96c16a50cb08cae451f0148488f20b8e42d88b5b8250225f82324184588d6444d060fa16a50b508cae4627445c820021845160c0b07169d06114345311340b5285a8432c232b9147e0c4e222e0184186268b6a069b8dfe46bbc10010de48de646f3b07381a9c06a8035501a981b7c06bc024e304b810742c7e0bdcecee18fee9de0dc48dc64355035581bce0d7a883b0e0e4707a1aa80d580de706bdc41d8200ae3603c702f0e472da1cb91cbc871003890389c1c3e0718039481d30885404154233013d008dc9fc70959a28688b441389becc26ac285413a4503417c9931437f90e00870146a701aa81aac06be035e01bd08626307e140cc268140f0bdb7db7095a42b40aee9cedc27a82349fc7871d278f50e200ea760b7416b2ef7061147e38435d2d5630da770b07ae112c3f5e0c92305b43eca3a9d0ea88eaa43ab22e780e2007120713838b81cb60e7b03b1039dc1c9c0760038b04f2c87e207c961f905b88a48414861c0c100509428d1661e8827fd135609c70270810550f728a3f08de219280c9c0fb661ea10f6515de0ada02b6034bd12d48cd606030d3e868b216050ac40d2f433b43d282bc819e0124c151a09d209e703e0a28f88ab418498682437403eca2e78874684e904f5813d813ce07c1451f10eb4875c0f3a44cb10d611cb68e5f438801c541d4e0ebb0310a1888864e8d4e06db0b301152e43a60f9332a687530401430923af933da1d8227960be70b2f432589e5819b00cf01a1a0c248d1645032396d0e5c8e5e472fa1c400e240e27038a8387c1cec0ea7075f01ce80e7c0e470b7105241132e052121c2a4f2c86be86760677834bd0c42c2d386c707c961c083ce917cf094a17ae0877054b8b3011b6c86dc46dd235380d540d56035301af00d6d078686840f3a44cb02e6c86b08e5b472fa1c400e2a0ebe075d84f2c0be416710344a7fdd0cd50b060ac404e40535a15042c0c345977488cd60697a2b680b028a66150f0a0753bc82819864809ab03e0a13a413d604f603e4a28f825760a97166021ee51b6c8db746a701aa0864e8d9b0326050a995343378200a18490e4a8e4e43880389c1cb60e2607550f1cc503c1849864c8e1f471321c590e200e2707170396c1d6e076003ab0281909ec062142fa16718a4a915682fa0de1a12941849140e8a064b872139009ec4ada82d6425118540f3a82a482a3c1e7487c9444b817d1cf9c1c401cb69de673fc128216bee0b60e428722438801c481cdc073a54eb43034390a1c890e200712073710b250e74a9da1276893f42470247c73ea844421742387d0e288561038801c540e72073854eb1d48127d0c96186d163142e942e1873b239dd0e200712075bc2cd861b22cbc2e24166040dcfa585abc10052036128608028e1f03a701055123e17961c74871e43880389c1c3e0ea70743041b4f58500b020dafb6e1656211e2c521af20a48045c14370612468b23a9c1d7c062143370d2f83aa03afc20dae62e2c52377a1a2c8e1f075f10aed73ea394142b1086012f7418491a2c8ea7075f018850cf234be094287250737025a9654c052802470dab029b41c41dd941179c09c3a9c1d7c106d2933072243890e9b82c00ca9937fc343a0cf004900a8938000de504901bde371f832c21c051aac06f43bd506114345218600c32065a065b032dc19740d1e068f83bec1e560f2e07b583ef81f9e07f0061381a32144c41b50894457211ac096b7ffb424407a321548742f09fa84feb7ab5953239391c4e0eaa60b739db7039426384cd426484cb0721494bc2779bd086ab072fa86124390a391d0e48aeb8438801c541c5c0ebe072f81d7827960a0745032e0f8344410052aba184a133c05f1703905f173b7305b4647819141d4e8eaa43ab21c401c4e0e2e071d01c841cac0e5b072701c58654c052584a137d008033838080104014250a17c472de093f449f248855e988421048d0216c3f9013a2092841ed454701524152e0faa43e7307d211d42f7c7362e7ca847086066dab04a0610f85b0509428d1644b5833680a4a420a1d0385c391cb68e5e5dd221c401c4e0676039283af80e7c0d2f44b525b88279605622ee7305b4753a1d511d548eab438801c481c4e0715075b839dc1c9c0760039c04f2c094096c14250a25ac12d485ee808b04a1468b2387d1c4c871643880389c1c5c0e7b075b839380ec0075604b525b882796305b02b601a190b02867602b10d2f85e782f5c1fae864918ad0cce062a4f382828a0aa683a904a060ef825690d7c8d7f46a701aa80d680d7603548236976c2ed360940c1d7060fadf550de8897e06ab01ad9da6c1281098004c276b1052520ac10688838eba0742f71aac83792379d1a9c06aa035301af80d78e11a83768bcf05eb83f5d7db6315a18a90cce0837207ee5ff29059da9fd068d0b8106ce17be05d1059b86ab07962bcaf802f06061b8b2307d0ad0416e456701bc91f1c8faa46a709de50cf006a60ffbb05ac17be3f5e2d8212820c92305b47eba3a9d0ea88eaa43ab22f5c0e2007120713838b81c740e7b075b83b1c1c9c0760038b04f2c740e11080250a1a980d7c06d406e381ba0217c84be04b5305980fdcc16a60b5905b8663c0faa4250a34590bdc06780687219a81a5e8c0f056d016051a8e897a02382172823741281130c097f6fab145f08011df259d5211700c9c3dfa080084a045af9047011740b5b0237218186e2c88be04bf817156faa884f28bd057e0b7121c951c9c871007138396c1c4c0eaa1d038c16c78ee0a06599f83ea909d20f8e42b3058cc53dc12810944096b046b0149481a4840045eb904940fdc85fe0e14018410cb286f246f3adb351a9c06aa035301af00dc4145f0200224dd0b5288576c4d0e4e4713838981d543a076e410aa6822d061242c005b890e4a8710072d83adc7064281a1d4e8eaa43880389c1c740e4e386f04014250a17b862a43a072070903b960b68ea743aa23aa91d56871003890389c0e2a0e3a075b81cd81cee0e4e039901d800e70110c04b524f2c808a371647d5215940acc0f8e4467811b93c5808b702830105509e828da73e4315a199c0f030667e07ce47d523e3908f2055c052fa15982d78369e0c2485800b7121c950e4c8e4e438801c481c4e0eb707550c16c0d10b8365c2606899ffea18f0819c86491faf04a1432b030580c920f5e03f083f581ddc079003ed01eb80fd8409503f4a17f8814240a002928c16d0c8a07bc4753a1d511d548756438801c481c4e0e2e071d03a580e940eb6072701d180e2c096a4b71016b8740e403c45d3211a00c10409e08dd0a9a808516aa202086108200a1958116c0415515022cfc15b60ade065505cc8250a345916be0525182da2a980c8a0ea743aa23aa91d568756438801c481c4e07150717038e81c7e0e5b039e039ec1d340eb703b1039681cee0740074f039380ec00738038b025a92dc413cb1d03844300bdc4045202f078b011be846e445b82dec16f405bc2031233680cd4f07260b48bbf469f2158824341005094288be02630233c08ca04c404c7016050f8889ef020aa16803c4889ff459581799141e042104e3834180ac88600177f0b2b107a07c4854fc01c82382421200ec5bb601b4415d1bfc8d4e035301b51247410050a480470446fa22d808ca1056463291524a7b05d202d521d051d0c8710071381c940e3c70e208028ea7475521d590e200e270717038e80e820e4e038b016a92dc4059e0238222dc20ac15b00924dec21176163142be0a1b8200a18490b588741474323a1d0e888710071381c541c5c0725039603a9c1d7c071e075d81cc02dc4333f09e58237d140c86884217018e84f7c2a987c3085491fefa19681df60f2e07b583ef81f9e07f007eba2f6c64c43e9618ad0cce0769e3cb003f72cea90c9c0f7e4292010050c2496a445032271809c4556e0bdc3ec61f740fbac7dfc040143092ff3d0b0a058603ec01f850fcc07e81f4b06ad85abcff31112c0f5e7a1104a1468b2fe947eea8bef02fc017e40bf40ef7079503d9c0fe2095f034901a501facbdae429282d7c7f6e3f4965570612432b0174479628b3703a0a1d110e200e2e070f81d241d4e075a039802e59667e0a06431c0caa8250a3459155e055902ad03b980f1807ac07df81f690a4a068a42e00f56d16be3cb043a0a1d091d0e8744438801c480e2a0e2e070f83a9c0e740ebb03980ccfc7c420a0643e1213a40acc0aee46db236e91a9c0d5606cb01b380e100701028a21961195ebf5c0a093f6c43db03d797d2c3cb11e5801ec15e1ebf4945c705c01fb20fd690f20bb551fa48f2c053381e4a0fd8be955fa483aed0e2a0e871e580a6707ef4326c387ee4520c22868a5fa48fd2c1ddc1aac199c0c5680a4a333f0b522e7c80f8889ab1f8587cc9f8d2f3ddddfc10010c22868a4379237990de88dea46a701aa01aac06ac06b301b400da80deb03840386c0d8c0da70703838680e020dbb032c2fc802ef00690455f070bc15dc8c3656eca15980c620c66064d0602908c8840202448ee50bb7c1845159e060516ecae3e4188c8ac20c22868a4d560ed546670315a1e580a6700a4a333f0b522e7c80f8a89ab07cd2159808f2055c0577236dd1b7486a806ab0369c1c0e0701032c2fbb829945c052ec406f246f32379d1a9c06a8035501af81bac0dda035801af0174ef4ae0efc3d071ddd0caf462301a643334f2e40bd83cc37919099f03b481e081eac0f5a03d903da80f5c88960292817007da03e9d5e58217480e828e8643880389c0e4a071e0b71011c1116e5d661bd486ac06dd86ab07736333818ad02bb9667e05660f4d04004308afa71133e04d00268813480ed2078207ab03d680f640f6a0407830bc0f5cbea544330fa810de48d4e06b301b381b7e06e8059b0ed5479600f5f4c4ca2b3c0c0a112261f509f74364a1aa81bce3b4f1daa8f2c47960299c1ebf3bc00bb005d102dda3e9142f63cb39f388d168309234591976065e1a1f04a05f33a17f8183cbe324b5aa19000c7c0deb437b237b91a9c06a8035501ac41aec06c20364036d81c0c070c1f13a359c0d740d9e037001ba41b2e06e50385025b80ab8edf60e828e87438801c541d7c0ebb09e581a210d128ceb3c5b040042502f8d11a9c06b106bb01b080d8a06c806d3036d81c0c070c088325ad50c80063e037b237b91bde86a80355035581ace06ba06cf01b680dc006e906cb81b940e1406d205ad8edd009328489040daf8e47c768adf025d02af876f8e02615dc85663daf0666433422af809b03b4c15dd0deb0b5a8196108008700435501b2413f6a2e444ed013b06f9a84da1037068a46db02bb90d423bc8464d16ae830921570157607ca43dd2336814d68d0f44e71e918250a34590bdc3d3f1ea08f5147b368a9a0bb005d107b3abdcf1e9ea15600ab20ee603c601eb00fb007d0433c0f790664a3df343a0af7c10e200d7646bd239d81a9c0d560543a37ac0d9404e90b5a89fb9e588f2c067583ede0e828e87438801c541cec0ebb02a22343d121c0cda024ca11e43e54387d0e228710038903adc1cee0d0f42a22198019b4090e03e5211e40ab8049946bb235dd1a9c06a803680369ddc4412850c248d1645f7817e00bf205fa077b83ca81ece07e603f88257c0d2407d4433c0f6c5664a8e1f4388a1c590e200712071703adc1d3c07560687a2f1919ae7a427b5c8b5f02e033ac832b03f6d0ba43cb042c801d050e848710038901c941d1e0e9b03ac82df90b7ca24e0e1e865287eb01f69e9ecf6601fac07da7a2306115eb98f4f51dee0f2a07b381f980fe207d44d5a81494795e3cb11e5803f6d6a7ea99c4b55232680c9c0c97037928ac10f7c989946a7031980c641e3d0302835980dd0385d05c7a1191117c042437c504014250a18491a2c8aaf02ad03b980f1807ac03ec03efc0fa09ab502928f2bc79623d5b42e90415416b485ac42c902cec0b3c4ade0c228fb75a9faa6711934064e064b81bc92d5487ba46a708ac11acc06e806f581c200c600c660bdfa884170ba042408c905ec02a70f2cc79bef2a21eac07b27a7b0fbe03f801a29790c8d1b069f8f39de9bc386dc7ccf4290de486f446a7035581b2c07011de90a208451c3c791dd53d228200217a817f4047a1c232d3d5175c84190213087b9e822c56876aa3856199c02d7c77d23c56199f817006a7e86585e0601938192e07c042821f0d87d323d780fc20eee03c801fb0356af41a7a0885fe2f4919be356b3b55796306780d563c7b9e7c83e991ebc07e1077701e400fd81ab519310c5686670f03277a4089679ed3b5579612882199c0f1e47754315a1daa8e15878ac3be91e060f2c07d3c1005094288ea0477385884cf81da40f040f5a07b501ea178fc1eba664af1de0800861142f6015387986899f0268013440ed2078207ad03da80808080f03d421eb979928642027e2df7c0d9296a6183f3c95044b01841795e05fe1e580f5f825021a2979720c1f43082e1890d4204ba087fa5ae857741bc90de88d4e06ab037ac0e02f2820c84176173ef05d173e905d22ee1074143a221c401c5c0e1f075381cc1e3bc17b00a9c1ccf1e4f8f2310de48d4e06f5843fc32c410010808080f1e4a818412ef08d4e06af835d810f65dee0de48de746a701aa80d7206b0035e0123010f624de0d1485ec02a701841770e8bfe2d933bd21e3723bec1e5c0f6b07e783f5d1f549aac1992819e03fee209578ef04015e3406128200a18490a4a16a44503213d813d6679e1d6eb8de1d7733381e35a8a2ddd5410050c24bc5f42c2816180fc287d24d5b02d5d0cf007414efe8e878d560c56876aa38561df48f158356a3c485e0607a88200a12850c2488ea047701e410f1299be02928281909ec0621466b82c985df410050d149ab51e0603e990a4a16a445032e7c813563b6303e4211e40ab83c19034821a6078623c2d5c1da2c9809ca3bc916af06601e09a14c924c0379a09428d164687a700468c40eb743ae23ae90e200712071381c941d7c0e7a039f025a927960d2f42b202b782c0c1c210e148d4e0355036980da270a60cc0066a1ddf214c90c080da64e668c1e8309219e0665c3c020687a1a2119ae0aff0310a13d85034100509428612475ba1d710e2007120392839b81cec073a04b52124866fe854444f5813d8149e84154310a336873d0848504e782bdc537c10050942861242088227c08a00eee476fa6ad40a4a16a44503213d80c429ecb082a8271811bc8778476ba17440bfc064e68b704a14309234591976065e065f81df81e5e3bb11f570431082b068a434821c210e148d4e0355037b82d6a441a2dda5c0653381de20c248cd71c1d818851676326545aba38b80bb20750178d09ab0a6506491fad0eb71a1d0d0f475ba1c400e4a0e7604b5215b0dfa410050c2489a7026a01ea5501e140a1cb68e5f438801c541d7c0ebb09e586868535a9cec687c157015760f4f43d22291dcf94181460fc79f820041a2908f2055c05772ee310d320c9b04df0532834521a410ccc0acf05270a5f82f6043fdc314ece8094086104bbda12e40d7888da43550d6b833401a290c0a0690455f034ed15dc89765da53b438200212810d14896f023c825b808f0345d060f22bb9103686a117e381a4113ee8d3b464d84e082a482a5c3e441001126e849c421438478345218140d20869c195f1aac661b3b4d449ba5c546b5c1d051d0e8710038a83af81d76e1423558cc967434ecee173e11b213ee97430a5d0400424ca25d90850081b5be9020d84fbc100119360c9a02820116916b61ded02011ed79d513a54837921bd11a9c0d56035301ad80940846c446d2e2f50972d3d21cb6b97f0d133ac61d748ec290de48de646f3a1bd11a9c06a80355035580d4c0deb035c01af00d6c046c446d2ec3c763087aa6ab1040042502256974b2097e1beaa1269152e041a08fd040042502129075c2880f717b040042502307d0c20bb0242520eb85101ee8920d14baf443d5034686ab08deb46a701ad01bbe08da45ffae12c16be05c06d4f04a044ad2130808d886b446b5235ad1a9c06a8035501ae5d5341af91a9c06b406ef81bc81bfc08da5d51861082502128875a40c1f4308212e411b486b446b5235ad1a9c06a8035501ae40d7cea9a094086f246f3a1bd11a9c06aa06ab01ae40d7806b6046d212d9a32c10010940bab043d50203c2edc86f246f3a1bd11a9c06aa06ab01ae40d7c06bc035b011b1756484a2023d34658250211804ad4d5611bd686f846a701ab00d6806f206ab8cc7c6ed47aca1b7c06bc03713a669c258caf9d4fa3dac1f7ce9467538876803b8ba519d4ca267c1eace946752c0f5e03ed3a7985cf031fc18f60bd71d198ea250f020f161c7922a38152e3a075cd88f0e9d3e215501eae07d61aac2e81d154c0deb5cd8835380f928db6054bacc09d3ba3d6c1f5e3a07455331529aac237ad0dec8dee5c82a35380d5006aa06bb01b780dc206f2035d035fc0e1406105d2c010010940ba594251017f812de177b424d2152409188402042b82c7c5a745ae0250412810d1497012e5b04491e75044903cc83cec740e8aa6355905521d25a1e041e2cbf3e7490899f07ab2fcf9d198e8bd0aa80f5703eb01f654ef0b5584713237ad1c4e39b10a82235380ec007c946db04f2c59808a8f143c8f9f87e381fa921ae96ab6ab13a2c47ad8e8907af49de11c3e8710075b8e8980fb46ab274488faf357b355846f5a37b90df08d4e035501ab00d680d7f06ab9e7a84cb0e82c742c84491e8d3a131d092112477f411243b34e8291bdc86aa06bf811241e7407a12d8904490f3118ad5aac211243cf4d17c200c1285182ce7ee09428c1602d002f190bca84c50c1509374bbd813004ad4165817748bbe425e0c07829005d99c30cd554200c2cdc2d64e730309410050c24b9e81cc424f2d0d4a0ebe4f2981c401cb6e46208028612475bae51475dc10050942889f022881db91dae8a470270815810e7418490b000afe195321c951c9c871007138396c1d6e0eaa0503a28190d10b83e0d1339c142c00ca990e4a8e4e4727a1c401c4e0e2e075b83aa9cb14e5f0279639691cb9818490e420eb71cb7a1a251c9c8e4f4336033581c4e0e2e07553733871325981cb4c10050942861242c2816181dd60f1e03ec01f850fcc0410030f03e5d71b20b5743a0a3a1d0e888710038a838b80e4a072c075f0391c1d760730195304f2c127c893f4344a23fc0a68096a448d96b389e5b984844b8fd6844b87ec8344ae0fdcc2c1c5820ace538309434590d108689467583358697c1c401d7c4f2e6ef410061d7c876043b0a1c401c4e0e2e0390838981c9ee5be0e20072507538e458080284a1449f224fd090208ff2e750612470fa1c590e200e2e075b81d5870ca1a261f3686125ca5a2bfc72aa3941470fa1c590e200e2e075b81d59ca7418490e4287244388038b81d4e075e034421a2519dcddce080286125ca00e5050e428e47438801c541d4e0e5f723135ce08030612470fa1c590e200e2e03908396c1d6e0756049fa281d09c805340310a33b8687c10050c248ee603c601f601f7e0fb743ed217d00a4a099e02e9041fc216e0415470fa1c590e200e2e072d81d040eac0a06482a8e0bc2d64281d2aba281a0e488e2e70cf061143452326c0c9806905158218c871f2870e470f21aa01aac06e40375181684639c5686f5a37b91a9c06aa0379035fce164e3e461b41df81e5e0fde43f621494f5ac5fd8308c10010c2284d002690101092cc326c69dc100109408611440b8103008e408e6061b224d937e237ae1a2c858002bc8ca990e4c8e4f4389038b81d8e076145230710038a8387c1cbe5c3a19365e3a0be83cfa1c74871e43880389c1c3e0ea7072f333f82fa0799864b0331869dc8b28f41434591cb68e5e43880389c1d7c073e09e5b77285ef0ece86ff21c051a9c0d56037a176b82f882f7c79fc1001094088a6025b0206d0850126a080084a043452e28d1a2e0d3705ff019651bfe87004e67a1aa00d5404c0035c01af00dc4049a42d4a20e823f410010940865846ff21c011a9c06aa035c85d090d7806e20251025bc0b50849a442b848c8200a1285104e04140475023ac08ec08ee0258812c81e5e16aa030822fd80bdc3873454b83c3d70f6b05b4753a1c401d340cda0bbd3875066d0e1d10a6c93cb4f3d8739857d03369442c3bfd133c093b4390a1c910e200e2e07538c16c70c638671e1f383d140f0612575c233580cd8dcce151ee1662210dfc22dda0c1f5c1badf7cdf7c1a290e101adb42b486909bc3078985dda16403c943a691d368710038903af80eb813cb034421a2519aee0ee18bce0ee0940868a425c816d9c1cc106840dc12812e425c9a0c208c1f42fe02fe822105d0a19ac794e18bc8b0209c804f60c430612599c1e91869b8bff843797a59bfb0610830921cb80eb805004344a1a210c74789a18ec188637ec05c05e1f2f100cb30659571185b882e0299c8392a39391c9e87100713838b81d6e0eaa03b0b81e9c0db81c830922a9dba042a9dbc8c2a9d946c184920da0b574344a1a2119ae06390c430ac60240380b860b85c4834521a41193c870846a70dfb8300897b8304096a825021b700de20de705772307909742ffe117c779e2c521b8a6f7a1a42158c25aa094288cf02b7025a9158c16060d5006fe193d1ccf0cb1068a5bf8235381bfc37e8469b86598384012810d148610460fadf7c0d20b7e32ef1061146fd837f80e0c1d120cb30986034d0df092d521a060d1486a0032c25af434042ffd1a9c377e08884a360e20399a0c2296ca0d1509375a798c1f97280e46824ca29dc246424f92c74091e082b04004308a37f90e008d4e0355037ac0d920c36426804fe82ea0bff834521b700e000aee434e065986a7070882c0015e4654c87254393239390e200712071383adc1cee0e6f033c015111a1c8cda149f32035bd0b05b856bb7668200a1285127e893e424101200091c091f203704014250a3a9d1d54875643880389c1c5c0721072701c58127e893e42470247c6eec25aa080284a143092c9886e78093f449f2120809000415448d374a830921c850e488710071703a9c1d7c075e09e581a212ce20cef0c43093f449f2247c6ee088fe082b0490033c166a8336062182c0a2b1c697c10050942848e048f825a96eba1056080088da4236222fcb7fc12400cf0371f049f21c850e200e6e073b0293c2a241c951c9ea2be4388038b80b28b95a09428656060b01c851c8c8710071381c940e3c074c04b522e98119e237e12d4872547272393d0e200e27071703adc1d54076109e581a2519ae066a6e6706124390a1c915d70871007170335c0cd40ea719328621830921200127e872143922c1450e200e2e066b819a81d4e0621582db26587272389c1c4c0eaa13bc0c16cf1c4241819b40490033c313384830336862a4305113bc093f84cb02a986da836dc1b760dc381fae86496dff0400425022f5c0c20b700425d02bb91b6c86dc46a701aa80d4c06bc0a2f977b8b6010be85ef86ab0220c8d4e035f036580d9c06d4085f2c5686dde0f7e42820cc346ddc0a476d550abb28750a461986b6678379237990de88dea46a701aa01aac06ac035f01bf80e020dbb085f2196515dc8abb193d04a04251018182d540c1f42f5074cc32c45aa860fc2d7c6d4e864e07bf2dae917ae33900cb104005b5f235380d4c06be085f217f80c208de7435501b880b4c85a8458b021ac40dc1b840de405a645b5061087eba1924148e0bdf0d560cc3422100d9603670141062b43338199fb6aa82190415839d25c8849dc281928ee3e3a0e982e9a6a7e84c8026481328132c099702b9015d015d63689032ca37f91a9c06be1b4ba1df169f410016d26840a040b36629b47a1e000f5407b12d8904005b3123c680fac040502041005825021a296cf0855402ab02ab80ee40f1703d503d5c0fac0fae03ee03eec0fbc068e1b128f3a9b39a3b3c0f0007b1199016c482002d9b11dce0f1a0202810202c8640166cd4877c6cc5366247958cc8085f428194ef204e9053d8faa86a706be9b2ea3be80f2c07de07efb322825021a296c3484ac02aa01558155c077003b901e281e2e0f5707d701f700d1c0f3a5b128196522160dfe46ffa1c011a9c06a80355037ac1b9e06c9037102a9c6c7685a10225017c0b5041f656c7004496c4f04004308a8c316c5a081b421b0166013f6905344ed8162861b4100108740b16041b016a5183616ea0a4a5242162c206e0c780aa70b5785ad46ab007d9422481494292e0a0642749537825021a296b588bcf060d830686bf08bee03bc83c98195e861146ff237fd1a9c06a806cb01ba01bd606b206cd8373c58e005b945b72401508b0b5f90282814290c520c3642cd32a884630b8e8200212816b8e06594b19837f91bfe8d4e035401c201b9e0e1a15fc8cc8908e208e6047381d940f020f16078d83c9c1dfc8aa703452d7480d208d3f1aed21685aa0c3c7d0894052503248525c140c84e90a68b12a834c034ed0cc035456b95093f449f21204123e10560802b2621aaab2038200212810c7830d81991211c411cc08e703b281e041e2c0f1b079383bf92d5e3558078fa2a9c089205250a4b8281909d214d103c4229e92c861b526b4a35a7199121dc40ef4d6821e2c0f276b4104a0434522fac0bec2dd90c1d040042502d6290898089b044f01d900ed0077403b32bbf408923591032ca18f1aab437f91bfe8d4e03540cf5d1b9e0bfb57f33322477f22a9c08e2076503c083c6c1dfcb55a078fa11280be835711abda18f1901c19652d54060e430288c5d5bc4869803300c16820dac1da1a2c8bfb03060c80d0c78106d432ca8c5d1d4e8eaa46ff234fc0e200e2706a703adc0ec00e1b09e5834bd0d44866a066f0d0e82d08d54daabc79c0308c11240be2c80e0888087f082b063c032ca5aa81bfc8d4e038402f9c6a88060e43028c9bd5bc4869803300c16982dc2fec462e8d3f18a909de1889410010940b2ee59d50d1b1102e040c0238811c811cc08e70254012a40954076503c083c581e360f2703cb0201c101c094602530d1d4154c350d431e019652d540dfe4380235380d5405ee038401af06a208a9707872192460b68cda19572c16917ae069865bf093645eb81925938c1a2969f68549054b81e211e1cb50116ed22fec5bb20c1f4302ab6985e782f5c1e3eb15a19310cc35355cd35d30640f1f5a780d3d5179ed3ca126c86104b5306bc82f50b765a4cc2fec5bb216af0b5a817b86670315a19310cc34667e07854657a37f90e00870246a701aa80d580708035801af01adc326f024cad2ac43dc196522a416aa0b1505c101bfc8dff438021c05663e0d4e035401aa81aac05ee199c0c5681acc0d9606df81ba00e080e1b03630366c1b4e0e07035801af01b743262024ca24d910cc0bd71938ad26517f60c17118bad2a410f6b33f03c2a11842f28235e0c2288761a4b0141408c8179405c7a2cd9184c1bfc46350199815be04fc452f8285c270430790c08060557bb0611468b2195817ec0bfb060b88c5d1a7e056905772c3d40d448ab6066f0c3e51a1e8a0f075ba1d710e200712075f01d641d8c13cb0697a34f9194c8622061b2275c22ac850809f905ec02a7024d91aec86bc46a701aa81bd6070067ef04a05a282251c094804a502ff345b843d849c824d212710a9212320802b06d4d56011140880105608f404790cd12e655e0b04a1468b238e81d6e046e4342a233c19d6096a501e8d2f820021845154c34484583816100c340ee76773344656ec90d79a21a3b3d8d2c15259e1c12810d14b3f642aa02aa815560aae07ab83eb80fb807de027c0d0d50a929d8e1f3eb421431e0c16d0cb28ea7475521c050e200e2706ab03adc0ec00dba02f7019e027962cc0468722a5d944c1849680e07c14657a37f90e028d4e06ab036380d9c0dba028b24489598088c6027482799152e063003e4a17b86670315a02928188509c81402148c09e70657a37fd0e0286a806ab0366c1b742cc0454b81f250bdc315a0280226aca9ac43fc32ccbc15080084a04308a11301134089b0227022780ec8076803b881dd00ef40efa04030b764663e05ee18a90cf4917f633d746a701b781b9c0dfe02dc2196560620624163d068a437401c200d208605171d2bf943082373917ae0d4e03bb21b381b7e06e803248cc343bda333818ad0ccfc3b641001094086114268826980f5407b104ad22b38091029ea0fac0fc70202810205bb2231959d8a305d9544b401183c8dce430303538802c5bb421aea6720c22868a430c018640cb40cb6065b8197019740d1e068f81df01df60f2b079703dac1f7c0fcf03f80309c0c2c32fc05530ce1d17ae0caf46ff21c0538508d4e06ab017f80d7c06f40e1f10be825023f5d665084a202ff0ccd00be4064966f9067802b6012482a34c98862b4333819b622b980a920a9707d521f39661a170e452383df9195e9c28449796db8200210050940b30d199f83e39195e8dfe46ffa1c011a9c06a8035501a980d7206d406d3836f81b9e06bc19a18cd2810368b1e0212016e9082a84b6025c022bc14be0f7e4b52213983e74100108040456023c012300b74841909330566053da13a40a4a281a0802861245230281d140c89ea027a19e78753a794d0e2006a543a105ea023d05c05175e8de643540dda8250a15e815b4056c101d896a8392896a85ef8cc5866383e3a08028446022084158250225692c861afa17ee5b9a091014fa149e2a1e09f00649198506ab01f54b30d4f050caf46ff235380d7c0d8706df81ba0217c86066595040142240221c20acba68190e065946ff235380d7c0d8706c701b501b7e06e8085f2181865948b22094085ec02a7033fd0e0c8e0e46a701aa80d7c0de7060fa18410c0c05fe12b504a043452c3b917d60bfb05fb817f865c4865a07a32bbd46468cb5a65b432dd4553b2de99378c1f991a32b4877f01d981e74c36a1df4079603ef03f39782ccad10ef80efb079583cb81ed60fbe07e781fc01fae8be61946b2c682b40231c46380b36171f04a15901a18f020da86594753a3aa91bfc87100713835380e420e4e035f0ca98217c893f425f10bf994a8ca9165608be60fb32dd905f301dd80fc00f1f5339077a079381f914ce432bd2f1e17122e58128627d61c060cf4329e42aa03eb80fb832910fb33237194c0ca210ef40f2703f22f0583b883c581f5ebc160ed0078107ab83d6d782cca210ee40f17194525c1d0e2c96a264c5064964070cda0f93326119370c9f86504876507752f0596ec8c80d08e2078e5339063c032ca37f90e00870146a701aa81aac070806ef01bd064de0bda183f07e0078fa7368e1f868a8200212810898089b044f01d906406863c18ce0659868b21d780ec27a166482184a64bc324e422507768309211c40eca0f1f4b83a387d1c4c871643880389c1c5c0eb703b001d582796106d628d04004308a18495bb2299c4583816101dd4078e03f02c8852e0e863c070fa1c59510495044388038b80d480cea075b81d58f13c16080ee80f1b5e0b04004308a168461d4b21942c102c1c0b080ee7077503c680f1c0f5b03eb03ebc0fc80fce05ef0c818094086594b60037f912b48d4e030301ba02e2418450d14b1a8430c81968196e0cba068f81df01df60f2b079703dac1f7c0fcf03f80185817ce31e2431e0c5484ef0061258f9a1330091c3076449f2335c0cd4072143922794c0e200e2e0310a3af80ebc7c3a0942861258f32335c0cd422be0f29825a90c42899b0240033b82cd224fe0942b07642c00266d75d412810cb28dfe4380a35381aac06b9035f0361c1b1c0d96036701b500dd00dba04ad21818639eb1524ef104f818e1215a0118e231c18db8261d0a2c87ce448ba1411151e0ab715dd040047c72c6d01f548ace18db81f39151e0a7b429f221582794241819b430514bcf0490033c02b5c13ce0546473b239dd0e200712072d81d5060b69de663488ecf03c001ea9782c10010940b197444d8227812ac30314c19037f9462e8d4e030281ba05c74c0e4631e319242aa01f718c6cbc151e2c0f27631b079603ef2f0598a121dc81e2e0fae05f38184562a4277818c1231fc18f65ac20cb28dfe46ffa1c051a9c06a806ab037ac0df40dba166021849613a315a18b10c1d919ae0cda03350c4a50f929e53067581a90151e0621434423e7d1d6e8490027b02b697824128515fc04cc04cd82819140e896a4aefa2be872da397d458a8710038a8335c1d7c0ebb29330612470fa38990e2c87100713838b81d6e076003ab04f2c60b60688544121a2519d4789a60628dfe46a701c206264af05423881d941e360be713bc21c5935588e2e03ab305b92f7093b83452bc150d20847103b283c6c1a7e0be762250a7a0f1106114309234590cc00cd70335034bd1d7c876043880389c1cb60eb707550c16c0c4286300677030d90d10858a031522bfcb65c34590cac0c1604cf0149461fe866a0697a3af90ec287100717038e80e420e960727824fd127c8ba620b9307658288c16d127c891f24430464171f05040d6da5a3813ae339e0cc00cda078722a580a6084d6027d1adb9786a168461ae30e961cf0f4661bd2ef50553b0de8308ac3850c30061903be0c34c7a34c3795cca2f0a61b30efe03b303ce80f42079e5e0b30d356ec2bf985eb019040c2096a80cb304a043452bfcd08a4302e181c8c25509580554055502aac0aac0aae03b901e281e2e0fae03ee01f780948068e0657a1c051aac06f4030822f3c089204f8184e8c2a83558040046ff21c051a9c0d560353036e81036b0a759810454029282678a48410050848041542410b75c1f3e8a8f03e4a3368133cc1da0942b05b4869a3aa90998099b0713839384b5410010940868a5818a37f91bfe870146a701aa01aac0708035901bd021ae0c1e430821814179e3036423881d941e2c0f1b079381e58100e0946034821a6060e2305a60e92eb808b02f13982d86ab04ef0c12e0cc00cda16f122ae8787418491a2cb05a182d8c1850e200ebe09e5834bd19d61ff70f249e1383092396c1d6e0a074687a2718f48c411c309434591d4e8eaa43880389c1d6e076009e58bcf8697c18490e42aeb843880323c0c8a66961a2c8656060b02358133c0525022c277c90abc071016f123af80cc013cb0697a33ac1a1cb0201d75078107ab83d99782cc0c50e028d56037a0435d782c19655bb210d7306506114345232d819740d1e068f83bec1e560f2e07b583f3c184e044917feb01d871381c780e9877ba09f005f1180ca11597fdc1001080284a04657a37f91bfeaffa46a701aa0096c08af035301b181b4e0f7e4292826f81036853104cf077c9084807ce4388033680ac02e5b070f84158250212e0195e84a046ff21c051a9c0d56035f01bd0b5cc1a295e5c2f9d432d034781a3e0efb079583cb81ed60fbe07e781fc017ce2fce455b01124195e8dfe4380a35381aac06be037a030790c0c10be455d81570133c0f7e43e72149019b42e5b027090518d56277896ec830790c0c044917e2a2c585bb016ea09d809d615ad04004200a128109428656060b05ab91a9c0caf435301af81bfe881b44ad21aa00848096b06c3025d911de099e029284918127e8721472321c401c4e0e1f039281c780e98041544b522e98091c04704853a20fc0c8abd32080084a04308a1a295bb22dd8086b830790c2085b942dd218140c0c0bcf02f405ab90b8205a402d282c581a9c0caf46c7036580d9c06d906f5837d80e08070806ffa1c010e028c36435401aa81aac0630035901b181b360da7070381b241b742f3d4238811c811ce04a903b281e041e2c0f1b079381e58101c094603482267808922f470292849185e9889ab17a8aab691574057005478143019cc050415c7013c0635c19a01e1cade2427081578783c10050c2490514503a10389114bd0409fc89fb56132ac1c15742bba15cc0a9603342de286758d0e825021a2953388554055502aac0aac0aae03b903c5c1eae0fae03ee01f780948bcaa3856858a06ffa5ab02dd4b7645bb00c1e4308216e50b7496ae45c3016901a9c0caf4b0e81b380e0487b9428b01ab00f828d6e02910ae3c133c044925b704014d560bae0b23cb88c2dcc5aa94ce44404d64410015e06881a076781e000f5407b103da0b7654ce472282a34b7590c782e34177a2bbf1154e1e7a0aa41d9a5dea2dd9086b82a9c1dfc0766079d22e385538f468308a1a295cd28618032d032d819740d1e068f81df01df60f2b079703dac1f7c0fcf03f80309c0c2c0fd747a32ba750c8405f4176d26ab0b83c17505d3e86a806a7835f81b4e0dbe06e78bb28217c860616ec8c1e866d024185d7024fe159c2bba080084a144b58bac908ac05ba441d820e80a6007ce466d024185d70093f42c0013300d129bfe12d50721439221c401c5c0ebe03af14998200210050940881b458f010900b7488af025b012e01efc8a5f03e7226780ac00cda04830b96c5c6a24fe0ddc0de62d6f0897174b8321d1bf486aa03800caf96ec830790c20860605e7817a4195e84004250237f91bfe8d4e035401af81b0c06c606d3836f81b9e095a573aa11580b74883b041d014c012ec852504cf01f391576124607bf21384b5241281163c05ba425c022bc487e0f7e429281f39133c04e1092316a49732231e818fc2a7456ec2d0096ec8435c0c20ae4a57272b4011b9e86a803772c9982408139814de893f4b91073a83a083adc0ec20b5749e5817883444389c38f4b4e820045ad51bd68d4e06edac9997238b9014e72b3020c22861406170b401190e8dcf435406fc82ea2b8a8200a18490b0a058607c3a1f4916aea77943a2238b839845d8c390c1001151c2e1d44030201c080a2e221715a31f970f418455bb206104b57235381bd60c3642ea2b818b560dff8345234781a3e2dff02ea2df78200218450d1485d416f8a1aa01a9e0dcf037b0afe45a002df9432d034781a3e0efb079583cb81ed60fbe07e781fc0184e061607eba3d1910368be602120b7f50cfc1c28195f2df646f3a1aa81bf4b7b65bea8c7e16ec8ae0030841845186cadd915c086108377037980c20867e17b50c874d5602a580a90170703e723ea908029aac16eba120420ac1a291bfc8dff46a701aa00e100e1a069d8690830829ce037a4a4446e7c1241430c1001094086114345219651bfc8dff438021c050e048d4e035401aa81aac06ac035301ab80d7206be06c7036580d9c06d406eb037ac1bec0704038401ac80d700d8603630366c1b4e0dbe06e7837680df40e07070d01ac00d920dae06ef038381b7406f406b70435c183c86104302018140c0c0bcf15fc8b260597c2d00169ea2a380ae00ae616ac21558155c077203c503c5c1eae0fae07dd81f78094807d9479d2206d186c8ba70212018885ade85e902c6019c80b748b6e45c30b5e80bb0862a452b847c8200218450c50066502850116108d8884e0b9e810980a802a7a0802861245ed215280a980f9f43e4a225c09200906024f21c851c8e8710038a8387c1d4e0e87020aa443c0c428b27059d8b578200218450ba80bda454d833ec0a94054c069d88c5d1e560c27085f2206d11f60916058f025d92db60b6e4455014100b820b86043f014591ffc3cac85f4b30059f484525a7304252f1304004250218450d14ad06569601a4153388c364239011d00b180cc60bb104004200a12810c22868a432d032d80cb80cba077d83cac1e5c0f6b07df03f3c0fe00fd747a3242f9103684b80457812d8154e0424052f83df90bb087ce4225026780a48119702c4041b4355804154273161b8308a1a2917b4acfc465b032dc67f410010c228b0602c20b6e82002b3bc250410010940861142dca16e90b080b861670a17a4163c8c27139b211c408e408e6047381d940f020f16078d83c9c0f2c080e04a30af7478fc10010c228bda42c602eac186c865a077d83cac1e5c0f6b07df03f3c0fe00fd747a3242f910368976422502678154e0424056f82aec0a080f7e428b0149021ec119707c7241b4d6441281596e1a2a080084a043452201c080a2caa165aa2aa815562bba09408611434529cd912b48cb6065b8115819fc05ba458d0bda82002128115cc2ca204ad2115812ec883a0b7504004308a3eec186c8b1b02dd220d80c548cfb02ea0bda8200212810c22868a430b030b80c600c261636a1008100e273645d382aa815560aae068d02bb958e085c105c30145858f20c6b563e013c115360a9658f5040042a52c76963a0bda8200219f019cc8bda454782c68199c05ba420d05d8820022db9106e16e60940868a562f88c5d0aa80aaa055581f700fb28f3a457722a38112e099e2d410400425021a291a340698139b211c408e408e6047381d940f020f16078d83c9c0f2c080e04a303bf91e3eac2242748b0c915cc0d3b467d82f691754066402dd22db9170c2c3d427c89bf961ba275c13ec050502360142822c410f8153c846c027705af822c418491a2cabdd560c83c390aa0089703248794c0c4284e40f2c850284dfa1381560e055e15dd2c0c560b8af75583209bf4270227ed10f488ab571f0664055d0a5f8573034ed19f6052c05ed226fd1754054805b7233980b8231ae57ea85700573034ed19f60bda45d5016e916dc85c105c3031ad145c0ce64282815200a14043e023604588200212811134089e0b73040042502184908e2047203b281e041e2c0f1b079381e581dfc8f1f556d02a98112e06490f2983c390c4284e4029282678292e5a920c22ab0515bd0adf119342b8a0b15019652c66170406ff237fd0e00870146a701aa00d540d5606c7036580d9c06d906fb01c100d640dbe06e7838680d600dde0707036e817b4aba1461302c780b748b6e42e082e18575a0c6b427e033d8087c0d3b42360157822c418450d148634067f234d815dcab07021f011b008b091bc45130505953a2198419fc8d3b433a22b7c0abc0a7a42820ae3809e484fe446b087a830923a9c1d5e0621459d8c7792db08d7828b22e1808c204580b732b81153a231f817b48ddb46ef235380d54070852070c7a0657a2f690e0086aa1bbd068a516d231783452adb10c9c0c97064d08c5d0d2087084385235380d5406c506f705ad44df41a2956702b6703482590c38441845569a8c260b57232bd1a9c0dff4380237d80d5006aa0363036f81b9e0e1a06ef02c7816dc8bda42e0831e818d68cf6069da2ae80abc13820c22aa744312818a00cb2963306ff237fd0e008d4e035401aa80e080e1a06ef038381a768bda456f833f914f419d20c22aad955900a9d10c4a06280314819652e080dff435401ac80d8c0dcf070d016e916dc8d3b45c302ae80abc045844dda13e8236418450d148c260633018d02d5c8caf46a7037fd0e008701436c81aa00d540d560363037781c1c0dba05ed233f91a6c06620577226fd13b409d715ad05ec1531a13a455b28698064d0abbd546c0caf46ffa1c010d5006aa0363036f81b9e06b0035e02c78093285ba427d29fb868b2ab310c78106d432ca3a9d1d548dff43880389c0d500eb703b00369c27960d2f46758ab681e1c8551066d0d0e855d052e8308a1a29462e8690463301c210e148d4e0355037f81bdc0c3646230caf834c03268154c06114d560794c554086300613031982d5c8caf46a7037fd0e008d96035401aa80d640dbe06e781ac00d780b1e024ca16e910cc2aa5043da22ac1e0e8a4705032396d3feea2924388017880bc068e613ae08760282811610abc46f2080284a143092a9d10c442a73115f07a3c0c428659459d833b81bfe8700435401aa80df406bc024ca219816ae85880593818a9082a866006638343d1e1c8eb743ae21c400e240e6e03a7079b40e7405e645e3225a9124c05da02b0814a029b45ac0308c18450c440c47032008b14195e8dfe5527035380f108d8e036a01c1009e4867202b3053e8308aa7010d300c9a1511230980c442a36151fa18f0188e0aa60d5608b142c8606d40382019c814fc07884657a37fd0e0086a803550369c1c3406bc0298034ed09328f0e42af021982e1c8a471e0f162a032ca13f00e0086aa035801af0093288d610f706114312818a00c52065946ffa1c010d5006aa035901b181b9e0e1a035e016e91a768499455d0157853f026ee0c2296ae46a7036580d9c06d406f5837d80e080c3654fba32bd1bfe8700435401aa80d6406c606df0373c1c0e0e1a035801af0163c049942dd22db910cc05c105c30a73818d68ce6453d22b7c1a76866854fc821ed115626fa09ac087608b106124318032bd1bfc8dff4380235380d5006aa06cb01b380da80df60382036f81b9e06b0035e01b24163c049942dd22db910cc05c105c30a73809f80c6b443da337819cc88ab0553019243fee0a7a42b303c1d3ca618af3c270611431e018c40c7c0a7e043da1e2111560aa6033c014103fee051513bc87858308a1a29462e8690431e01c210e12870a46a701aa00d540d760362836981bfc0e0606d5037b8093296b50657a21980c9c0c970553026f81e0e8c36433306ab0148e06310298029f81e1ca8100f1104004308a8c65179e2736431e08b8d133e04d0026881348134c076903c103d581eb407b207b501010101e061506178a4092edc05ec05eb8a600154ca5ca0d148570054d01524190e8df746a701c100e100e1b06738a41517f60c174bfb04a054a6a2fec0bfc0c1714a9aa2b812b4856a14b0a35381b0e06d406df81ba00e080e1b507706c806d3036bc1b6c0df706ff0381815dc8c874657a199813ee864e0497235d834521a410e108d4e06fb813e0643c128109428c1e43028181852348d4e0364036981bee0dfe07030321d50c889f74384a385d125c092b035401ab01b5407050360819c812b48a7e04b581ea10cf00caf4327032680f48a5410292014c01e9e8cda02b00343d38020eb7475d21c401c4e0725075f01cf812d493cb2ee704a0434521af80e10095a434823268157c290f4354037fc657c12811b4e0dbe06e78381c1c340b1e069da16e92d7e19a21bf486aa03802864825021a290f30a88645eb017a419ee0cfa033f01eb90aa408971460830790c0a06061473235380d7c070804ad21a4119340abe069da38690d500dff50c904a046b781b081b4c0db606ff0a1910e128e17435401ab00d740d9e06d501b680d82048a04ad229f8518a8adf056b229780a2a88fb0657a22f812ec864e022901e910a4a099e3d670aee5446a1570120c3d3e09408bfb02ff0305c5148a8ae04ad215a80d448e1b46a7035bc1b4c0daf06db037f811f40aee54178caf835f235f91a9c06a806ff01b800dd20caf459b02d982e241a290d20988e438421c251a9c06a806b7836981b3c0daa047d014c01e9e89061446a15a0159c07a643d4229184ef2899e248d1122053d81e990f50849013bca40b824f42a9d43c417790d1298ff1d370d16470fa38990e200e27075b81d801a5e93cb43590cef2cbd1aac1430232180ba80bda46eda37791a9c06aa035f0361c1b7e06e8038401c00166c2864460b87809306e32be0d148c1e430297968b21049e834529de050a48bf702f403079190e860506fba37e91a9c06aa038401c00bcb41a294f9a27d81416a345c0c0a0c1e42ff0a11d159e05694f0904a045772a0dd1a9c06be06c381b501b7e06e803820386c12b497cd4351225f814f4339e1ade0da606d7837f81c0c08fa0657a19980a60064e157f280e456f8a0a0183c86064edf068a45fd817f80d2087084384a35380d500d6f06d3038181b3c0daa0382823e80ccc11220339014c00f4c8a7b07a7a29180f50970e433c1ff7834522bb94fe20690438421c251a9c06a806d3038180d740daa0382819980ce40a5e07a7a9fe5311c8ace02b42784860f2181809140a7e03d4219e00a4a1ff72e1d0c9a05fd830790c0c27e50b2181ae40da806d90382012282d5a2b5a195e8dfe46ffa1c011a9c06a8035501b381b9e0dde028aa2f69170c5b1a1b6c86dc46dd235380d540d56037401c201bbc07010c120bda82b802b984f1e8bfb02ff0305c4f50a7c207a7a2a3c4d2a97f2120c0cda13dba19380f488a4702b001384140e8a6f539d072e8657a37f91bfe8d4e035401b381c360d9b089101a890a140cde03d2262bc3fee5e220d148690438421c251a9c06a812fe236781b5407050547844880ce40f4f43d321501120c0a460487012791c8ea2d2438a813901cbe281e0d148c1e4302818184f0006904384a1aa01b3c2664089101ea10f4c86780ffba779864d09dd40f5086780ffb89de42c8a1e9a148c8b260802888e02210415933222a3c0d500e07070d019a069dc12810d14a76203d4299910d500d7e0384825690d208c9a055f09ce4577412810d1486780ffb89d200d2087084384a385d1a9c06a80356036d81b3c06c105772448812b4855c055d81e99315e0f4f43d22279c09c2140219342739057722ad81574055e07a7a1e91120c0cda02708343d14de875c4389073a86dd235580e0232be0800861148a9058a82d802720129ea267c09a004d10269026980ed2078207ab03d680f640f6a02020203c0c2a0c2f4bcd04004250218450d148a8e02b802b984da216330885892390cb08a9b02a402a68152c0dfe46ffa1c011a9c06a803550361c0dd00df6038201c201c360d8606df0373c1c0e0e1a0371037784dc00690464d02fec183c8d3b43030339812b4a3da040da9ba913ec09db0216030d9198c0c4f08298bda8308a9b95198c0c3642cd0c6b8308a19a117b48628021b09fa8200212810c0a06a2460f22fdc0bfc095a518e0206d17b48ce7421d02c58165e414e0800861144cf8134009a204d204d301da40f040f5607ad01ec81ed40404040781854185e26aa45eb017b00a94054c03d721e610f508f4f44830225c0920049e4390a391d0e200715070f83a9c1cbe110f0292970e933c22f5c0a920a9703d721ea11e9e8cda0324819e01a1e8eb743ae21c400e240725039d09a450c0a065846ff235380e080e1b067386a28250a1a294d000c1e45fd862390d2084be0384225a91a9c05610242037f814de9057027087a48250212850c0c0c1704ad225ac12d484924cb904a0434521e614c8a84a202ff030790c0a265f533221aa00e120690464d019651bfc8d4e035c81b500e0899860d740daa0382812280ce415020f508490033c044200d1486ce0384044880d2087a6464d02b5c13ce065942a3237fd1cec8e77435401c400e240e1a075b83afc1a7693cb3bd704a044ad21818183c8bfb05fb81a294c108a8f07a7a241819b42624034821c210e128d4e0354037f81b540705082b819c80f48854042b001384121c0a6f439d21c4808920722093d0656060b019611bfc870046a701aa81b0e06ce070d83778224406a245ed21e990a7005a105230261d117c044904cf024fd1c8c8e27038f01d30174c237e0d1487a84248019e04bea25fc46a701c100e100e1b067381a88348435bc1b4c06d60703023e8153c86660a6309fa454b021981e9e8906066d012790e4287244388038b81d7c075e09e58d0e84cf093f825021a294b3a8d17064d02fec0cb28c1e46ff237fd0e02860606a701aa01aac06b9035f01b380da806d90382036181b4e0dbe06e78381c1c340dba04ad22af81a768aee48de01e91148e25a6033902a984b6a8bd702f4012280cd08a7e029722b59096c051545c305b9825021eb93bf08649025b06ad40a5c1e3807a7a19a12dc404e10bb70281d21ec1e6217ac05ec02f4833d8163c048a053f02db93dca2b5a0d14a56c45eb017b00bd216c0118b212810c0a2313060f217f812b4868a430303079462a069042b5019611bfc8dff4380a35380d500d56035c81af81b0e0dbf03740386c0d700d9b06d381b601b74091704c3a2cd80d4488fa0577260dc0b888cf605b3814c0142c2afe0940a317430281961183c8dfe46ffa1c010e028bf702ff035380d5006aa06ab01af80da80704070d81ae01b360da7036c0381c1bbc0dba04ad219980ad40aee43512950d17ae0ce7447d029e90a60097e055fa5e500c9c285a19ce980514f506664667217580ab814ba080084a04308a58cc2216248e432c237f91bfe87004380a35380d5006aa06ab01af81b0e06e8070d836180d8c06d806df0373c0df40e1a0364837781b7424e61280030d94a12095a42ff030790c0a2317464d02af81a76a3da040da276c13f684fc4ba2010d817b49df84332022bc270418450c0c0c1e45fd88c5d0ad4231c0351218d0b164100109408c971277825690c0c0c1e45fd82fdc462e856a057728c7045e6081b426d08c305ed418450bfc0c1e430288c5d45de8abe1186218a069dc2f580bd224d1464b893710bfc0c1e430288c5d0cc277e6080084a044ad21818183c8bfb118ba15a8463806a251c1881b8308a30d909408611432c237f91bfe87004380a35380d5006aa06ab01af80db206e806fb0386c1b7c0dcf070d01b241c1c0dba1250858b113b4063406350275c19fca4aa04ad21818183c8b8f45fd813040d448c5e0940868a4251017f8183c8605118ba2b581a6c2bba080084a042010276c0b340b1e0635a27ed19ec0cdf021288c5d171e8c9a05fd818180b748d3b425c095a8200212810c22a3d7118ba326817f60659460f237f91bfe87004380a18181a9c06a80355035580d5c06be06c7036580d9c06d0036c81ba01bd60df6038201c201b0c06c606d3836f81b9e0e07070d01ac00d780dae0371037781b74095a455f034ed47b4081b520d215c0486e8c2602cd0915119ec0c6b44ef0277c56b490e913be0c6b429e029d84878244642f402ea83bf08b6e445502e1810fc216a0cd08bda521f816e90b7285a505c3085a8250222bc096c4e6a2edc23070cd10ce6056b22778635c100109408611461b2331c0cc20cc60627814980ce405ba45b7222bc096c05c105c301410483e0b4f05ed2126509120856028a8ad6820021098109c0515053f0ad682002184515dc8cfb11ff030d90ce40cc706630313c0a4c05ba45b7222bc0b820b8602820145848040a9e45ed22d3d084c084e0a81049802a48125809e2216a0c228c2602cd08f900b748b6e445502e1847da0c6b467321524151e05380334221690bd021fa080089df042702d3c47cc976e03320a9e833422a5c5ed410011754066845478296819cc09764635a16c80852171a08ac05ba458b1df88200212810c22868a468b8181422a40658460f237f91bfe87004380a2fdc0bfc0d4e035401aa81aac06be06c3836381b2c06d006df81ba00e080e1b06ad81b181b360da7036c0373c0df40e07035e036b80dc40dde06dd025690ad406a2518e0206d47488c9705b3030d918ce17120940861151c188dfd17ae23924613019c437f88c67033302938118e097e02e22141416ce05b046850611461b2339d166c0b1b02a481220171e8aee446388c9509e409ba053d229583154184519be0c36458da322820028dc108300836041d816e117b4861145a7a2cbc0b840c364673a261d0a708cce0800861151ab82bb946b88c26033886ff118ce066605270231c0b888bda4282816c0169ea2bf0417814c055fc1845186c8b1b05ed28ccc673c184515cc234f061b22c6c0c548ccf45478ce7820021845184c0671063381998149c0a9e42e222f690a6285b004178b4f820028ce90830041c024ca2b98152e0a1709bd22bf119b224bc0930107a15dc8abf447b0530825022bb9464a89ba03152296c14ac23284463825f809e429ea171e97a205a3841e866782afd09b818aa0cf80cf60577218a9137404dc157f04004231074a45c7c307d0c0a6fbe0d148690432c258d038441814159e0670032c21a891bfc8d4e1c370400427f213f1109c043a10370400425021a290c0a0606060b81a4112b48aba023c82bb92db60976422b0206d137c059a04ef814b914ec31ae2e8804fe4bb30136455fc12810c228bfb060f2181812b48abe069da33180c500bda4ba204fe831e060c845549ee42d6b04014250a23a811d6049e1dff0690438421c291a9c06aa06ed837b821fe2f6a0c2487214723a1c400e2a0ea7072f8188513d4281a13ce281a08008ace02a4a2b483092396d3fee8710067719a5831d062184570a16830921c951c9c8e4f43880389c1c5c0eb7075501d84f87c122014fe8987421484f28308a30d9190e8deb46a70df785531abd9048030790c208604030281818179e20a90f72043fd149c12851d4e8754475521c400e240e27071d01ca81c9c1fc704b5212444c7c1495148488603094351c697c2a98451499be0d5b06ad5112c3d7a450e8f6703db224d83092345944f68c3e032f032f80efc0f2f0d00a1fb13fa8a2633e1904a1468b2893517de05f9077b83ca81ece07e604af81ef91fac9e380f1e87e4d44c6225d467702cec3d500bc6423523a7d1c4e1c720802842e02cf0216c140c9ea3178f0401495d86cf9140e902c0397210550e240594074da24e82f101a211a1e8afa062d0511866b8bba8200a18491a2ca23444d3826a80f4a87ac100b2281d19d60e5b43972397d0e200712038a83af81cce0ebb0697a4f2c158e0689434f050e8250a18451a2ca20c4557815681dcc078c03ec01ee90fb49e380f1e87e4d117c221e4318030d9188c0c470657a58d10bfc10050c24a210421701678140c8e5b439821c401c5c0ea703a201885164c2d5e080292bb10e7240b0f61c100509428612468b2856143c8858502c302c3c1dd60f1e03f0a10400c3c0b5743a0a3a190e8887100713838b80e4a072c03a703af80e3c073e039805b88178c93cb0503219e019d609ef4697a2b1c0b02851a056d9fc88200a12850c24a1c7444f8114008a21f0c076d27fb42018858002be08728439c89c60310a3a9d3ca68710033503adc344c281d2e32286e3fee1d3d3feb0612461b833b8ffac10050942a1ab4475823b8103e04ae03c8286d919dc1ea802f221e191d3e9f0c471381c702354184934728710072d83adc140e89c60310a794d0d4a066a0d130656060b078e03c7a219b0f8607e4c0f8896e20d822237d09e80ba6450321d311c4e397a08028611468b222f842bea173420701388140e8e5b472fa1c400e2a0ebe075d84f2c0d12866010bfa35381bfc0caf4623030d90c601b3e4334833ac697c12810d1486be06c3836fc0dd007080bf6225690d209ed5025c1e9a82502128542d80caf46ff235380d7c8592094084a14345232680d208e17435601b0412b4896b04b52100508ca6ab608029ff70a820281d140c84e2021704158200a18450c248f77076b81e100f789aac1079a22f842681ff70503a281909d2042e020aa1394427e8d4e06ff032bd188c0c3643182096830921a291b2c06ce0384014100d208515034c03db93ca644ea080084014250218490d148d16466f019e019dc0ceb03dc284551a9c06a6035f01c202fd8895a4348211580d30081b4697a794c08480ebe4310a10550e2004e5072d8a078200a12810c22868a4361037f8195e8c46064d030d90d208632063301c250e148e16470ba60100d5006aa06ab01ab01abc0d9e06d501aa40d9806c10282025690a2a20c407b72119820ac100509408611434527c30415a8f6e466f019e019dc0ceb03dc282f11a9c06c206ff032bd188c0c9a061b21a410c640c660384a1c291c2e86a8035501ab01abc0daa037481aa40d821ec244ad22e180b68096b10620105509e80a06472da1c400e62050622d104004200a1038082c1913440da12242fea216a0d148d16438401a4130c006980bf6234bd08a40ebe43b0a1c401c5c0e3a072798fe8ffb85410140ea09f140d04a04327032bd1bfc8d4e035f01c2012b49860045797ec8200a18493dc81f0c07b7227a809e804154272818851d4e9e53438801a941d6e1a220c22868a45fd87eec3dc810ff103c86fc10d208c17038421c251c2e9fbf46a701aa00d580dfe037481b04195e8c460bc5183782002100509408611469f81814183e988a45e7812f80ad41fbf445f0231c12fc04620fe2a35380d4c06be06c3836380da006d406df81ba00e080708070d8206d3daa06a2420b032bd19bc0631038021c05186c84f20355035580c4406bc06dd080cc1eee0ed703c201e941efe07bc43df01ee81edc98af0553022582a081ff72205076147170e4f868b21c951c9e8710071703adc0ec21e2d0d0b18af1014a2198315a8ce742a4829e915dc8499429505268200a12850c24a0161006a16140b0c0eeb078f01f600fc287e605aba1d051d0c8710071381c940e3c7f220802861244d3813500f580f6703db01405154c7fde080284a14309230583fea1fe04475823b8096204b2079781e19154c1ff70503227a80c428754438903a781d4c060a0bc90e5b4efe8e5f8200a128508a2077e076d22a983fd2100c438f278691c4e09ea2e29061242c0015e40d108eb74388039ac1d4e113a146d0aa60fea07f6c3f969e790f8504a1468b217e00bf207c647eb27aa0f41418491a2c8cbb0d00a3e3d1a1e84f4075da40b4503412853c701e3d04b525b8808b811ba0c228df706ff032bd188c0b6630eb1e124bca037f91a9c5fb20d14864e0657a37f93bd48d4e060b81c203114869042b5010010c22864e0657a37f91bfe870046a701aa00d5406a6035f0361c1b2c0dbf03740386c1b360dfa0be6a1a89118e04620318814141036986f44570189450b4100109408611434526fc1179e1f7946a701a980d7c0708034822fec183c9860030305fb112b484b8022b07a7410368c364212018c036a66cfa094086114345235680d840df706ff032bd0c940c46064d030d90d2086300319031980c62070943852385d3d8286a8035501ab00c080606060b836a80dd206a9036087c303d84895a42da016c412d604004200a12853e5a07c203e3025a92dc41bf8424881090081c081b4f9d21c400e420e5b049f0281d140c8f3644d5827ac08f0041e4bfa87c0830921cc41d4e0ebe0f36a28380c4293cb05638336c138c06894c80050e8309234590cac1e8244e30281d1cb68e5f439821c400e2a0e2e073581d681d7c0ebb03a2079e43e248694032a06c750b3c04f405aba28ed0c5c5a8e2796068943349e618310a4f2cf12c15a4a4ac12810c22868a4c45218100c0a188e0f7ba35380d7c0d96036701c2012b485040c3001a41157c05154f4e8319861b418450d148dfe0657a311819340c364348231980e128e164354035581b3c06e9036607b090a080b860a2b0deb437b237b91a9c06a80355037f80d8806e00374835fc0e141ed5195f0464059b05c68200218450d148c9a0348218142f9a8c1e4c1ba18c8f3e418491c74871e43880389c1d4e0ebe075d1674845b04158d4d1c56825021a29183c988a460fa784916cc04c102e2261d40dd29c2a0d2105d22e271e3d2c631e3d08dd06f20f4b86108200a184920aa0b5a42d6218850b240b3e082b09ea067702cec140c8bc6472da1c403a74327c138c0a074b8c850e8308a3118188e0caf469da77f86ffc18450d148dfb06ff032bd188c79ba19dc1886167618860c248d1643a0a3a1d0e200715075383af81d7606214697a4f2c19d41a220c2486214d9f278a4753c2e390b88842a166d07101d7d181b2f6704a1468b215600ab41e3d0dfc213d0140c9782146d0c7f063d8c36869b8c9e8200a34591c3e074e075f010551a5e859e0248833ac2f345d685abc1814f26418491a2c861045e78794c0c4289c60503a396d1cbe8710038a83af81d7679021a2c8ea7475521c401c4e0eb703b01e40860fa18410c0c5de2080286884a8203aed0e2a0e5f0503a281909c4556a27960d2f46758688838f2786936b48e2704f71714830921c951c9c9c3643880389c1cb60eaa0503a2819138c44420cd434be117663fa0e4a9c364388013d08e741a2519ae188619dc1a220cb08dfe46a7036580d9c0dbf06e381ba00a080b5b3bdb0612471d21c790e200e270753839783a7a18860c22868a4657a6229188c0b66061b25e2d0c6206e9437521aa01aac0709070f05e3034841a29183c8bfb0be6869083540e1a838801c541d7c0ebb29fd0abe1a7704004308a25d90b7485d6062797ce832b030581c740e9605d30470820027574308c19806874307d0c0a0606399f16e20237217b838ca1d114eac871483ae41ddc46a7037f8ee9c100109428611435f036580d9c0dbf06e381ba0eb2c76e43b5a04a1434521a410c0a1d15460f235381bbe0dfb0edea28f80f8888cf0553025a912d60bff42f503cfd248c751e0c2286584657a311864f412850e128e16470ba1aa01aac06ac037481b980d820b5b0e7490ba855301001080284a04250a18453b0c096a44b582b180c02095a46bf235fd0d8086a80355035580dd206a9037302d6c0b8c9c56451f01f1108cc1d89065723258186c863002cd04aec2058168c103706114e3c218c8882c184508ca08cf03e2228f8195e86584325032580c780c36431804aec367c96a445950335c0e5c8c5f43890eae8200212850c2286f646f721aa00d540d9e037001ba41afe0d970372842e90a080b5b04b5825a9119e07c4451f014550b8c8c6a02160b36825021285097c04a20303025a9158c1d2c0e9b217a81e7e8aa70923074551a9c0dfb06ff1d478e4507218308a7505193c86220623074f032c432b9195e863c0e9e22718503c1849147c07c4423306b212442411a3a540ddf03791d2d86ffa1c050d500d56037801bd017fe307a3a508dfe46a71d15842b898783452180438a40c1e469b832b9195e863c051f01f11154c04660d64271e10e5c89c6064f81c481cce14461b8e06e805ad8b8e88d28c9e825021a290cf41c6c430281818399e1d040e7d271480c2085fc05fd17488345237ad1bdc8d4e035501bc81afe070a030825b8c85d412850d149ce40348271480e108709470b218411a9c06a806ab0377c0dd206e605ffa2d6c12d6096a446781f11147c715a39c41c520c2104a04308a1a2917fc0d3704ad235f90d8086a806ab01ba40dcc0b5b0e69217190c6432ba0c228c3643111ccc86ff270a11a9c5de239948a3e195f04004250212850d1487c444678119812d4896b05630180412b49c6b035f235f91afe8f3f46a701aa00d540d5f06bb036980dbc06f2037c81ae81b1e0daa038281aa40da20610433901a681a741c78032c214800ae20aea055307225121c1c96040da13c809188a7b4293223d8137414ca080084260244812711f4c88ef056b8279c0cf0097b42a321ca10e2039da08008936449ba23bc105e097b443da16380e52884e031521c4814fe09ab039703e9913ce27fe0802863c055306cf935908cee0397254100e24041543948241c4bdc714860fc2a9c0900093f44bda1c890e241ca60aec16c4435f235f91afe86c046a701aa00d540d5606ff01ba41bdc06e605ad85e2c32c443fc0d028aea0cb104a1437921bd11a9c0d56035f0371c0dd0070105ad82e390c0c10ba44b5825a9119e07c4451f05edc32c418143484181860fc12851176045c07ed83edc4b545b88b18c5b88886410050e4a8e4e43880389c1cb60e2633e90611464b06c3432cc5b1060fc325cdfec1aa0384c2938297437f90e028d4e06ab01af80de816c40c210d4e2e851c1b060fa18410bfc0bfb38270611437921bd11a9c0d5606f581c04380e30da09408611434525d091a9c0dfe0e03830d91bdc86aa06bf81c28b9f431fc192e32ba17f60c9a030825aa0657416002dc486864c9a0725863f86598308a18140d448c67171f1bf342f71a0182bb05b00b62412482a246f880bdc6c121a9c35da31320c1f430821818c47418450aec16c44657a19611afe8c460355037b861b411704b54100509428612468b217e00bf20d2e03bd03c9c0f6407dc03f201fc012be06920dbca396d0e5c8e5e472fa6ca90e200712071381c540c940e1f0398839ac0e300e6703a603aec082a8416045b0138811bc846e45cd013200b00057902be02678143687a2450726e2036869b7e431106d4d18b605d105e78211d1fac88ef0dcb010010c228caf465722ba818f60c3646f5a1be11a9c06ac06bb0355c126c849c4213081b8200218451bfc870046a701aa80d4c0deb03710206d186c886b063d816642d441849193e0b770d9f2211d13d40a3b463781a21176e1a1a0cac0c160da1a2e9917be6d4e080286124503a2819359012bb4271013a409ec0c76031d01f19082a87d4451f015980e228712039003a7817361b5d445d83f6d36720caf46ff23538d6dc11b9133c0927179d0401471d21c790e200e27070f83978cfa410050c248c3704e3040b0140e8415472f2397d365488b6071381c5418b4071e075d98b5832b01cb93654871203ac8651830924aec0c428a0748e30ea78308a1928192e1b2a0503a2819359012bb4274813d80f8c863003ea228f80acc6b8a08028e5b4397239790e20071207138387c1cce071e020aa22d809c4676e0d149b1446a7037ac0e100690430286c312d50307a1bee0dfe032c260c8190e8fd6431819e586238d3b8308a1928192e0c364318067940cb08c7b1fad04014250a18491a2c8656060b06b4c082a8e1f4388a1c400e240e3a072d81d041d2c0eb7074f03a98140e8a06495da18e818ec150443442343d12bc0d2a02c0011b911be88bb0d6c136a861b21bd91bdc86a80355036781b2e6b661b2c06ce02820514860b0174416ae860a02ec8bc68250a3459116c04e20503a1cb9358a87120557815681cce286e140e8a0644f512bb8200a396d1cbc871007138387c0e4a071e34290e26438b2389c1c5c6a960e228bc643890e9e844b07e18200a1100112c044503ed03f580fd80eee020aa387d1c4c871643880389c1c5c0eb703b001d580c248d164a8224f2c19dc0ceb0344a18850cd234be080084014250212850c228612468b262640c20986045e781c210e12870a470b2385d1a9c06a80355035580d5806b406bb01b080d8a0da6036f037380dd80ddb06ff038181ace0d9e06d501aa41bae0dee036601b04195e8ba7087f85ad412b4864a0623019381934096b061b214100c600c6603188626c307e8424020101094118c042804df067611354055a022881005094298af055306764345284140475023ac11dc04b203c223cbc0f0c9a39438801c841cb6049e05032281d1dfe89e7027085db80f128f0f4333061040a925d960c248d1643a703a9c1d7c05e44310a4f2c19d609c60697a281d0cd20e5f4344a1c5475dc10050c249a1142c2816180fc287e607bba2d5d0e828e8643a221c401c4e0e2e039281c780e6016e20503a2868237410552dc408b608dd04014d00867cc1fac07bc495d8281d20580e5b472f210550e200e27045b01c940e3c63fa08028612468b232ec0cbc0f7f4687a3add1d768710038a8387c1cbe16cc082b04014309267940a0c8731439921c401c4e0e5b071303aa8140e8415427286218200a4aec140e902c080b81cb9082a8712045b0399c0a22857c08dd19d2094104a047f5263f5315e0aa60cdea62b52edc0b1e05b7a12d8093285490cdf01005112c044507af01f680fc20fd603f603bb81f4c8415433c1504844b079083f921fd91fdc8fef4ccb065fc080284a14309266210824089f076ba1df81ddc8eda4cd203b39133c100c471d2405d0e2009c607538621825025db8163c0b6f425b012650a920a97076fa1db915ae09e7066d0603451b410050c248d16432b016140b0c0b0f03f0a2d5d0e82871003a701d682cc22f1a0cac195707a7032ad1f1e0f6e495d81d69238c281e080284a1468b2195811d408eb047701e111fce8feb47ff83ff80ffc0ffb07fd01ff01fee0ff60cb203bfd133c093f4390a1c400e9c075a0b3085e4825025db8163c0b6f425b012651fcc8a9703fc23c3d0ff284e103fd07f48200a184932a089a7026a01eb01ece64ce094099314bb702c7816de8452025b012650a920a970c9ea64600fb40fd607d321f3113ce0cda0c06116883df01ee81ede87b8433c0336813ce0d0f48b421c4075bc281d238c45a2325007da07eb01fb00f788f3f495d8267821ec281e08028d16432b0644d323088b6020aa387d0e22871003890396c1d6c0a07432a2349c95dc18491a2c990f465d84aecb8dc1ef80f74079a47bf989c8200a34590cac17f943880387c0e4a075a020aa195109c40d27034a034a8202e63fa1cce87120eb916e208dd18af0553063ad315a976e058f02dbd08a40401444b011140f200f5e03f083bb80f7887c44c0a84158c70863981e9c0786076d18de8bf8063240f1207a9076f98de87c3a5fc031921f4a080298d307c783db925760a07481601cb9082a8712045b18b08bf80632431568fab03dc25db825760b1e0503a62cc5b7c128130821844422902dac096c18c142a4849985ed217610cc00cce4547829fd0aca0a3a4735a1c401c740eb7023721600344c1cb908a40712073396ce85230291c7b74225808923cfe315007c44bf80fa68c5225fc00fa007d4314507c203e30627c1e6c8f8f313917f007d581e71133c52a6080088bf3125068a437921bd11a9c0d56038401c04bcb4206d2f0e0b6f420c88da825021a2917f605fe2e9104a04308a30790bfc095a435f235f91afe8d4e035401aa81bee0dfe0374837b8195e90ff062302d98190e86320b8906114c37a18c830d085c44bd18d7e8308a30d9190e86f6467b81aa00e1c1a8a0c2286320318860dd0d4486ea46ab0e1e827a04158200212810c22868a460f218410c0a060605c301a4119340caf46ff237fd1a9c06a8035f036f81b9e0e1a04ad22db90b728abe0312020dc163c8baa1a770b6f44bb22eac58f42b9815be29fe0800881b4232211580a288b6f456f820e84bb412810bfc0b6604ad213082e24184518f60c7f061b237ad0dec8dee46a701aa00d5406f206ff01ba40e14068a4657a32680d208605060f22d98183e8b460b890400445f85e1c1036886f11b50b5b0b890e1f4388a1c400e240e66039b0287d15de28ea1cd687102ff30d370d2106f2437a235381aac07012f6f048817b507084384a1c291a9c06a80355037f80dd20dee0657a16d0bc5c39981d6e16a5143f06310d45092b04970152414fe8adf12ed09e7056b828192f0428de080084a04308a1a290d7c0d8706df81ba01bd607080bdf832bd1bfe86a806c3036f81b9e17cd034822fec183c861042dd218180b48062404ad22af812ec8bab041d0b1e8200212810c228605060fa3079171e8b4602ff018c812b4856a04c3a215c59b418450d148c46064d030d90d20863203028b8f86e381ba01bd60b5b2f1704004308a31ec18fe0c3646f5a1be11a9c06ac035a0355c11ae846c4417010d040dc181460f41aa0374c12810d14979443028181812b486be4360a35380d580dfe070b832bd19341a42183c85b605b3832bd171c97721bfd055e0a15095a42b506a28bc0861183190c36842785c682708a07820021281117e04602e130632166d11c61cd705c64657a18c8188c30da140e8cda09d104a04308225bc24e412810d1486be038405b8c4ad415b02c0c3538374458d449f416405ad4149853f417a8ba8438b83a245b1c354c17a82e02061042fe05d0860fc2a68b7e411e429941d05220010560bd45ce62e8886a646aba35380d580dfe037c16e782cf04158200a1d051d0c871007138387c0e4a071e08420415825021a292e020610460fa17f00c0c060504ad21a410d8286ac1c2f162e08010539149d04a0434521af80e1016fd12b504004433821b840dc44ac20ac12810d1486a64354a35380d5406f206bf81c282e020610460fa5bf84ad41330133625aa0802893e449fa10c0b234256908f41272123e059e178f07120e45040042f501271126e88f70487881b850f2281d1cce87120e5d0eb71a1f0937435506bc872f0a0682fa0267820fe5b7e0b2005f216b504014503a2819138e09eb082b095a4453081b8200a223c110c10561adc86ac0381065882f502fe83084229c40dc17f0181c1a42221004004308a1a981bd60658438021aa80d9204fe44fda26b8135e081b44ed8c36837921bd11a9c0d5606f581c042d6a19620bd4184212b4847809390bfe0d2104a144cd013384b54100520ca10b7082b0aff0d1304a046ff237fd1a9c06a8035f036182d88095a445789768200a20f808420510457b8a1e82710a0784d58a07861b21a411bdc86aa0e1505a416dd0bfb0c2104a04264813284ad4256922101afa096c14ba0a0a46f22d521c0215dc86a81b6f12611b6d0c1e4303095a85ed0610828285098308a18f8b254281d0a048a4613df0c364b218deb86ff0caf83390a7e83540dcf8ae38deb8a1c06f483550e0e8380a355837a41aa86f3c2be8344c1494503c15e8344c38b80eac41b60940868a455502aac0aac0aae03b903c5c0f540f5703eb03eb81f7607de0347059242cd6863c2d1704ea0b268a7a820b04158200a12850a4a112105cd8443d1d4e8eaa4910a1c401c4e040e0390841a91c9c114a049f217482214091a07db211b92ce625aa2ce2188608a4045c2c650d1649e581a250d108669033b0d2f82929247849f21c850e488710071703af80ebc53fa0df086ac1aaf0d460ca90e2703b013cb830921c592cb20e2e03ab0621868b2387d1c4c950443880389c0cec0eb703b0034bd0cd21a26229e25aa1b5686aa06cf912283200c36827481494b0b424fd09041056224486ce4b1a0caf8390a1c910e200e2e075f01d78279606780d1104a1449f224fd123608fe12d5048e12d50d4e1bfd11080da9161d0f7305d2045d8470823488df8435010e040dc589c09f886c9435501c0032c4196108008dfe4380235380d5406a603648206d083027ee0c9c12c520af0481049fa211d0e4487120e3104f80aa801924080286124aa9057612bc615e703e4a57b8202e0a0745cd8396d0e5c8e5f438801c480e2a0e1f075383af80e740ebb0310a52581e74915802a4810551f3e89e709e5819b00f8286864961a1508107c29ba135615e1427201c401c740b9b0abc1568854b82a3c1e7494d11f3f0612461b9514870f85451080284e50272010550f9289eb05478f9f8309256c023d015b544d5857191c74871e43880389c1d4e0ebe075d0188527960c5e05ef868986a706f285cd84560295212bb079d21ee5132c11bc4577219381b6e8fb64354017481b360470422905098503a2e6c292e0f3a44cb143a8309218882b420a07472da525c0e200f3a4753826580c428aee44f5036d929be1f060802861244d5856311c74871e43880389c1c3e0ea707430188513dc0c76020aa1388108c07b945ab21930173446f20802861245cd855e113d409ee031d01f052586883f020aa387d1c4c8710071383adc0ec013cb05ef868888af8db68309218850eac8e2e038b055650ba40fb6464b8196523780dfe43dca3538257686ce229b06124270813900f7291bc432703ed923d005d20310a4ad4aacc1390138e062144f704158200a237d08e0842e020aa22d825901ee60802954c094304014250a18f02a6e8a3e051f81f050f7284f404f504aec202e0a07472da1cb90e200712070f81c941cce0415445b011b9119e0518257b14bb0a9987c18285013843dcc10050c2494ec4a8a230dc0c44149546a7037f82a2e0f3a42a482a5c1f3e87c944f5813900cd80a07481602e6c0e5c84154657a1c480b28064a07570c5f8a4b85344224a281e080286124a7e83ce9292e05f40a6885361140e8f9f44f7018e8151e07c944e3810551c3e8e2643880389c1d6e076009e586888200a18490a920a9707cfa1f2513d604f60310a3a9d0eac871007170396c0e2c0a0744e384158308a533d188c0c470312853881e74899605772537c6db4525c140e94dd46a701b38891436681b4c050a052f045383dcc10050c2494a94310a217c1d4e915a127d09eb027b14a98a4aa35381b6c0df70577226581e7494c648f190ff8308a321d0c6006310a54a145113d60d9f47cfa1aa81b5629ee0c2289e7027a027a81f3e94a9079d226580a920aee46db235380da80deb0382029ed21fe063125bf040143092525c0be80a0749108188509ca0c5e020aa387d1c4c8710071383adc0ec013cb0d1308b6143705f4248d05f0248d06114367037ac186c8c660a29061143eca2e7825b60f3a44cb02f5c2758144403e0a51d918f60c7f061b237ad0dec8d4e0354036d81b1e0d9e0577215240a28925c13cd04e9224514390577251c00f72945d427491568a328497c221004004308a37ac24f28c364934220ec106e14260c98065948de237f909b80d4e24f3086b021c881b8250a1524152e0f9f43e4a13840ac009ff472da1cb91cbc871003890389c0e4a0731075f0399c0e7c0a0e09e58286d0b02845c02b6096a89e404fa826d2061243dca508c13fe8a064316050d815dc8dba46ab01c0432c410050c248a9703e4a271c0c8a062143aa23aa90eac87120713838b80e6c0732038b01418082a846627e504014250a1958182c0e5b472f21c401c4e0e1f039281cc41cd60ebe038f01cf80e98050609f92442808d208cf096d0105512d484160964011c1174c8b5f09fe82bb90a920a9707cfa1f2515ae056109e585818308a36d91b6e8d4e0354037ac0d640d9b061b211640c98285e146c8ad707cfa19610a9207014577235586dd412850c22863c063d831fc140c8c36472da39791bd687100713835380e4a0731075f01cf81b6c0aee42a482a5c1f3e87c9456b84f2c0b02856002b08141812d488cf22d10d16435281a90697c100109d209e707cfa152415dc8db646dba1b711a9c06a8035501a980da80d9b035e01b8814f48489040da10e40938841c020d020e80a1205a9498e87b98309228f8147e07c143dca4da509e809ea095d84b01116c1399471d21c790e200e27075383978812c26f8297412850c248656060b011b908e0846904678146026ec8710039281d141d4e096a45af01885158c0a1b4733a1cd11cd487120713838b80e5c0e97038c81d20140e8ba6462b0315c108e84bc16ff04a143092396c1ccc0a07450f2286d18ac0ac60310a25a920303aaa0b802e9a2694136304ffa2819138c0645265f04014250a1958182c0e5b472f21c401c4e0e1f038d01c941cd6071e03a60105508cc046e446fa49f91176045c05d3225a90b900491086504a1432b0305809c408b604ffa396d0e5c8e5e438801c481c4e0725038c0399c0e3c074c0237211c108d208cf05d3225a9158c051145bb8241c423c18490c429298265707101c7504a1430921885257687544755211980e240e27023721cd81c9c045c050d11658200210050c228656060b018f018f60c7f0320830d91bd686f6437c235380d5006ac06bb01bc81b54070506ab8184117ec12df05032396d0e5c8e5e438801c481c4e0e1f038d01c941cd60729038f01d3025d404154212011981036846e446fa49f9087208bb049ba2e99121c4a3a080084a1420b022d81036846e44358233c0938896a4477927f82748279c1f3e867214f70bde24ad08be0597819611bfc8dff4380235380d5006aa06e381ba01b3606e202e32169916b685b102d90a178229022dc253a44aa2374285e238e105608dc88be08848a278200a13d013d440be12d48ac614370401430921388138c04154310a1c591c5c1d5a080284a1432b0305813fe8e5b4397239790e20071207138387c0e340725073581c600e52071e03a604a34082a8466252d0fb646ffa19380d500d9b142f0e3a43880ea782372237d24fc845c045d825a9174c891a02e404328200a12850cac0c16045b043f108dc84704211011a4119e0ba644b522dd8158c25ee0942846e451da117015b625aa080086114353037ac10369269061b219300cb291bc4380218a40d5406e202d32213c2d4c27788ab4184522ac8c6a032c216990e0086aa0dc50d4e1bd706a81b4f0d9b4354037fc32c410010a2884290a2d050942852193822cc18452458863c063d831fc186c8deb437b235380d5006b106cd036981b3c124505032454490ac13a4229a040043092485424420a0744d5844880f8289ea04f3818851f3e89c6027201ee50f928a3f0284a1429151e064e02972106822cc1849230e11b803dca28fc240a12150503a27fd18dc10244200a12851d4e8eaa43ab21c401c4e0e2e071d01c841c9c0716241304014250a396d1cbc8e5f43880389c0e2a0e1f039281c781c8e0415449f224fd107c462e0802861244d5846f10c98064e08e28478109d211e80310a139409c8041543e4a387d0e200721049f2243822ac065843e0a37f913ce0d4e07cfa1b50151e29ea0c22863004f5030d90f8286f6435403678891410050c22861248e6818850c600c3646f5a35380d620d9a0284a1165082c0415470fa1c4021a60e5b140d04014309213940c58041545032387d0e20396e08028ea743ab21c401c5c0721038b024fd084210560a14865946cda1aa06ffc10050c2490f608cb8467109c409c60270810550c4287c9470fa1c400e42093e449fa243811de11a4231106260d0304e9027b03e7d151e0a7a486d21b511a9c369a0c248a0744ffa31b823141886080284a14753a3aa90eac87100713838b81c740721072701c58874c23f88724184918ae438a0c8a281a0942861248a88458c22bc8a3e051f81f050f7284f40233027fd140c846e44e30117014341168438801c84127c891a04b521c991c9c8712071381cd81d54051c431b06218250a1c941cd6096a456d8a36838f2389c1c8c091f127d0d4e0da9115908698a06849fa3a9d0e201c8609d204f403e0a19610a288dfe46a706ce88840deb872da41150e201c9609c21f2609d204f4089107c18200a1849147c0a3f03e0a1ee521ec1139020aa1c591c5c075608878281d140c89c604f506218250a13d008cc0a0642372443d08b80ea7475521c401c4e07210727024f9123425aa116c08b703dca3ed9147e415e1f3e8a8f027207c9851f05148200a38e90e3c901743880389c1c3e0ea7072303978221e093e449fa28190842085f082b0c9e195d09ee0c430612432401918310c1740811c44203534441d0d9c8d4e220d08be22090dfe0cb10622186d0466028b07c1820aa13d050341c4070fc184518f40c7e186d04a1445b0211d08dc88fe0467896a8200a12851cb68e5e472fa1c401c4e0715070f81c940e3c0e470822824f9127e8415447f022d812d484c408dd10d30503a41450e5c88b6024101c480e30211e135604e1029707c9825021a2917d605f6183d04a14309215501e2e0f5707d701f700fbc06450647818851d4e8eaa43880389c0e420e4e049f224fd091c048012d504a04345234781a3e256a094087ea03ec895a8200a42b0127e8e464723a389c0e2a071e0743811c108402d6a0802883e0211011c120de2d6a080284a1430923058127c872147232391d0e488710071381c541c5c0e1f03a701d481d4e071e072f81d78082a8a074503220fc09ca04704237218850c740c7602f321a21131c05c90352060a8250a11c111be88ba0232896a8200a41d0127c8e464723a389c0e2a071e07438237d10bc16b20802885b02180237d0b58871e47138e868309232380c88188608028e3a03908237d10b624fa1c3e8e2643880389c1c7407210727024f9127e84a142382237d12ee04c412d505ce0327065982e9016445ad42e78190c2d3e08028612481ba1c401c3e0725075381055208a0a07464781914310c100509428e5e472fa389c0e2a071e0723824f9127e885b048d011b912ee25aa08028721072d824f9140e89ff43228217c205810561c8e87151cbf0612470fa1c590e200e2e072d81d58140e8c8f0c4304014250a237d08e088ce0234022dc1174041544b5238991c4e393a0c248e3a438f21c401c4e0ea7072f0281d13fe8c6e032406218200a1285113e045008dd04a043dc83dec4ad41001094086a6035f0206d1f8e256a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20878 24973 == neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20878 24973 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 4 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 13 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 3 1 (by decide)), (sz.scIncC 4 2 (by decide))⟩, ⟨(sz.scIncC 5 3 (by decide)), ⟨(sz.scPropC 6 3 (by decide)), (sz.scIncC 7 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 4 (by decide)), ⟨(sz.scPropC 9 4 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩, ⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 110, 113, 128, 145, 169, 193, 213, 215, 234, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b64 b72 b84 b96 b106 b107 b117 b124
