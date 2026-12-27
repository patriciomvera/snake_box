import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 738254851) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044590043146) (.fork (leaf 87420906365063) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 79724190736521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520417992845) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46731190509573) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 13745439023113) (.fork (leaf 31337759285257) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (leaf 3959644171))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 10671579275)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 88859811120682653817520134)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127548389367904913555996806))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 131403384971407) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018)) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573477) (leaf 134702859460773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 135802505322675)) (.fork (leaf 135801968418983) (.fork (leaf 105015642742935) (leaf 135802505322663)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))) (.fork (.fork (leaf 1515577) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 136617030286623793684693124) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57729796874309) (.fork (leaf 44535120437257) (leaf 57729796874249)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 128106595147973)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 129206509478091)))) (.fork (.fork (leaf 1679437) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 130306960629957)))) (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 122609439662223) (leaf 131406606491791)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412361)) (.fork (leaf 53331750395977) (leaf 114912858317001))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232641470535)) (.fork (leaf 52232641470487) (.fork (leaf 47834326425623) (leaf 52232641372183)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653084887) (leaf 135804250415255)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (leaf 53332287348761)) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (leaf 142661511833270045606740120)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397308512430458470552) (leaf 142662397308512430324252824)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693)))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 130307766132963)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 59930162339885)))) (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 1957999)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 132507192107241) (leaf 141303419363565)))))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)) (.fork (leaf 2023543) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4309261) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4424141))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4522457) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 12550783022) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 12550848566)) (.fork (leaf 13087719478) (.fork (leaf 14698332214) (leaf 12214689846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))))) (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 14698578004) (leaf 14227955796)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 14698594390)) (.fork (leaf 14362173526) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x871285a907ff915650954074e03b601e301e4e0f2e03cca3cdc8712c5397f970fff21e0915310eb40eee078f81f100fb00fb703ef21f80874438571e8f0fff229ba14340eaa0eae03b903b9c0f1a07c907cb81f391f3e07d00557114e909942c6604a7b77983d1227788782b2821ffe453207fb81fc01fdd135a173ec38961e090e7c8a3485d6030a01d841d8c077d077f03cbc0f9807f81dde1130c8782094f1deba16000b0235e604ef8ef983d442e7d0cb4c3894342913d118de066103b301e080cb80cbe04a7814200ac813db436ca1b691b6c8db7468b01a300d1c0691034501a741b2c06d8036481b380d38364b21d0a93d0507c343e02c08173529f2171a11fc865a626b216c40b64075e075f81de81dee079403e501fb81fcc44c321c4a1a148782094f02b2017350d988d1603450d9316c96058002c088c3013be3be61e9d438944a7814201ffe438961e090eb889848886074b01d340eac0ebe03b101d911d9c09df1df30181474fd0f05a44d1040884844b907ff82ab80ac844ba220a07aa82654477865b30e7c8966866d07638277e219512c5099510ce0ac844ae07a34415847fb0e250ca8068504ef1129d0919064a886488ff465b30f040a200511051301dd08008858002c11120847f04495215202858292043db1ebd42a421e08285889169490097c23d790dcc84ea06e73316a15210f04142c149007af213a81edcbfea453736c1872f2397d0dca0dce038501c387842227b07af23db909d50f6e1ffe42a421c4a1a148782076503c083e780fe20fef03f32ec8c783485801a728f6d125f0a4ec11d481b910dcc8dcf4372837380dd00ddf0385039980e1c06f8038404d9088a0845e132d1112d08c484ce0453923687ff83dd909ac443b42754437865b30f0408bc265a02312229c09aa04e544e7a1330130c062e05e7233790a92064869b90fff04df0135887b60f67425a0229c145c26da155d108a196c8aae22112159088508c2f030c03bfc199c066887974389432a01a147b46fed21ffe0e9e883b0564220fb10503a843ffc8834878e03ca90fcc3cd43ffc882807aa47a301ea413bf0f1a8712bda0443b816018d3432d91ffe42a421c4a1a140bca0c76031e019a819ac0cd703b401e100ff88fcf44ef8f6d1086c43f507abaf5140fd8c3f702b202c39ed050e258782ff6a8712c3c17fb90401615210e25095a04ae04af01db40f30079d03c8a16a40a1009df1d7ba15900b120a1621ecb0f6d09d4078a462b8ae0817fd062a87128685798f08ff43c4a188857300a2e15ca8b8dd40841391470ba11740dd4048e437e14be82c210e250ca8068521e0bcc4a1c4a19500d0a0b4f02c2418e87ff814e00bcc075903bb03c781f0e07d903ee01f741f7c87e103f10253c13be4389432a01a14169f006a1ffe0464074b83b5c1dcc0776077b01df80f008f061c2b81db90c0b0e268712868526e70cb642d8019b81d7c0ef6079381e540f9207d807ef03f7c1fce07f404a790e250ca8068502d48277c7834bb2302c03fb487ff8253c76f63b6d1dbc901a876bc0fff215210d2d0994435f07fb81ff00f00078103cd03e780fbc0fbe03f803fb81fde07e643feb0d8086c285ac1daca889d0e848e87437281ba01c6e0dcf03980d1d8233805882b3905a87b1904e982773d8021aca3b5c1e3e0f2f03ce3af6a1150edf076ce3db51db30edf876f43b651cf983f1c13be3b631da4816a201743ffc868e43325eda87818200a3ffc095a04ae03c701e600f34879d079f2d1fc1e1e861104ef0143009a08702438221b940dd00742039cbc4087ff90a90845442a907fb81ff00f000f9e03ef03ef80fe00fee03f321ff50f54850c1a7290aac0b5042ad1daca2d581facc2fb5ecca1614087812f8526688c5849d806e443732373d0dd2b9f70372837380dd006ea06ef81c080e2c070e071b0391c0df00708038884d900c8c338f215e013c48176513285ec85280295014b07b1cb4021ffe3d9942c2810d8087812f842b209334462c24ec037221b991b9eb9f70372837380dd00ddf038101c581c6c0e47037c04d9085b88505855d0fff216c21a381a6d0abe11fc88ff47ff834f81a8c0d67036501b3885880f6744538118908ac045e022e83dd9091c891e02432147a03a50a9085608699468b097d014bc8a370537a23fd196c8646028c028bc195e8cde4247219f073f0067d022e8aff87ff8b394671e1f02444e858549d9044102d43d999cf98f60076fc3b5b07e3ad4482c702d3808028fff210f21a080d0606840342814a00a54052c0296814b876da3b7920350edec84d684ad025703b5c0eda078e078f81e500f2a0f2f03cc01e690f38079d079f2480c22a486dc436ea34580d18069906c381b300d4409df1d7bb09b50a180611026821c090e0886e5037401d080e72ea8630c24241768d0fff21151099d76ca3fba8478425b5ec00edf073e63b671eda8ed9876f40fc720362b35c95643ffc1fee07fc03c001e041f3c07de07df01fc00fe207fd5a74045495d643b59436e21b751a2c068c06c381b300d44364c47ff82d5c1facad005ca822e5c72b0395943630fff211903fdc0ff8078003c083e780fbc0fbe03f8c2289ec00e7cc76b83db51db30ede876fc0fc784470fff1d870fef87ff9088c0fe012031b2592ac9cf98ed9c30c23b5b1da507ac87ff908390a1a0eae077381e341f0e07c907cb81f390fa0420f44ef8b2800c0a1e8a129eedee11fc865a47ff907d50b6005b102d903afc1dee0f2603ca01f281f5e07d903f681fb80fe087f207f30253c76ce85cd436721a385798eda21ffe418942820295c83660ff703fe01d900eca078003c081e640f340f9e03ef03ef80fe20fee07f78edf40ffac1de050707aa87ff813280a0a07c060e99050483aab9f75a72a3a99a7289031d95c10d817fc41cf42c03c289d24832d9155c24ec11d484be1499a2227037221b991b9e86e506e701ba00e2c0e5603a481be060e813640657a321c0c8a0cde45e7214880c581d9a14df41b042f281421d86432d98338866e075f01d801dec077c03ca81f681fbc0fdf07f38ed7177d20654050783d3d13bc3c2742c03fd1a0c6106340a103b6d07fb03e9c1f8e078604ef8ef98a7dc1d380eb40ecf02c4bffc82b23fd182840f3e832a02839eb0d01c1d7bc253c1ffe417e474b83b5c0eec07805dbe218140edc89de789d0b9f432d23ffc7fcc415c42ec017640cc00766076783c1c0f3807d103f083f9c0ff205d202ea03fdd76cc93db436ca34580d1441610a92a277c78402ba21ead058020ae83d5923ba549613bc93c21ffe4150425501d300f180796079701e6576f2865402b201625ff6c3ffc80803b6d2035101cc0f02079a07cf01f781f7c07f107f703fbc0ffac13d42c00d3a06c96058369cd05641d11413a843bb4808557032d91ffe05ca1ec88f6280f54850c118b0933449d839f711138f641744c8436097c210f069cc92a10a8e01b910dcc8dcf4374a1b941b9c06e803750377c1bec0702038501c480e2c0e56038081c380e6a06f8038401c440b5a936402cc10328819834192080a133023c48aa7064f04129195e862c06438cde826830388179cc0f6468b01a6408fc84690322832bd689013e211fc88ff434e81a840db8129a4243234d909321e5c0347012391ace08a6052f21189144e045e0264a1915a6dc3ffc130c04c407bb21f0109e2051c2069234580d3a06c006cf84a692306069a4840c089834c81ac808fc8a5e42348289c27b4293c817702ca11fc88ff434521a351a2c068e034c834f808fcabd00234823580b9a848642db1ac58266012d01ffe0f67426a813a81eec845e132d04e5820023ffc09a0c0a3434ea34580d32047e423ea235c0814847503e02131060e8b32611fc88ff47ff84a690d32869a468b01a300d800d9f035001b102306408905e73022c1ece84ea07bb2117808c4844a04530cfc49594229c188e4cbe08008b9f47ff82f9c0bf80986026201769195e8f7643e022a180c7c33ec02c8263305d4e8b9602052239c115c86be170c56f280de878e03cac06d99ef04d09dbf0ed700b0901a676b63c270f59074d76174050202e0ec38761639f31eda83f1c70ae07ac42b21017513beeefa13bef5e2080284ad025701d341e3e0f2f03cc03cf975ee89de03088f11c268414d08092874d078f83cbc1e7c850c75ef3b0e1d858e7cc76f43db507e381590805c3be60f590fff032a100ad0c280761076303bf81e5e07cc03ee03f781fdcbbbc1e1481ea113be3bbf1babbbd785570edd510eed1b21ffe401442c01006d110c0e9603a681d580eb20ebe03b101d9170ae0e9f44ef8edcdbd250065fccced91ff643ffc1e3e07c407db8ffb83ef41001173e8fff2002a14e00a74075a077703c7c0f8807d807db81f7977d434897fe1060580070fff80053ff978350eaf03ba01e380f8a07cd1e360f9e8200a20981d8efea21ffe0886074b01d340eac0759075f01d8876e21d927f948605217d058204efbfd183e281611fe8cf86908bc070455d788c687ff8179418dc0ece079b81f800ff007fc5d862fe65e0d413280882f31a0a8a05aa08ce21b910dca0e4f0597211a4689a11fa7f8e874e03b603c781e4e3be603028f0e85ff018147952f29608008b9f5fda214e00a74075a077701f607f7684361df52eef96aa4eef87f6c3be607a3ad799dbac160417fcf1a27f508eb603ed02ab87f5c3da00f4904ca1fd5a10d9fd0414207834bf997beb05081f5b216387f3e84361fce82ab80c0a380378353f911fcba1d800ef83c655e1022adc17fe95467834bf9342650f819e54c1604156ed5f27f108612080ba39790dca0ddf15f98fe001e9ef846080288ff5fc1a2238111ef2067ef03f7c47a7acfd0764a11dd1a26929a9e2ea3b7967e811dd68370401447fafc7108cc08ce0467811a0122e090f09248f7dc78f20a1602e501349134cbb2e1d91025bc179c85fd05fb017f0157e85605f920fd3d1cde8739473b2fd190dca06e806eb815a00e520e5706f3047350b5c8579168f0c67431aa299c200a8742437281c481cee12cd13df0e6f439c21ce50e748e764372837380dd006ea06eb81c541c8c072903a1038980e40073c072b838bc1bcc10051f96015c1259a09ef453308c782e5016b9168ea3fc1a2ea15f90a30046014df0ad70633a1ce11b9c0e260397053983ac027be11fe8cb65f8a216d47bee3be81e3c82858b17423fd196cbbe645b302d9c0b683ec41f82a38fd0e4086e506e7039780e060a1676350a161f7921b941bbe0702071b839bc09a4bec54986229b80c6cbef70af18abf8200a2a380ad80415421891cd8200a17280e520e5e1f6721518151c0bce5df981055154c342d42b021c110e0a86e8037501bc40e72072c02d72fb550ad808c748e6a29b80860063542fd0b478200a18d918ce8a6e02fd0231908602d1e0802856e456f230f808a20bce5df981055154c2afe0e04ec6a0dc886e646eb21b941b9c0dd70381038fc1c8e0732050b0269977ec3e94179d08ff465b2f85d16cc0b6702da016d40ec0077c024501f917cb085451f49a184808823ea4450b3c119f5121b95f4fc1c081c6e3b36157f0e46072f0fa50179c8c3e02b721c8178328dce029b01ce1b3042a7ddfa43d3d7ce63e8148ce244600dc88dd643728375c7a8a0e37071f8393c0e6407e942af215b958c6461e0802be71480ba39790e6486e506eb838dc1c7e0dd6055f2e09c082a85527ce505aa1ea287e98200af5140fd2916142d5038dd0e38960915da01b941b9c06e40394839780e4007281c1381655082a855208e0a2d192bcc8430053708c69f2b0f6807a7cf90525f086e443732373d1bac86e506e701ba01bae0e3f073781c380e1007321a198135447f0366043d8a14c9f18cf8c147f08e5e472fa1cc1797886e506e701ba00a620e3f038701c20686604d503d8a89edf10cf8800f62be21462b8117815fc8e464723a1b941b9c0ddf07378397c118c8a6e6cc13ce20f7108a71a19a61110e408a6e06e7149b965b211782a9a1b920c0a3e0f1f090f799086cddfe7c200ede777d04417bcd0401447fa2238111e044903a821d717834be041e5b210d9c01c15140c243df8461f0188078f214d805e722a7c0afc8e465ca48e4791ff0adf8381248b1ca943ffc7bcc8755077381e341f0e0f9703e721f400b1205641df30eef80f44b75676eb0cb647ff8f71d0bc40bc605e3830bc0c300762077f83cb81fde8cce03340ec390ca8058902b20f0697b9806344533814d814dc2b7842c0bcc28737a39d90dca0dd706f33d528200a3ffc7b688827020a03a580ed8078142c48f6d50ac83c1a5edb83b790b020aae6bcd04ca05573ca99cf9878687ff8f6b50e9a075903b223b3817fcf1761ffe3d8503fe01e640f340fbe03f32f665155c3da242c03c1a9ecf21590798635e678350fff03d528ea4142c0bfe7b210fff03feaf6340f54850c02c288c5873eef6420b02ef9e481824672b2b12036c973d8702b20161410ee3770118633c182d60ed51d37cf58076f23d801ebfa1799db4c1795d864f5dc73e62ca003d622ab80ac805891bbb3b758200a12b4095c0f3e43c8aebdd68fe050c03088ebb5133ebb08438121c110b5806e5037401d080e723aa11b262541590141415dcc419507aa684aa078f03cdc0ae40b0e1db9893c01e1c88771e3221609abe415c9ea841b901bdc58727a6a3d3d1d7b82c387a8e05641d990f069156ea89676640f57777d3b250b2ca367d1b4c8d16034881a640d20ebc60fc40b0e05ff0adfd14dc05310533014d538c410050ac805891e97a12b4095cf3460802bd2a429e814f80fc4f386196cbbe6463b018f40ccc0ccf07e7ae61c48ce3d000f34af3a41bbe86f04372837381bdc0e0e038681bb01c2c3d1343113ce68200a23fd0f6a84d502840f38d18ae045e113daae8149860635452301055099a048e42a50114411bc109208028a66029a84d911bdc8def437ca14200dca0dce037501c480e1c07090a74a27b908e004b4020aa1ed509aa08b71261bce382990299c0a6cad5e0c688c57026b2e3783de213a9e63cf36c1edebcd607afa13a80a10f34a18ae045e1cc2a4e6c79107f4a0c4408a711970a118a524f31c7afcf33c142c267e11fe8702438221b940dd00dee037884d914fbcf30de5ec10d85a44f13e7984858178352322031a214c814ce0536794f2b0879510e5e439921b941bae0ddf06eb37348200a23fd1ffe0412041302238111e048c024683b1c0eca87681e530750855bad229b25a60e85372b5790e2b69b8200af18c793084aa0256812b81dae078e078f81e5475ee85841e2384d18200af21d0a70053c029e81dd81e3c07c503ec81f680b083c89455fa38dd788a1c765610e6da50f24016080288ff5e3ea2238111e048c02468162457e6a1c52c913c72423201db01ddcf06a1cbc8730437281ba01cde0e870802960b9e3423b980f1807c403e50f1ac784e3d1a67e811dd0a609659966323bd8784006051e9f087766db0886074b01d340eac0759075f01624763285320533814d814dc100549aa83a1d0e8a86e806eb8373c0df45872086cf0fe1ffe0464077303bd80efc078047833be68381248b19ef41b940dd00742039c840140b089c421ffe3c36463701d981d9e0f0703fc83fdd13bcf09e7862875603c601f100f98f06a1ffe3c28444303a581d7c076203b223b3813bcef9a0882d39a7840878c03e201f300fa23c1a76fd062229232ca0479381f601fbc0fe71dae22ab9dec438fd0e4086e506e7039181cbc0703038e116b82e501b910dcc8dd64372837381bae0702071b838fc1cac06f6039501cc8134c84d25dfb02f39685a04c402fe017f408f00abf42b022d1c0a8a16ba187c05f20add06280af90401471ba38f90dca0dd70372039780e0c36c2082b043622770504776d12ae68ef399a6c99307b164fa14c814ce053605370401526aa0e8743a2a1ba01bae0dcf037d30a29584364c85cfa175876ca8b4f1de001ea113bc307b164fa14c814ce053605370401526aa0e8743a2acdb50dd00dd7021b0373c0df4ccfe13beedd6161e342c5a293b1784a7816a4776e89df02c13b759c2b87a887ff814200a0a0a0e1dbc8edec775a87941db387f087ff8ee780ffa8fa7079f01e140ffc076907e303fd80f0c07f607ff0ed6c155ced261ffe3b9807fb81d900f0007de76b10401465b2e7cd095a04ae04af81e380f2a079803ce83c591e1e89de0308813410e0487034372837381c4e074207130edfc19bc852259850518437d39f31f4f065468b539f30f0b0fff76e139f31f8d0fff025501e6573e61e7a155c087766533b35488c342b9c2b8e9f83c681f3973e63e9a08028fff02090ec343b2ce7cc7e3ce15c7a74e7cc3face7cc3ff4e7cc3fd41a15d9bc162876c08436766b399b1d9a07b683ca81fc573e61fda73e609de0f593a77744d05a802c102ab87662d39a444e87424743a1d150dca06e806eb8377c1b9e06fa73eb058049e105a802c10ecc5873410051ffe04ad0257025781d3c078e03cc01e690f3a0792479f2d1fc1e1e850c75e105a976470a162bc73b2f67eb3a55080bb42b84a7baf684a78b4d1b25ce50c80bc269909a4896f24810401426922699699c898704b71002869f21a395e641609d90442a56998269a763a108c09602441869f21a380da2910668b056562cbe34472c9333f74aac0405d1cbc873243728375c1bbe0dd668df39f31fed39f30ed539f31ffd0fff03b22e7cc3b4c1950161c3af51d81a1d35d4f4ea79080284aa0256812b81dae078d078f83cbc0f3804d004a783c3d155ce9ea196c870243822d310382c4775a1fc166075403aec0f233aa00f25094f05a70eab10c200b571d59013401e1e8a0e02c50ead9086c11dd43452345d0d1a8d1e5a74234580d18068e068f8361c0d9806a20358834f80dbc0d5f06c30454823063ac9473f25641d5fc23f90cb28658431f0192823ca987e02432797011ce5ade0e808741437401ba80de20739038f0231d68f018da73360789451701889a3741c090e0a86e5037501d080e8248ee74f40f0f4308813410e048704437281ba00e8407391b26a160138842d58753a094f73e704014255012b4095c095f03a683b5c0f1a0f1f03ca03cbc0f38094f1d46218400c223a7a1e1f3a8304ef813401e1eba8443230d17d145caf6a75021e260e04b9d90e0b399b421b0e9e90b14345f43a0a407c8b0c16a010ee375869cd0fff1cf981d900f00079903ef03ef80b503a481d262160074d0b4e54265013b1d25c3ffc142e3a5e5d1781ea97496ba551a3b043242338e8b61ffe058202c08d7980f54a3161cfb8e83521924be21cbc8730439921b940dd00dd706ef81be01bacd1d2155cd39a1ffe395a1ecf04e973e904361d100e8e01ffe08771b25a1ea90d1a850c03470e21c1fac8585118b0933473ee41f61ffe0580043b81ea90a183a0d430503078462c2f3a184c11422b8b2bb41d15214d5a394432467c82cd84aa4959c87ff81f99169c3a1f42748e7d110eed396142e0fff1d038e8240f548bfe1d072161869b2ae83037281b901bdc1630520601bc53236e57a6c9a85801741893344818e57a141c087773f9043605ff03ffc73fa07aa45570d3990b0012f85741b4e2850702ab86ee837701a36b06d85fb85568305030785e741618b184d229a72c10050d123983429c014f00a7a053e03ac83ad80eec0eef078f03e1c0f8a07d903ed01f700fba07e103f101034082005e01ccc0277c161ce7560dca06ea03a101d05939ce6a40f48861102860e6e4699234e642d4010d86c96868a4346ad3a01a2c068e03eaa1b301a7c06de08a90614c173cabe242db018a85be4a8a54254287982d20e6d46994364b6233068a4346ad3a01a2c068e03eaa1b301a7c06de05ab0454830a63eba733a0a171b162d3250b58399e02d201f551f5cb4e81759395c85abb4c98308021dda34c275da4541a2968641a360b000aae02c08160813be05a81af30a8950f48843603088e61c4e208745543ca375c0df44d9256f884a850eb28064298a9f3865b2e57d185e06180336019b40ec40ec703bf03bfc0ff2396f4308018440f52b62c42c0016040b0405a86bcd347c0633239bd1cec86e506eb81b901bdc0de619a0210d825f0119c03d4ad3990b50dde2155ce516134cacb109a50a0e08ee963484ebb480846b047c82002213808f4059a0205220bc2c8c1c09245ab942080085cc48c7211d0127c847c42132cf28372837381cde0e86260137a302d4393a872f21cc10e6486e503740375c1bbe06f806eb33409c000e1c1086c09df065b2e4a518ec0c77066b0335c0ed0078407aba1430499e8e7e5bc387409c92211901d2e0ee6077b2d40847fa32d9721038b342d802d9816ce05b5075f01d800ef80f2703e481f601fbc0fe703f223d3d0c22050c1c1c0d92d0d1a8b0e03470c9740dbc36250fd308ff465b214340a2005110289028980eac0eaf03ba01e300f8807ca03e601f441f1c8f464308814307178858002c1016040ab215b4163222d5858b236cb1b25a10e810de37381b6081f211ebc868a468ba1a351a3c90a944d323db96cc88d16034601a381a3e04bc0258013a81cbc869406ab01ac80d9006cc069781ab81b1c06de06c301b9422a40b160737818d50c4a38bf02ce21735683e184133f9183a04e321471ac64d92d0d1a8b0e03470b1910dbc0b5608a90c8083e44e2950c2210cd48f481d401cbc8730439921b940dd00dd706ef81be01bacccfe080288ff5c490e2590a183893423302338119e0468074b03bb81dee388642c025bd87a70e2410b00daa270e6b2821d9e0f075aeb38721c46222181d2cb50e710c0750076f02c38688edeaa0dbcd89671068eae0773aca09c398b2810ed80efe03bc2d92d0d14868d4587034580d1c33e80366034f80dbc2cda0ef30b0e6d37075a07772d3f9c32a1d600eb4077503e201f601f7e07e007a3a27785a44cca670bc8464074b83b981dec0f061c2b876e9c2b231b81d9e0f0703e883f9c1eac89de594138501c23a14341d5c07c91bc007a2844303a580eac0ebe076703a7d0a1809de16913517847fa32d913be382545b302d9c0b6a076003be01fd00fc88f4f43088143069cc858019ee0dce025f010a94acaa10051cbc8e5f4372837381c7e0e471c1381055116e04340afb054a02288ade847fa32d9700885100288828981d5e077403c601f280f9807d207c723d1969cc86110286016000b042c6445ab0b16467b837381b6081f211ebc92f81b6003db95a0004ea1678b58c9a73216000b040581544b0b9f432d213286fe085d605d7033180ec2077d077f01f301fbc07f804ef8d50d10eedf2611fcb7e24242814340eaa0772077383e180f920f9f03e80b19813be37c9625f37d8475f03bd81e4e07d807f3821dc6ee00b0e1bb8b4e682002df190812074c03a703b580ed8078c079303cd81e6e0790443b8277c5c6ab46a02c001609a254ddcc6f828756077301f45b164deb413be0b0e043b8100111fcb7b94204362f8f9682e7d6f5e37b142ec01d986aca0bfe334734e6450bad71863703b39a73411901d2c0f076c592cc546070433538720e5e498d333f82c13756865b216386ef48c6e063b031dc19ac0cd7076701da01e0c0784079b81f400fc00fe603fc016986f04b78842c00d1e86f1608771eaf0611028609334657cd3a1b25c1b940dd006e406f701bc59a04ddf81eae89de169134e69bb80ddd0161c230c69cd0bfe6edf34e642c001609a0e4160410eed5f20b045b3e0b02058002c135e682c096c584ef823fd196cb61e42d20dcc90b600b6605b3816d41d7c0760077b01df01e4e07c903ec03f781fce3755428603d3d6a28aba302c001605af3417286a28858002c0816086bcc0f4f59ee04be06e0205ad5b9b2dce0134c95954200a39791cbe86e506e701c601c7e0e471b9982b7908a20460020aa15502bec1c0967c41c12261834cb0e350401911d04019b2fa16000b0405811abd0dca06e468886074b01d59b08411901d2e0ee615e22b281b07423fd196c85ca1b5f88c306af8aa254286014340a2005110289028981d5e077403c601f100f9407cc162c8cf701ebc92f81b6083db909d436cb095084ab02a3836d91b80816b50b30dbf21cac872c437281ba81cbcb196080087c85a0c8dbb90d3a8d16034c811f908fa88d70205211d40f7a865065b10400447f24a69090c8699434d234d90a3c0d16034601a380d8006c406d78359c23060a5e428a8ce1c081488ae67e108fe434521a356cc8963b068b01a3868320699069f0121908fa88e7097f87bd82828db010f7a8704497f8cb2c0dd011fd039c95859a168bce822f33d78282b58c821b02ad86d6436b51b5ba1f100f9407cc6d5f2bc45b4d9f2d877703bdc1dfcdabe0a1a0eae0773abc49b56a1329ac1cdaa16d4c874e03b601e3164fc3d180ea0d5fa080288ff4286056d06d34369b165021198119c08cf023425bd9349abf3847fa32d90b940511051303abc0ee8043a04378d92d0d148d174346a34791a2c068c03470347c1b0e06cc035101ac41a7c06de06af8361822a43664472f21b941cac05ad42cc0460c1cbc8e5f4372837380e040e7e0387042a544f604bc07b72d6510c7c24cf4325019400f7a851c0282813c04fbc56550e0886e8039c8470d18d4d9590a1a0756077301e300f8807ca03e601f45b26cd92908c80e9603b603b9c1ddc0ef7077f03c1c69d034e656ba04009b23a3afc1d9ed4ca173eaca01b200d8ed0bac077d1b1607a88200223f9080a048403b335519b148d8cd0eea0f8607df83d1d6c4408776c490400447f2d8b5101e046503c135579b15b552843bb4e6832d21989ab4c3c981f5e07f20b590f4e88a9320282002d8805cfc1ae5244a42720a72053a0ab9360d42d801d781d7e077a077b81f280fe405a61b098b4f1994c16000b04058115e22b27c086cd5f26ae4858005a70d5e8080288ff465b216080b0235e545b3816d40ec0077c19ee0d7981e9e850c097c0d3f4215289a65acb8b2c50cb08e5e472fa17f00dca0dce073781c041c8e0635462b845282bc604c94218857d843ba30c82002100511fe8cb65ac1a13280a1834fd1ac5a14340a200511051301d581d5e0ee603ba01e300f8807cc03348b16467b80f5e497c042a5134cb597032ca19615962863e0325017f01cbc8e5f4398a1b941b9c06ea073781c040e1c072a039f039380c6aa27b02c601894229415e307b7213250f7a8ca7428e013a8084a0866028281660168cb48702e00d6840814843a22dd065a468ba1a352406868c0347014a80a2a0dc6036f1508873f21b941cbc583e30fc0b264806a11e811ec1e5c0278027d822941ef6544a95f9021b042c569d886e5037401d09691c7cb46af884361abe821dc1dbcaf1210ee3d1a46180f4668950ecf078381f441fce058202c08b27c58ced12a0cb4b563433101d981d9e0f0703e883f9c0b4c2c9f07ab2b19c33ec89d716ca07b48200223f9169c35141a990d559101e0408023281df46aae850c6a4d2c0b0edd35331aa8a3a581dfc353b69cd0400447f2d511080c080e044381118090607610201810101d3e88775935353c45cfa1969175c0cc703e601ea110eec1e66652ac661a74010010874086f043b83c381e8e102a0a18d48e08008401447fa1044110c048c074b81d381d5c075a07630d431a34cd48d08c80ee6593f04005a8d23a580ed80ee7077703bf869d02d7469cd350b421b0cca511fc848303ab2cae820023af81dec0f2703e481f601fbc335d5a742d749a7f0d4210f98b27e6a0c8756594135044286aca082002d3a05940878c03e20b5d19aec3b99a7a41c090e088705437281ba00dd40e5e039c81d04c31c161067bc09a642c20cf782bf22def165890a9838201d002152acb1134d068d4b64b0f682d433d487ff8277c09dc1eaa0dc88dcf437281ba01cfc0e872ba50c4617cd0caf427f09ee8200a1c081c6e15cf44d3213490ac2856043992211c0868432e134c84d244b7b077973d15958220b4be865b215791c6e871d438f21b940dd006ea03a101ce40e82575e574c8e37438e21c750e3c8e3e4372837380dd006ea06eb81bd40e000e27039e81d080de80e26071701ce40e820706031aa42a5134c8cb65a4c033790cf80cff08f921961195e8b57027a013d40a04921f08f308ff465b219940a300c871267a196516ae05ac0653a13f813fe25484b110a6f8265348084ef8d0a9a3441a655d4e8d16028e8239c1abc06b02d6f0a0e68e30fff03cd21a2479f43ffc13be3fbe1ffe09df0ff9056c0ac30b0f2cbf060903070bce827604671a33caf29a2b42ab80b50af7a22305872283618da0b008c3268d40b0e4619058102d430e682c533f589b20231d118c8401447fa114008a41024082b0646050b8659865b2337929b048ba1ffe05080ffb0c16060f8bce82c0056bd576806e55797060c0319018c00c620c0f27910699468b0367cb2cc8c300f52a8960ca013c61bdc86f8437d21b940dd00dd7073781cc0aa84169567a423f90db28db7468b01a440d14069d034e011f511ce2bd4090d062229270d16034701b301a7c06de2d8104c5215309df680b09df67eb1017472f21cc10e6486e503740375c1bbe06f806eb046719a0417350b388b7633f905814619076c15db0786847f22e7d0cb48480046b016e05d54847e42e6a1a650d3485c6468b01a30196e06c006d78460c67d88bd60c8133f742990299c0a6c0a6e0802a4d541d0e874543740375c1b9e06fa08ce333f8b2f8cf98b254aee15e8c1a410d220da62cb308d638e508e608cb011f522e086be11ac05b8023f263242c8c27780a1864ce13be165f23390e37491691a2837281ba01cbc07392389070256f687048372270e50dca062807378635862b8273d255e18d61ffe336d03fe01d940f02079903cd01f381f3c07de07df01fc00fe20fee07f78c6980ffab3c1427733bf87ff8cef830c01eaa0a180bfe19d8a889d0e848e874a1ca1b940dd0070206e781cc025f0cdf2196c8fff19bda14140f80b388437221b991b9e8dd64372837380dd00dd7038101c581cac0e7e038a01be01d0e073209b20ce3c60e80caf43228321c179c8cde42620148809a4b07609a10cb643230b440195e84d04327027fc81844be19bfc2e7d0cb48a87046b82c990b2285e80338864082c28ba0c481856562b26134a1ffe306d171c01f991fac8b56086484be025282cc143a0aba250dd4159358c309df19968cd8066c6336519aea3edc0fc0cca60c2807f86653050d07cb81f4196241e380f30079d6589335943c603cb81e6ec9c6196cb1a61998accf8665285e4063b031dc19ac0cd703b401e101ffc8689030881430195e8e7e43a021b940dd006e406f701bc425f00b0e2c6105892c390cb645e3030bc0c30066c033683b1c1dfe0ff643448184418cc8b0e4645332e1994a61803d4c61807abc1e500f9407ee07f33271847fa32d96588850d0288014440a240eaf03ba01e300f1c07c403e281f280f9831a607d3acc510c22cc320e1c227b1edd065403448cc410a18cc3265e80f8e59858cc0830c03d1a0d328d36468b01a380d3a06dc03670454830a6b5ca0c8c144c44b78162458c88b5603e42b3940f7ab2cb08fe82f39387212f825ff04005836abac80a58050505070427061ec07bd47a32cb650ca007c859012c8190d1c06cc436281b501a2c321202ae22a1c0814ad5b423b02c7847bc16240802b2cb0280a47f40a0489870e1c811c8082a88f744b7011a4280213da1c4e87144372837380e0406e6097c114a8200a32d964e284aa0256812b812be0e9e03b681e341e3e079403ca83cbc653c858e1836a14100a0a0a0e028402ff81e2c8f0f479f213410d1207024382a1b940dd40e2703a101cb00e8230741267abc68280c1e45651a86820342814b022a4ad000c3083cf90db8879245ff03c3d1a2c0b56050b01a655ecc2ff830c031a60787a3cf90a1804d0434481c090e0687054372837380dd40742071301d0464e60792566f8b3941e2c864604f724c4414beb30e196c8b5620c5326942d803afc1dee0f2607d781f642d64b55611fe8cb65897a2d980b6a076003be03c9c0f9207d803ed03f7992d41fd90d1206115aa30b9f47ff82ff8634c07f64344861801e9e850c18de8c6f960daaeb2084e0c3d814ac0a4e0294814141efcb219587ca1b310d9a86ce468b01a300d1c069d06bb835f80d8006d8036e01af80d8806e0036a0c880162e322c45b7015006122055c42fb0606820022e7d1ffe056202c48c414639c840a4557817d811ae31060c0d0b9f5909015712282854002fa015896bec2c386400b202434701b140da831ce420022e7d1ffe0aaf02fb015340c0c840a42f40235c11ee8b36164d0b9e42e722dbc0b7086c61a7c06ce30a931ef05cf217392a9813d7468b01a501aac0d8706d38c7c90d1c0d3e036f16c8835c01b08162ec772173e86cc4366a1b391a2c068c0347035b80d80069506ab81b101b5e06d4058b8c77125ba982145e799b2820022e7d1ffe184403d8ac7390bec054e4303210080bd005ea05e7861f8c2fc10010802855c48a0a29fc150e0be70205270e4084a12f8020aa4bfc08a20bce461f125098dd07e4829604ab063681f921e9e850c18d5ac6d05a1a2cc40fd3052c08a92b4000db887e9468b02d580d3214da57db0b0e18d2ab1915a000b560fd3050861d131a0171c0c3a00fd2ad510fed0504052b029380a52050803fb2191858c88b5603f4ab37c6262317b569a05b2c5ade12df43d8a1b310d9a86ce425a028b81a2c068c03470ba24280206c003500933d09f48b160325011a432bc932d5ab7040045cfa3ffc308807b158aba34580d300d56035a81b301b4e06d505cf2173962c8055c42f48151108320837026d246a430e4100111fc8b9f47ff817d8166e0606447ba17a8179e0491026d21060236c100111fc8b9f434501a740d5206c003630367c0db81853458b01b350d9c868c03470355c5ab68402189ea17d80bb4a81805e781369112cb71208008b9f42ae245050832083702fa017d417dc09ae4c67886ac26a41ae559ba1aea08008b9f588ca14e00a72053a03ad03bb81f0c0fb6089d815710d728d76468b0347c0db80d3708a904f1d161c111c57890401447fac3990828046604670233c08d0076c077383bf861e685040507014201dbc87864344847a587a417a05934100111fc8b9f42a6045050be80ae7481321710109e0486446b08f785cf21739170ec04e0d1a900630bd05894b7b306d171c01de10ef28bfe187401e190d121860076f2143171f41a1429829106619c8eae07c38c3640f44858905ff018142d568fa644eb81a2459321eba17fc2c9f429b040150e848e87437281ba00e040dcf039830af9850a1a080a640a67029b029b80d12100549aa81d091d0e8745437281ba01bae070206e781cc00df430b3185723b180fb805890b0e24be033e41ea20a1014fb47e381da847f0b9fe298230a743a703c780b12161c497c307c8b29891041f8e076a03d621625186cc1e417fc309b43a703c78593ec1f2612c8ec603ee01fe90c0ab4f6610e85080a7da3f1c0ed4b27e173e85d005e7817a00bd21141464b0159519ce0ae65a8f3081434283f1c0ed41860164f87ac8a608594c48820fc703b52d448cd20f0e91fc2162518b419505c9cc1b209882f3a09e804cc0a030cb642e5019380ca00cde42d68321c32ccbac97f7c10055cf22fe8429e014f40a7c0a7e078f01f70081a05dd02f001f555d642e284265018440a182fef452b014b0149c0529028281ef911fe8cb642b20162429780f5f58092297c0a300a2f15c40123909323028066f21d091d0c86e506e701c081cac0e6f073f01c501c8e063543128c0a81ede8572022e815f50b8004a205c7817394e388fae4366212f01a2c9ca208b804c15a590400447f219e00c9c118e05cf21b310d9a8d16034601a280d3a06a002432235811ee8927444b0102908ec280a1f5d05c4231d2b88047fa32d926c82ff817fc833790e84a5fb4372814841bbe0e3f0737812390c6a88a6023122b79537a8af702db0a4bd173c91f4530b05224e310c870310053810c6c88a6039c2a7391b9c06f408e312a10956011f921380b9e446b82c7cc9a4bee50c220c170607043351cbc8e5f439821cc50e6486e506e701ba00dd40dd703770377c1bce0712038b01d181c8e06f8074381c441bac136402c485871142e1fb9047fa32d914deafbb066f276c4190e1d7312f88123909e22e7e52a4253b0238c32d90cca98f659400a1717a9a32d90b12165f17b20596c5f2eafa6472f21cc10dca06e8038b039bc0df0063549b214a88200a32d95dbcaf66439c21ce50cfc052406e701ba050ea8dff03a0020f82a0c32be5f262f8b473f245dc3a0432d91cbc8730437281ba01cde0e87080c06368200abd990a622f7b031b245b517be074243a2a1b941bae0ddf06ff01be812ee883e2c390401465b239bd0e70873a4372837380dd40e1f03a109a0d0de80e260747038bc19bc883e0eb98321c08e21e8f195f25fb138b116d865b2297c0a3004f517af0badc66f417285eac8e5e4afca1b941cac0e7e166385ad976f21ce53236bc265e948e7e43a021b940dd00e5e03a101ce40b1245b611fe8cb642e50bc291cbc8e5f439821cc90dca0dce03740375c1bbe0716072b039bc0e020714037c03a1c1bac136402c48bb342c3886354afca18d90b5a862002cc0337919fe067c06278315814de8caf49a1828bc0c7c09e702472140409322ea91760abaa978cc321ca7e423f911fe8cb6428c028bc19bc848e433c01264090c918e034ea34fd1a2c06915d692efd5da105ca0737a1ce50e7486e5037401ba81bdc074203a40395c1c5eba060b94058917668bb791cde8739439d21b940dd006ea06f701d080e900e57071784d902ba485ad4326832bd0c8a0bce46278b2ed14be0522176dabaa408d22ec15759047e831aa45b5189e562e1cde8738439d21b941b9c06ea06f70387c1c4c0e2f09b21422975d016245d92ad9643d42275c5b281eca2cb62ec6450725e99760abac808fc8469175f960b83d2a1e40c3041ce13b5c0dce05e7238990d64299814be2e9d43a121b941cdebaae0d980dbe24390699469b234580d1c06dc0367045489f1c1624b05cba9ca8641414141c1e8611fc8699434d234580d18069d036001b10090c8b1730fd0cb6466f228d80cec0caf432ca437911fe85ca0737a1ce50dca06e806f701bf41cae048e42d6a16800b4264821cfc8741437281ba80dc8070527f70732569295c08ae92b3402d6c4be0b07c23fd09500a6f44a3046295d787048200a23fd104c088e044781124102e04881720a18440a18058913498118914cc2e5b46e701ce00c6c8c3e03100b9810dca0e5e03a1116d82e501c601c7e072d054b118c82e501bd01c4c0719039001cb81d1c0471135182dfc435c2b7a0e0491770e090401447fa16385c6a882604470223c0892081702070122009122e4005871f2d83088143171ec1624c99c16244d260462429882999375cb401693428b8096826de0802adc1429e014f40a7c0a7e078f01f700bba05e01714a18457144b89c30c01e920994050c0a5e0b78114ac052c0527014140f7c858903230b7a41f5cad0d16a82b7bc195e864a03270b7c90e848e864372837381cac0e6f03a30391c0c6aa55203128b7fd1a2c06cc05cf217390b6c05c01452a11742bec1001173e869d035201b000d8c2850058b0633c0b38a728442b82fbc4bfc32d919bc85bc51470e7e43a021b940dd00742039ca71082cc02d5820e62be2432ca18d91cfc86200372add696e90b4981f5c858905ab041cc57c48636431005664196c872903a1048dc66f445495a0006dc47d72345816ac0646034c8196508fc8e7f4234837380e502cba08300486423a08f796be0b6750a08050505070b6e45940165c5b3d08ff465b21844219a87a1472f21cc10e628646037281ba00dd40712038b01d180df00e87038884d905b3c8a2e0537ab2f80a420cde424721885696c16252f4cb6550a5a0bfe16cb861845a00b526594019d80f512d8c5b25058916a92c9982c48b5480f502d2603d322ff8c6b4132858d8058905ff0678d13ae134f43d90b4980f609933462b811780a6a0530439b0a97214f0796169f21328141c19b044eb8b1b03c44b2807ab410e810de102a59881f2211fc8483595d0b9f496fa4ba40d9886cd4367234580d18068e06bb81b000d7c0ac6058b0b56d0898054216a1015710bec176a08008b9f4205264090a9a05f522832ca01e9d058111862d228308ac9f82862cd98200a14f40a7c0f6f43df22c380a40a01a594019300f4d065a433222e1ca85cb2803d64b28074fc1504186e2b3a59401dba59403d1e59403c3a59401ea20800877a079303ebc2d6c86cc421d021bc8fb41a290d1a8d16034701b301a7c06de2d9d0a3623550e8643a2237380dd4070e03849236966fad1e86eb8375897c41ce4980416000b04058111fba67f820024e80278e047d423f2b3d108ec069d420523458106c06cc02ae22cdc2e74191812de11cc195f0b9f42e082a5c0b9c86cc4367234580d1c06c0036304505162c05f5323305280295014b00a5a1152490181b711b7c8d16034881a641a7e047d5671847e8417040a828e0b3950d32869a469b234580d18068e03648359c0d9c25f414bd05050477047d8200223f92b3a1570090d0699469b234580d1c069d30ad115230a70b5658c905802c6111dd45a701a352406868e0294034f8c2f432d914cc0518165da33790c9a0c4f0657a19145e741934657c2c395e24597cb24c2d59634414610de41938280c19650cb08645209308ff429201488933c23fd196c8a6f451781460995c100509a489a644c3013088aa419650cb085fc231f0400447f21018101c08860443811180908075903b08100c08080481164ea2c3927841624462c9a2e1d3eac7c42d30b26164a418890b2c2db80a8005664b5c86bd8b60845482ca6860103020367d0da08d160346028380d3206b9036604f841ade047d42e72b2000ab88b370a9d065a45cf2173916de42261d6eac6942d202d580eba99db4c3085b042ca68d9f4b5603458173c85ce434c0170888741888114e058942930bfe05872c64843b8f56843b87a28382960f95fd2c6082f702f78905c1c14269423fd196cac55562b8afa10a200a2603110229ca61c32d90cdcaffe58902c5147a7a4be16104b1282cce8f464acd019182c1e92320cb312f807a315a782650b085086c119c16168b05c5878934f44eb83d782b1c0c570c6b2c39161ba1f30b33c1d54129e5aae58262c121619a1d58b33c253c2b4e87c40507016a057dc619a1d7c0ef6079381f240fb00fde07f381ec513ae094f0507016a15f7cb0610c8c0659473f21d050dca06ea072f01c156054b0590fa2599e582887cc57892c1143c616678773166795e221f1057ce894f0234816a010ee676e1e4e07d807ef03f9c57da960f023483d3d10ee094f02d419db847fa32d92ca28b6602da98448372237590dca0dd70737839f80e64473a080288ff44470223c230c678d5746af7e11fe8cb645b3016d00c8c612209da594611fe8cb64288014480c8c46f20c6a907307d7158e82c0a0e995d1861810b02058041d311ba13dd047e4234819180cb291ba09f10400423f24cfc23ec46715e2423f908fc847d446b10e58368965986f716308372237590dca0dd7071b81cc88d34aee057822bae2c610dee437c21be90dca06e806eb839bc0e60074526010dcf495690d683000180caa1c377d0de286e5037401b90ad041ba0378c377d1bcc86e506eb81b900e840e7608029c668200a14f00a7a2afe0b0460e2080084382955045e0a7fa1c350e1c86e506e70377c1bde53ba14ce10054a2d89b7853702998136e870a470b2385d0dca0dce037501d080e700e8f0f52130f86f721be90dca0dd7073781d15388414c8200a925509cd287915be04015388439d950ea8dd7022e90278200a32d950f21e695233840151bbe86f04378a3799185e0618030c82edc177c06e506e701ba01bae0dee0723038980e40073c0737039d825f68c27553a815f90aba05500e338adf8200a23fd196caa9642f2831b818ec0c77031e018f40cd40f3703f001fe0177e0ffe51910aa5c3cd2a46712060377d0de086f14372837380dd006ed037a837b80dfa070007070389c1c8c0729037a038581c4c0719039001ca00e5c071d072b8ac1c56308612026922699563a118044238151429d284714453024b82b84100518be11464200a22dd0eb41001129e050805ff0ac410c4407b55207aafd82002496009ac14911230210e810de040a4ab7a44184a7810010a102ab1155f8abd915ac062209b601ed50f7884ea1220a98391b4c843a043795488200a23fd55d2863004f7225b8099a0415445b82bfd086aa4110251048e8200a23fd0b9404d244d32319d24b0057a02bc0ab1c55a8048e44530900d249c881602de8132516be050242d104798200a23fd0b94090e025222198082a84c942288108811de124e45af24108200a23fd0ad00847120181055091c88660949040142e50184809a48560455fa2a380a8a0acf020aa16b918ce886602bc0b478200a172815dc057605778aa810aa00a9e030901055134c8c6742110211c0ad20561459785ae8200a23fd553009ee44b70105510ce2411250306312bc7043648910401465b2aa29158e24f0466f212b4095c0742437281c0817fc1342196caa6c143c84015178e0c2f030c02edc3cd2a46706efa1bc10dca0dce06f7039181c4c0720039e0a9d454a815fa080288ff422e822dc091c8415445302b7d0a94a89a196caa54151881005196ca4f0466f212b4095c095f02ef01d091d0c86e506e701c080e240e3f073b8391c09a084f644f72a8cd501c1005196caa32127823379095a04ae04af8207c0bbc05e103a123a190e8aa8794372837381bae0441038101c481c7e0e77071b0391c0df404d042ab218c40c6004f644f72a8b10b281926196c8bc706178186046440bfe18cf08ff456faa314117e048e45c78afe8324923e8200a8fdc4e1e8538029e014f40a7c0a7e03ac83ad80eec0eef078f03e1c0fb207dc03f081f88082005dd02f001e911ebe8a1614ffa1a080a640689140303f1d1ede84ea04a781421307418c40c600adf445f857e940da28dc14be053114f983dbd09d429f553e908c648b19356829729ea84a7a9c2862b811780afc8e464723a1b941b9c0ddf06f7a65a8342814a80a58115247e3a480c0db88dbe4308834580d220699069f811f92534046903eaa1918539c271043a123a1d0dca06e8038901c581cfc071052df0e6f439c21ce50e7486e506e701ba00dd40e1f071301d001c5ea5be51e0852914b70a6f50c22a4c20cb48cb64284014141f8e87be429101484514a85b602e6a1b310d9a8d16034601b700dc406e014c28199153460cde5388218801cde90c1435108ff42e501d091d0c87454372837381bae0ddf072b039bc1cfc072a037d018d50c6c848e4312815b4123c05bd067ba11890c940456057b81961435e85ad42390b47847fa32d919be0cde43a123a1d0e8a86e503740375c0e2407160737839f80e2006fa031b21239186c092e0673a18f83d1e933e11fe8cb642e501700172c2931466f814200a0a0fc743df218440a4405211452a33790e848e8643a2a1b941b9c0dd70381039581cde0e7e039501be80c6c848e461b024780b7a07d554a203eb90b5a2850432ca1a750c7c0d16432b06501267a2d1d0c7c047204ff0339d09a086e04370a12c00d180d1f034d01a580d5808f7426d2235c226ca4bc0a103f1e11fe8611141da34580d280d4706ab0361c0a0a07be429101484514aa90d43a121d150dca0dd7073781be80c6c848e461b024780b7a21b103eaa3eb90ca02908454302a1c089a096609b50cb6466f29c4116fc28c61cdf08ff43a123a190e8a86e506e70375c0e040e6f073f01ca80df406365267a2d1d091c8c36031f027f8123c0b2742682235c0960617e080088fe432d2a1b50a2a0514144e03eb9518e85c005cb04bb91a2c0699023f211f5232c047208dba1219304e067a0ed481a791a7c868c034701ab80d1a09c65220810a81f8e840a43088235c0faa864605ab01965250a2d1a17fca2fa0dca7aee11fe88a6056f22b7d0b7a092e096684fa945d218a8245c91970c6b08ff54572126408ba09470ab4815f50b9a8e4742db037381d0ca28e11fe8cb65452a16d80b9a92a103eaa16f00b7a49ae11fea822065b29c4119bc87384310037380e4015ba436228854acea1a650d348d36468b01a300d1c069d06cf81b700d920d67036707b45488225f442e6a1b941f8e8dee03a11ee3847f255a4090c85cd434ea34f91a2c068e034c81b200d1a163416ef0742540921b941bbe458e11fe8e6f473b21b941bae0dee06f30458c247423f90cb49203052f21ac91acc8d67435a234580d18068e034881a741b2c0d9f036e01b241a6c0d9e122083f1d0c22284454248199119be285002e6a2dd8daf423f911fe85c005c301219123c1eea4fbd065a465b8170941fc231d262c1c820cb48fae5419a32dc507605cd447f211f92534640e11fe85c00977224783d7686e5073787ba9388423f90cb486645416817353040171a11fc88ff42db02dbc16ec07d5424322d5809321073138821d090e8a86e506eb838fc0df4265715bd0bfe04a789de93fec1001173e868d0368810290964176a11fe874243a2a1b941bae0ddf037d04d58463418a8500ea5ec245d062a25610c57022f015f91c8e872546e70375c1c1e0e1e44f927184513829984fe487424372839bc0c6aa7e4462b813a87b7c32d94e208738439d237380dd40720071789f984fbc86200677056e84530486c56f41460145e27de53eb03f1d0d0a983a11fe8cb65388233791cde86e506f7081a0f5dc23fd0e848e8643a2a1b941b9c0dd706ef81c081cac0e6f073f01c040e280e47039f01be80c6a863642472189418ae062a061b0126408ba0f6f42bea11890b800b8f0251011281f5ca7af02648329c09a084f5195f271c425e09ca80a04864a13d3214a04e508d164f090400447f29ded147c2797468b01a641aac06cc023f213690b9a841a08c701244edfc100111fc865a434e81b000db80486433222dd80b9a86cd495081a30162c06a006ab86409124e841a09b5040045cfa1a641a8e0d56023f21369083405ea12cd11f84e510400447f223fd173e865a47ff829580a580a4e0294814200a0a0fc743df218444e308a66028c028bc437886e506ef81c081cac0e6f073f018d50c6ca71043128315c186c0e8643a2a3dbd1b9c0dd7038a0391c0df4048e424c811740afa846242e002e3c0944044a07d729c7109782728468b0351c1aac06cc06d3813690b9a855802f5025990c0c840202fa89c690d18069e036081b74090c8b7602dc01991162c0cf742ce2371d0d1c363e13ce04fe499f05ca036001b184356847602a681675167e8b164325016380b5a196209a084f20a010d2f035721a992fd89c411cde873a437281ba81bdc0e2f4beb15fb196d0401447fa99fd0822088604470223c08900449074b81d381d5c075a075f83b181d9e0768040b810380910048903a821d49438a26930231212940a620a66029a89bbd0a109bb64daa868503b5218442c168e6f439c21ce50dca0dce037401bd41c4e071a072301c980e520742037a038980e320720039703a381cae07404d5f26cb430888fe10ed48e5f46e701c3844f6260e42750ea78b05a39bd0e7087394372837380dd006f503868389c0e340e46039301ca40e8406f4071301c640e40072e07470395c0e80227b0753a13a84c1c076a465b29a8c2bf08cde431509a7015fc857e423c02e380b1a25460aad062012a902b7d0ae094e6023885e7827d432d90c540afe42bf22e380cfa0556423c81310281c377d1bcc86e506eb839780e840e7611fc116d8b0a84be04d0686e506ef839bc2c38924322db0dee03a105871294c45b64bac07a803d103d5c0edc0ede07ab03a7c1e9c0f47079fa3c384bd42669429a814d80a600a1703d6298880d0a094f4c21094f133221a080d0a26610f59261b03d621a2438f0217309b2079a54c40262d452fa656847fa1178148c873e114c123a196c9f660fdea305c179c8e5e439821cc50dca06e8037501bb80e240e3f03a303a1c0e22263d4332818803ae61d0e50220118908a282ea080288ff465b253603ae08cde5039014880a480462427881239085a0442441f011b827b423fd14de9f660fdea1460145e0c170247253603ae0845d41d50c57022f21cd8717a73f50dd40c0e039d160b9306a14c8200a8e8643a2237380dd4070e03848135444f607a0427502ffd288c32d917fc0bff1288a582d4aa204ea0737a1ce10f4a87a04372837380e84240f47470291c4aa4337a0e84874543728375c0e2c06fa09b20a6f828a8145016ee545211fe8a5f0290833bd16fc123a0e9486ea0e4905040282853ed0f4286890e3c085cc3ecc13640e7e884a9431a8c170ed8a3178179c864e02910397d42ea29be080288ff528a2119008cc08ce0467811a01d2c076c077383bb81dee0efe078381e10103c090f076fa96c10a08050803c321a240c22160b4737a1ce10e7286e506e701ba00e520e5e03a1038981cae07404aa1253f050b0253c4b248532053381a240d10100543c321d091d0c8e8743a221b941b9c06e8037501c080e24070e039801c2447f004f644b782f3929b00be7127d255485ff032d92c1692f60737a1ce10e7286e506e701ba00e000e27038d039180e520e5e03a1038980e40072e07470395c0e80255003c329574179c8c3e12b90337912de0c8e09f10cb64332818a8196c85ca04b781341134c84f6427c2297c0c9005f0120782dfc09928571428123298117e067d437b0cb645f3895440ef0a552066f29554481e9552148e07704275251183101fcf83011543865b257e14a900cde52a302f3912de064509f10518064389ef82e501930499e864602d6a2a9c171c2d1e0d0406850294014a80a5a052e08a921e19240606dc46df214300c220d1603488582d0d320d3f0737a1ce10e7286e506e701ba01cbc0742071301d00196c847d494d01de13266064603bca27bd499e84f844770146012de0771492e8cde9230230d849d493c20c0424414aa18367d0da086d146d3234580d18068e034881a640d6406c803660365c1a7c06de0348011f508fca4f90f270a5e84c31274832d214540a28066445bb9da986dba93c50d221a722b3a55f24752232211fc04c010e84931a47230cb64637031d818ee063d076703c181e6e07d003f003f980ff007b551910933449ac24d242820933c0a103ffa0d04068507ff2143126742858498c0ffe434481844657c39f90e8086e5037401b901bdc06f1461b24a9451b814c926141308a7fc196917fc2441431aa367d0da28da6462b834580d1c069103de21a640d6406c8069f01b780d2004ea0846029790a2a0514033226818ed4c23f90cb48bfe05ff8156048828d9f436821b450da48d16034601a381a3e06b206df836381b2e0d3e036f036182118246c1239a289c14ce0635462b81ef109d41da1452f21200147c051c033221f0916ec11844ac0231fc0caa05c6458b02cf908e405024713a1c510dca0dce06ef81b9825f079a648de1e69497c291a437241bc11b9c0e26487f0a6609b2237b90dca0712487f06e446e7a1b940dd00ddf037c04d90f34c32d9473c8c6e063b031dc0c7a0ece078303cdc0fa007e007f301fe00f6aa3221206a1a080a640a67029b029b80d120ffe521e24be10dc886e504a7814200e24243f05cfa1808a014367d1a2c0699480b08ff45cfa90303cd28ddf437821b941b9c06e406f70389c1c4c07190390027b9481e07bc427502ff80c040bff02ed2367d0da28d16034701a640d640d3e08460905c48362411091d08fe424c890550a28121a0a0c114a0f850a5e428e01f092a0e140a114c9012165c2dfe18ae045e26cf0bfe0c6d0702438221b940dd006e406f701bc4b1845368a74c25b811fe94e944970237c2f3c493a1c7ea3e70e4108ff465b21a00128e14960c108c5e080288ff51f222098111c088f022401da00ea0862211ed8118914cc04dd4385238590dca0dce039c238b8200a8ea908280784020603b790c4408a711eb2377d1bcc86e506eb839d91c5c8f110dca0e0e03a108e2d200a073846e703858464684d6422f0118908c28531053304cf509984e4e0e140718071f839bc477421c50231211850c6c8a6646e7045e11d7818d10c6c85f802bd0183415be94934eb8216f054b44015460e8744426b21ba8384c18891d1439790e608732437281ba01bae0ddf4727239f07ab81e910ab4229d1c448c88471686e506ef88e44200a231a439821cc90dd00dd7037c0375918dc3a1d0e8a86e806eb8373c0df48c6e1cbc07420802a31a8200a8dc90a7807e20a70252911c7e8720439121b941b9c0dd706f701d080de00738038604d90261e88c7428d026789c9c8c88469285320533814d814dc2363422f0315c24b0846249c8a377d099a06e52f0d136111ae21b941bbe23360231222dd1ab41b901c1c12f8026b05871262e1376469c86e446e7a1b940dd00ddf038501c20a4d4100525f00415425a850244d3410050c688636462b88cb8466088b7119b21b940dc80dee070704be0082a84d60b0e212d40de0918b09b90ddf03850231d133c12f84a1304dc919624c682314299826c24d920dc80dee070704be009ac161c4378237381c2c0a2e09bb0e6f473b21b941bae06e406f70379825f058c20c68863642fc018345e7439790e608732437281ba01bae0ddf037c0375825f05872099421c042748275c13ac8c1a14ce517645c622fd518028be81ebc07b145a90fff07cf01fc516a41ee81edc07b8458708ff465b2315c45da22d445b302d9c0b6a0622022f0524d15fc918a1c7f08ff465b214400a220a260453811780c4409cf516a84dd8200a3ffc095a04ae04af01e690f12878a4453811780c440c57026e22739247e1c2a196c8fff1161a18600c340ec7077f83fbd0f748f6644538117827361fd24231214c8453a377e08028fff115608a690f0287840206020781dbe877044538188808bc0c5710e2818d10e728e7643740375c1bbc0de6022104618200a23fd1ffe088f022401d951d4e8752462b81888453606344fe9239bd0a6206e5038689cf8533949d87ff8898914dc05310533014d426c88dee46f7a1be10df286fa4372837380dd006ea06eb8377c0e140712071f81c381b9e0710039801c240e8a227a07b3a1eb509aa045e29db0fff113b21ff127361ef244e488a70311052910b2c10051ffe0fbe07bb2229c08bc04615131813a12462222d020aa13c4107c041e09ed2239196d0401447fa32d91ffe222603fe03ef81ece8f7644538117808c48ddf437821bc90dca0dce0375037b80e840df7070b01c640e400e8e0717888bc44688a5f05230291c091c8cde45bf0189019de8571424c213790b2808472f3d062e031683379179c86243d190fff030281ff5145c0a1714df0fff11139e908200a1318131c041545e72311ca6cc7a8c65b4884d0bb80bbf03daa1ef1114e0622022f0315c08c49fd24378a37990d1206e806eb839b81cec0c2718cf22035105a14c8441a07ad4453136c8229018890e9487bc1ebe07ad44530117808c486050e3c07b68200a23fd43dc21ef07af81eb508bc0c5710e6a2918091c8dee4938a1b940ddc0ddf02312231908a2085e088521d508030401447fa14c814ce05360802a4d540e848e8643a2a1b941b9c0dd7037701c380df4048e422e81189118c841d02212493c114e1eb6086815fa4056853c029f1eb882990299c0a6c8542091c88a608c5136c49c7a4d9d0dca0ddf0737818d10c40819e0a640a67029b029b826aa118a129e0a0e42c90c8713dd055615ff08ff465b237b80e8421b64ead848e865b21d080e900cde43271559847f2863c32d4866047f45e78152c864509f50d2e0356811604e3423fd14be052102472229815be8e3f439021c850dca0dce037501d080e700e8f0eb9930f834e81a84127c121a11fc865a4366036fc0b9a8ce702e102e1885cc23fd39fa216f047fa32d92c16958b0737a1ce10e7286e506e701ba01cbc0e8e03a002f390c8a0caf4327033790a301d730a548a6f86e701d25036437b9387e86e50607160c860b82f393ae08e5e428c01b9414de87460290875cc2474229d0a4c3ffc41d2853803ad03bb81e3e07c403ec03edc0fbc87e004ef884a4428488a710a4a14c814ce053605370401526aa07424463a11890dca08b7268d202b453304d911bdc936143728315d09ac83f4427486fa46eb81d14200a0605109c8fc689b2213486f7270fd0dca06280737863485ff018141f8c86890b05a1ce90dd40e2f10952285cfb34285cfdec1880187c14d81080222dc08ba212109b2211b86f721be90dca0dd7073781d1507bc23fd091c88a6107e8231d17fc060507e321a242c16935a4737a1ce10e7486e506e701ba80e000e1f072f01cd00e840748071301c801c5e1c60179d20d4107b011891bbe8de643728375c0e840e760802a0cf8200a114415ac207246efa1b940dc80e46072f010550afc8555179d207208c50b9f432d23ffc3fdc8baf030a018540c2c0c2e03b083b180efa0efe079781f300fb80fde07f721fe013be20ce453704d911bdc86e5073782ff8b05c83310d125dfa405607b24bbf271e0411a20a842288229838e088bf050b882e93ecc05180e1f873f43f7a8c173ae108ff450b87d98387e1cfd0fdea123914de8c1704a3875c1269a8c8703728379c0e8c156e4a0504718200a23fd08c488c7422b01178116e045d03dca4d69082c041e041f881251a2c0d56050b880e83ecc1d5a4e1f8764c091c9d7045e725d9124ac397a080288ff4310030f829b0207202312231d116e045d09ad21078107c0a170fb302f393b629c3f0e7e839790e62848e437281ba8145e07120388942282288229815ac1c70445f881689ad423fd14be0a2f0340a17242474100508a208a6056b071c1117e205a020aa1b9921ac8dce02fc8391c2bf4100511fe8cb6442f810b80afc8e474392237380dd40def074301bf8091c8cde42e481490252410010d1406ad0205212f8270c22dc117e52861bdc86fa43728375c1cde074603a285028987c23fd144e051805178136508940462422e812391bdc86fa43728375c1cde0745261f062204538800040381fd2423125fb90c500c5706efa1bc13b8286e506e7017b4baac117808ba200b0b05a18d10c50057a0ee0a17b00bda0adf471fa1c890dca0dd7070701c30997423fd1cde87384372837381bdc0e0e070b0123909ac051909bb0401447fa71e03e6a04624463a1178116e045d09ad220f8272684dc428c81359091c8709437506f9847f219691ffe1fd8428681438143c0a1f03aa81dc81dce0f1703c683e1c0f920f9703e723e7c0fa00482032f02ff8b4bc100111fc9fce4407811940f04676a0c4408a70a538634828c140a87ff87ca50d0406850294014a83f6485b0075f83bdc0f2807ca03ec81fb80fe08fe60fd287f58b05a7e411cde8c3e256708ff465b21460145e0cde4a6c07e58eb843ffc2bd41861463703b3c1e0e079c03e881f841fce07f907fba1ff913be1c780f9f0285c3ecc1c3f0e7e84d903f228c3e05e7239790dca0e6f05ff165d8247211740b920462456b0afe85ff01005196c960b4ac5839bd0e7087394372837380dd006fd070f81c681c8c0e5e037a038980e320720074701d00179c86450657a7dbc14de9d930f47a19f813dc9d7b0211052f4238c23fd196c8a5f028c028bc3ade0cde4247219f4c9041005196c8bb60314030380c6a90d60afc239bd0e70873a4372837380dd40dee03800387c1c8c073403a101d201bfe0e260390038bc26c816304e300105512ee08b702aa8217815fe94fe0b10817f909e2067d081789ee831107cd4145c1e8c0b2d23038387e0bce49b21e8a8385238590dca0dce072f01ce035e686280c690401420902098391c1daa080288ff47ff87bf1095404ad04af01d341d3c076d03c701e500f2a079803cd21e700f3a09df0f7ea1a243d42078943110229c09b8870a470b21c310dca0dce06eb837b80e8406f0039c01c8826c8130f4231218d108ba057a024722df82b84181479f410051ffe1eaa429e014f80eb20eb6077783c780f8a07d903ed01f741f7c87e104ef87ae03d423d7e1d0c874546e70375c1c8e06fa09ab057d847f223fd0cb48cb642db016e016de04864332212640cf0048e466f222980c401d7342b8a4930747c23f911fe865a465b21c581c7e0a6f451b829790a2a05140332212190cf0049902e2817350b6c0ade42b7222980c4049ae11fe8dee09ab134d83110229c15be8e3f439021c890dca0dce06eb837b81c1c06f0038604d90f41c3ffc3c860ff703b201e640fe07a020c48502a1a1e068619bd165346cfa1b410da28da6468b01a300d1c0691034c01a640d6406c803660365c1a7c06903caf06050ffb0a6f44f7a13f4278c229c145c7a061cbc8730437281ba01bbe070a03840229c145c538e0974137a0c08165346cfa1b410da28da6468b01a300d1c0691034c01a641a8e06a606ab01ac80d9006cc036a8365c1a7c06aa03481e678463a1144e38410011ffe1e5704d3818742534047e423ea49f108041b10380108fe449b01270093c1a020b9b129a023f211f53c9c0a5e428a0145408da8b7738010400447f21969126c04864248811a80b9a840a467b011d82e34100111fc9dbd42030221808880445074b01d581d7c076203b303b380806048104ef877090d121c7805ff018102ca6960b486b0367d0da08e6f439c21ce50e748d16034601b941b9c06e8037501a600d320d56035901b540d5c0dee03800387c1cbc073403a101d201c4c0720072b81d001c5e047e423ea4d902c6084690efa82f39187c1df103a8a11b5196c8fff02e501638142e15f84322877280b5a8caf4ac221934204a1872080286280e3005a60ef3c23fd114e0462422e812390a320a170ee5029bd146e297a080286280607018d521ac0e6f439c21ce90dca0dce0375037b80e000e1f039a01d080e900e260390038bc26c816304e30010550aaa14fe082501d5111dc1d76144e05260ead2764c27908625062b81388753418143b4c2f392684583a0d30069924bd08fe432d276d50b6205b2079301fc82d58173634f0865403448277cea5432d9187c062024a70cb64737a4f510dca0c87297f08fe46cfa1b451a2c068e0366034f82d8c173611fc8d9f4368a34580d1c06b2069f106f847fa32d9145e05180247233790b92472e196c85ca060b830f82c16958b0737a1ce10e7286e506e701ba01c3e0e8e072b81d0009e286450afc232bd0c9c0650066f250282d6c23fd3aa0864502370237c092c092e0e4889ee83100321c16fc33be29b04f22080288ff465b228bc0a300645024723379195e84a00251018a80c9a0aff44338556847fa32d90b94092f06770b7f82e48cde8ea80582d35e68634460b8397929b086e5064381c484f7c39bd0e7086e506e7039781c4c7242080288ff4e47071cd08cc08ce046782458122e076c077f83c1c0f08040c040f0243c38f01caa0e76073f4142e1d1e0463a2319114e045e03b82747c14de8a270e5d81dc53a448dce072f86bcd1cde86e503800389ce9041c040e2804c80a010a5f3a331d0a452f874683a262f3a3a04397a3a260bce472f21b941bfc0712391f0c170b05a1ce11b9c0e262a010cb645e724f21249a1cc214de8a270e802315c08bc0462445384d9d0dca06ee088507704e7b872ec3b8c1c591c5e86e50375039780e746bce39de8dce072f86bcd1cde86e503800389ce76c1c040e2813430a010bb60607018a02c168e6f439c21ce50e7486e506e701ba00dd40e0e03868389c0e84074806ff838581c4c0e5707178285c39709cc80231211780ee084d60e66029bd144e72fa14be04f644bba188826ec229c117e04d504bb8730914be13da14de89cf051381dc139760771464f8502828e029792d721aca118e9cb544538977865b2172809ec95f8427c2297c0a300cae032303379256016b60b940a66029a82ff82c168e6f439c21b941b9c0e5e06ff838980e320720039707241176c04f644f7a25dd190e064604538188816fe179e0ae31500179d097709ed0401447fa2238111e048c024683b1c0ed008170207071e008c284424377237790dca06e8072f01d080e7210de46071af386f3271151bae0c0e073b160b8d5a9c30828a016e0493c100511fe91630463222dc08ba41b6118c88c7445b8114420ac408d0c6a8e5e481c01b941bbe58c2080288ff465b2205808a2083e041f8107808c4845e022e812392ec80cde4326071240d028af602bc817f915bc898f4285121b852f814c00a4404f109ed0ddf46f321b941bae0e5e073b1af386f721be10dca06e8073781cc0d79c1b911bac86e506eb839bc0e640bce460b830f831b4100136c01bcc42010105808028b9f432d232d917fc0601030206ff438008d1606cf8594d276e0c6f031c018e40c7407d107f381fe42cbe18cd0b05a10551f9c8e6f473b222dc369686e506eb816f01bdc0e4603a10379826c81630466f2118910be062a02b5057e847f21a640d986936080288fe447fa2e7d0cb4869d434f234f91a2c068c034701a640d980d970368811f908fa85cd4b29a4edc11ae05c0049b818e00c7407d107f381fe4197c165f07e7217192c1684154da5a23b81cde8e76445b816f40f8286e506eb837b80dfa0de609b2012390a42544e0800865a45ff018040c08055a0dc2010293766869d434f234f91a2c068c034701a640d980d970368811f50b9a96534473011d8197c171a173e865a4dcea34581b3e165349db831bc0c70063903e883f9c0ff20a170c81061bd1fae869a4c9981a301f9c86c40b2108fe432d21a600d3206b20366011f908fa929a02e6a239808ec046d42480297919ec05c646cba1a300da0165349db81f441fce07f930e108fe447fa1a290d1a8690468b01a380d220699035901b301a7c0da6023f211f50b9a965349db811c80b80093703e883f9c0ff204864b05a247809200e6f452f21b94146e0dee037e84d903240123a0b6c060436bb13b808fb040045cfa196935e28402020b06c4118dc0c6f031c018e40c7407d107f381fe4319a0fce45ff0100511fe965f0b05a10551cde8738439ca1ce91cec88b70372837380dd006ea06eb85fb81bdc0e0e03868389c0e4c0e5e039a01ca01bbc0e2f06f301ed109aa13640b182118909621338042f82178114c14ff024723ddd363607c1425e81470132e89f74af386a6828505b4429fc0521028021634179c8a6f44f30279c0a922cbe080088fe432d218042ca68d9f436821b451b4c8d16034601a380d220699035301ac80d9006a5069f01a4008fc929a020d01244132e848645bba681c19cc297a2c168c17179d1a3a0200223f911fe8b9f432d22ff80c02165349db818e00c7207d107f381fe42cbe160b4737a1ce11cec86e506e70375c1bdc0e5e03a101d201bee072006f304d902c609ac4020521a290d1a8d16034701a641a7c047e423481244090c849931390401447fa10943244041547eba1144107e041e02312493908ba11b042472297c24c4100111fc8b9f432d23ffc12ac0957025603cd8174c05d5092e21a991a9c8d4f4354234580d18068e068f81a740d5a0dae036c01b701aae06d606d781b801ace06ce069b811f908fa9a8645cb01244090c8474049b0126811ce0c960af5226fc19cc0c4e2a1708fe432d23ffc0b9a89370243223580920091f032082979135c0cf6030e92ea8cd20100133101a490d2e2100811fc865a4b29a54e11b3e86d042c7034580d180698034c81ac80d980d97023f211f50b9a8937023b011b50b8c849021950400447f2594d1b3e86d146d3234580d1c0691034c81b301a7c069002e6a69302054173508fc847d423510e58d16a68f40800965346cfa36991a2c0691034c81a400814841a08fd040042010594d1b3e86d146d3234580d1c0691034c01a641a7c0690047f211f925344f56344884004b29a367d1a2c069903530265d085411f6080088fe432d218042ca6855a06cfa1b410da28da6468b01a300d1c0691034901a640d4c06b2036401a941a7c069004cba1029340a04864d038297919cc681a0a3a558625342dde11fc84910249041c847f21969172c05b805b784884243423f90cb4866445bba19e4124c297a33c686820344866202efc040045cfa53ec33d08539029d01dd41f5e13a90ab919e5479305ab0b5b466902a1a6182080088fe4cec2203c0810046503be81e08141c047e4b5c8699820022e7d336e8539029d01f101f5e07d807db03edc1f7e07e002ae21ae50d748d16034701a740db806ce08a902e790b9c8605084e061441f8c8b0e03ea21f5913be1933428211228cd1a3c980f2c0f36050719b0832d219c0320449910d4c8d4f4354234580d1c0d1f034e81b700d9c0d3708a913738302879e8ccfa31b81fcc07f830c10b9f432d2619918de0638031c818e80cc00661076783c1c0fa20fe703fc817480ba8065c065f064b4141c13a004ef8661c0c0a1ffa0800996b4cc081029324419321faf040147ff8105808d4047e434d234d90d18068e06ab81b580d9c0b9e42dd018700b12165f020aa22dc2fdc07b442589840820026530081498cd07e72285c32ba05890c9983f5d32bc8d16035c98e18c9308fe847f264bc0a840fce4ca9a34580d3a06c602432633cc91c1a640d7206cc023ea15710b9c8b3732470400420106488142e0fd744ef8650d325e16581f9d08fe42c48597c32660fce495082e790b9c91220c9b234580d3a15603123069909f084f982ae42d58b33c647c1f9c8a172cb1154c484198218342814a00a54052c03ff2277c0ac8646a0d3a06c60c6784868b2c0fd78c81211d8911c1174252461f911ac06c448f0847e8374074082c21917854b817042ce4597c30ee18ce07e7263f0322018d61faf08fe4c81234580d3206b5036401b3008fc847d42a201571166e05cc42488b77820021a280d8c040a423b0153459f4100511fc8fff020b0105531ac0fd74c70a34580d3a06b0036306350090c846a023f21a690d180d57036b0187031c888960b2e07b4845b85fb823661ed20d3206b5036401b3008fc847d498a011a80ab88b77059b85cc85ab0285cb33c633c1fae96d103e0a239c27e411d0acdc6321150e08d7023f22c9921021a6a080088fe447fa4a842a381891468b01a641b0e047d423f261f808d2189902052345d0d1a963b034601a381ade0d7f069f01af0090c8562024c81268126e05cc42db02c7c0ab8854e42baa18940c6a8e6f439c21b941b9c0dee06fb84d90091c88a60517849882002215808ec08e602ae22c7c0b9885720b8d04004200a23f91ffe068a034e81ab41b5c040a494d210940d348415434601b1030fc0486494181898c3e416e011ac164a0932181f07bba12f8115c271a0d728d76468b0347c0d14069d069b8285c080088fe494d011f508fc8fce4b33a2d582c543f5e161c18370b591860832ca579832c45b048a942838c26c113426d41a290d1a8d16034701b300dbc0b9e4b6405ce836e01b38c29c1b78173c85ce447f219690b840b8621c116bc0b29a367d0da28d16307b065942cb239fd1b9c1ca20c44063649151493822691a9847f21248124c136a0d1c06de08a91375847f2127422c45ac8b67c2e7d0cb48614030a81858185c0cc6076303bf80f980fde02e882e9c0cba0cbf02b2180d8200223f9090c9812434ea213c911c1500b29424dc23ec23fd18ae045e031aa39bd1cec86e506eb837b81bcc048e49b20227c231423f908b084864697a1a3034f41001080288fe42b905e050804041604ef8597c082a88b70bd0234581a5c069d035081ab41adc17f70be8a5fc5090011620d9a86ce434601a381aae0d362db117d1448f05fa8bbf41888114e14b80a5386368200a283808d4047e434d234dd0d180d1f06ab81b101aec17d403f2a5f5c0f728c570bcea18d510be590609c485260b3f96d28543815712f0a153a11fc84864bd5017390b9886850294014a80a5807fa4bdca116527f484e0434d21a300d2a0d570364859fc16ee889e054382658a8ac1388127c87b942390239c08e80c5707bfa1fa90c6a86500290013181cde86e5277508fe42e001274093c0b86027101fa90f728554062b9199834c83558b6c417c854b423fd196c8c57045f018d51cde87384372837381bdc0e4603a104e0d1d1c048e457fa18880b8005c902e6233790b6c051a20fd070d09d105b80236017310b32164613be165f0bbe818143fd410012ec4869d434f234f91a2c068c034701a640d6a06b903660365c0d1a040a4507011f908fa88e6023b021580b8c055c42e622c7c2a24188016fc15c608009745020521a291a2e8d16034601a641aac06b9036401b301ade5d4e1c1c0e16265d08fe450704e8108fc847d429505b98090c8474049b815380b98855c458f8b77820021005084a04154228828382dc68699434d234d91a6e8d16034601a381a3e0d27069701ab41b2c069503500355c0d6c06ce0354035d82e3888570214813840f728c57022f018d51cde8e7643728375c1bdc0de609b204628200223f90ab885444b80a10a0132e84b00b8381219089a0499024e822b80b9c87b942950315c09b207b2431113f5847f212000b70045a45cf214a0270423f92de6848002dc023580b988b9e42e3214a808ec0927421621139132c26be11fc8486422682398085884bc04cb05574097c04d803dca1ec90c444cf611fc891f026c96d2847f211f908fa88e6023a811d8090c8f7f43f5223582da21f9608008a0e023f21068083004d80b2e07b285ab01428b33c5b2cb29c23f90cb49152256f06d1496021a38919c23f92120196a0b8a121a2d5816b60b5e05b012d761b7a22a40b9e48a9043902e7434f90d1c06d12ca70d1606cf9653827804fc847f219690b6205b20b9908fe432d216c40b6407ed02e625510b29c23f90cb4850d028702878143e0772077383c5c1f0c07c907cb03e5c1f3e07d00241019780ac80a0e2d2f085e082b166307d321a2413be0fff0b29a18101b3e8da6468b01a440d28069906a381a981aac06d50348018700b0805a8050b859dc2cfc1f1a096226be0800847d423f2235c0814842a0ab5926182002599d16ac0f8f423ea11f908ec04690205210682a0886220517019180c6c93d42767158e0afc818d52c9a45b60d0a1659452f247dc6cfc3759201c58562bd818da145c06220a5c14d588e78b9f85ab041cc23b4107d4aa78e7e8b260b9f85b705908afc856380c6a9015491312188302018042ed455602c388ddf46f321b941bae0e5e03a1039d88b6c39bd1cec86e506eb837b81bcc58c211fc868a4346a34580d1c0699069f162d8200211f908fa88d722df04014b1408ff88a2960f823f211f508e855aa08ec04742b3d13640463a2319116e045d085a8415824a0471865b2321c195c0cde462785fe8200a23fd26c811630463a23192abe123a0dc88dcf437281ba01cde0e8722db159421530e5e4372839bc0c6a95970c6d04014737a1ce50dca06e80372039780e3a056142b021518151c0bce45530415831aa406431b4577865b457b80c6c8e6f439ca42900dca06e809e081d080e80574a20a60c3e03100536031ac1e581e6c11f024c90d160d610635431b217e894741005215289a644b7010d020ac39790e6086e50374039bc1cfc0e87031aa18d90cb28658433a1044865b219652b8e19621c6e0e7e02b0a15810cb2865842f802fdc5e741914190e41d2250015bb437283978234456720e60930c437401be09b2411d049f410050e040e370269215850ac0843422e306e446eb21b941bae07322163040146ef838dc118c856142b021520086410562b1c0635490c239f90dca0e5e03a11023872f01c74ace44d5c205411d023ec45cc200c2e182cf439790dca0e7e24190620061f14d88269226990802896e04b7914c8372837b89b24414c239490a4278307424743a1b940dd00e6f03980412031b4100111fc8887022284d985cfa19690ce20c7e2a8d0400447f21b651b6e8d16034881a280d3a069c0243211f908fa846a22df15471b4d0dfe0389025dc27d4113426cc2358243423f90d988d9e468b01a440d3a06b408d88486828f04c0824f04868228822d820ac12f812fc07b942900f7f8315068186f7242a00df086fa43740375c0e6007452a95074522db06e503a110de898d08c685b7016085cf4405c8b6c4200398410290d221a420b9a85da498a86cc85cfa54951a2c0699036c84f6c0bb486d146d321a380d22549e173e86050302018040fd087f507d301ff80ff405da46cfa1b451b4c8d16034701a440d320d3e0348129a85cfa1a280d3a0d9f094d217690d3893db43488db786cb2365d1a2c068c034c8345c0d3c4a6a11ae483e25dc1736080288ff423122319114c042e250306050f0b08d608fd065a436e01b8819ee199208e411f60be225de0d1c1a3611fc865a450f826bc3d7419144f7c315c4e7418a0193e17fa0a44337a141c05080f5908fe45cfa24dc0b8a047d434e21a441b6e13db032b217d464bc4d904634315c4e7c10050840042109f30cb6463b018f44f7c32d90b94067516ff04dd426b21178231410050a7c07e20a5224941245838fe08d211fa12ec137a196c862a031412538200a229c0b120636439c21ce51cec8dce03740375c1c2c0dde06f304e4d08c488c7425c810b42214137527ce18da1b3e939e0da3074219bd08df2929140a19bd0401429e014f80c44507611fe8cb64453816240c6c8e6f439c21b941b9c0dee039004d9116cc05b50ae1087608150521091d0cff14df0462473b2375c6f3410050a78053e15bf040149ad220fc0af42b7e11fe848c28c706f0118f058904538118918ce84dd427204d6822a924b82c48229c2b84229c26ec32d92866142d453385209178c0c2f030d03b1c1dfe04b404dba1c2927fe385a0c44147d43e281f680fc451e628ee07e407c703f3c0968144b200b08ff465b2519d144c0eaf03ba01f48096809b74385238590dca0dce0372039780e06519628c604b428c912f82313145a28a10401447fa22380890048d03b401375200a907f0e150401447fa1198119e091703c20401509ec874243728712865b2512918ec063d0a0089ee8a0c87428a0c21b940dc80589097c026990e0687044a04a37380dd00e16039c8137918ce84540314941783a123a1d0dca06e803810373c9fdc1005095a04ae04af013410c44507e0c440a2e025a0508d0e708dce070b1393826b2373d0dd01c220b0818da09ec8a6f429104f1851705068381c1624114e49420e70918b136f06e5038513938200a1b901cbc041545e7215240c900be64733a37380e0604d0442f09a682de11b2838121c0d0dca0dce07070385809ac26de17fe176a0e248e264372837380dc80703097c09a6847f211f908fa846a024d048689f7a1b940e140e6f026f2299c633423fd1bdc07420247240140a320c66426f2462c39c41001274013b408fb0b9e49eb85ce834c81ad40d98047e42a222c7c5cf42e7d0cb48c6f031c065682dc02dbc97741244236c39bd0e7087394372837380dd00e1f071301d0013de8caf464f84f189e08bce835ca1ae91a2c068e034e81b389b9c39790e6086e50374039bc1d0e10050c690e2702848503823a048685cfa31b80ff0176a10ac102a1cde87384372837381c3e0e5e071302f390974064824d506b9435d235d91a2c068e068f81a740d9c0d3726e7068a4346a34580d1c0d3e26eb0a6e09b2237b90dca0e6f02c48188818ae18d2114e062209bd08a70311131989b62229808a2138343728377c270088c642990401526b49255246308ff46f7049289b9410051bbe0e6f0463218d50c68935a45eb82178179c92ca25a70699036604c345cf410050dc80e0e03868105509aa47ee18ae045e02312377d0dca0e0e0386813544e7c23fd095004a9091d0dee437ca1b940dd4070a03848135826ec1005082a910b0885046a090d045d091d0ddf437921b940dd407420717932084eb0275c3d6c10051c8c0e5e05e7214f40a7c0b0e0afb0401437704cd898fc4c48200c309d179c922d0e6d046a023a840a85870117818ae0634495784e8820024cd4200c1074221411c8085c047d422121a65082c47da264e04d609b905ba044b89278247233790c9a05c80d0308ff423121170091c85190537a271c4db44014537c10050ddc070a0221220f826f41b946efc137908c48e1646e706f0868b0d9f8200220d82a242178264428bc11be13ea196c9005245110e90b9d0401472f21cc90dca0dd706ef81c081bac08c744632134922c8269a200a408e1cbc873243728375c8f0432d9185e061818cf0401443f11e3838121c110dca06e8072f01d080e72100521bd08fe432d21a740db8423a19ce19920cb486b9435d234580d1c06dc036702e790b9c85b920630b9e486005ce820022e7d16dc0540084422e7914ec0ac64366234586bbc397d0e608dce037401c380e104a36196c85ee033a0649874323a1d0e888dce037401ba80e1c07300384840b84e7423f90cb48d9f4368a34580d1c06cc069f01b78173c85ce42dd016e4847448b45e7412190932123a171c1a06247e39be1b9e9210200b05280295014b422a49203036e236f91a2c0691034c834fc94d41b310d9c8d16034701a280d3a0d360200223f908fc847d446b0235c93f439790e6086e50374039f81d0e48ee0bdc2f3a08028cb6442f010b4246289ce45238490426ac1ca50dca39fa115e08e6240f04a4091d050c08a111458205223982434100111fc840a4236a10a80920091f026c9261826821399096813561bde86f946e701ba80e1c0709208f124419bd04f9427d21424278c123909e208df13df040045cfa255c92e42e7d132e85ea12cf046d08fd0652179d040045cfa2558132e3c3a18ae058418cf06e51c7f070e46e70e86866f22f3923cc3a1e24562b7e18ae48c60b0815c60c4048460dd41c860b7a1262148c123a1c6e86e5072f01d08200a45e6091c874546eb86fa83108cde84c30bce8372870d8200a2118108e13ea196c8659432c2321c825c48d465b41354272c19f019fc168a0dbc454a237a1c160802842d042f04e885c7057c83728e5e883f9005831b21c811b9c1ce219bc862a0c69107f1cfd0d16036e1152868b01a6423ec24f9147e199211fe893f02508a6f88a90b9e847fa1254125e29be196c8659432c241c9190c067c0398233790dd03a1e0838847e48f08d2683230659847fa32d916cc05b40b2b08fe434e81a8423bc121a0d14868d468b01a380d6406de23d504c4064f85018200a273d0862139a14bc8d160d65040a468b068a8366a1a3037043158189e13260d4c8d4f468b01a380db80d6708a90a5e87ff83b790c221e060dd01cc21e2c86500f25043c082b096f179d068c0d35070206eb114a82e2093e8200221b80872102a196c8e5e43982417d0dca06e8073f03a1c0cb086594326903d830191b88839063582c50461864f8bce832606818737a1ce50dca06e803a101d0083cc18d90c6a8c3e205708ff465b22d9c0b68168a0dd41d060cb289ef473fa3738713418002ed423f90cb48514028a90b9825884da86478cef828a0a5e865b230f80c400bce466f22e388c3416f8677c196919cc067209b5056142b022a3c153e2f3a1c6e871e437281ba80e84074120f30401443f810f420ac18d515fe918a1cdf08fe432d224dc0b8a047d43322421034cc17c45e7423f922f6196a16fe2b7a1b9c385a0dca391a2152914f134d0551179d065106278681828b0ce7820022e7d14ee2c5e08028abf456fa10d00842105616de05b821730e37438ea1b940dd00742039c916d82b0a42d00a9010561a2c1a6608ec102a11ae11fa0c6c902a0c6b10a944d32457d22ae0bf6055fa17c85e7410848ac412a4114c231e0b5405450ac304014854a269922ae0abf457fa211c0862105608028a9f02a802f39097010560cb48683034206648200a12d8096a0bce426284158200a42a5134c898704b704158200a1100087c10560b584326173e8fff035d01b500ab885e90c0d040045cfa3ffc0a70053903ac01d680eea0eee078f81f100fb00fb607db81f791f7e07e004a7843742212911705cf217392238055c435ca35d91a2c0d1f034e834dc874c28380a100f4743088fc6888a0401836721a380d741572202e873246eb821fc087a0dd6082b065a433222dbc236c1b910dca1bba080289df02ae21ae50d748d76468b01a381a3e069d0367034dc173c85ce4874a28380a100f4747e3221f808780689020aa1b911b9e8dd6437281ba01bae0e6f074381cc886f423f908fc847d4248824dc243423f90cb485c405c38121916ec1992161c408e0cb486830342019910db88d16035c855c83722373d1bac86e503740375c1cde0e8703991023860b830385e74400020ac33d852f43759201c06e446e7a1b940dd00e7e0743907983728dee85c30170885ec27787a3c23f90cb485ba02dc812190cc88d3f43488dbe844f848e82b021585154c41ea0e040e6f031b218d5215289a645ef82fd85e74277826941b94737c1704213a90210b9d0e6f439ca1b940dd00e5e03a101d00834c1704573c23f90cb486b9435d234580d1c069d036e01b3821180b9e42e7216e016de048642e28664847f21298129c121a170e199216dc0b9e42b2a40b0366c345836e41b110d181b360d181b120dd01be20dca1d0a190c33be0cb286584322104985478bce865b219650cb08c860322040e466f441a065b419650cb0864420810a5e428f04868247210550df086e81b9f1046196d0e6f439ca1b940dd0074203a0019650cb08c8620970cb6472f21cc10dca06e80737839f81d0e0c66432ca1961190c4112196c8e6f439ca1b940dd00e5e03a101d0081fc193466f432782ff432785e7430f85e7413544e7419612086067c19bd0659432c219080bf42f3a0cb2903c033a0cde832ca19610bdc064c179d0dee437c21b940dd00e6f03980407831b41708332429bd0a30337a09aa8c3f179d068c0d7d0628179d0cb6461f0188080843798463416042ba4337c66f422d8247418d9203c18d60d988d161afd06ea0e3d0628065b22f390c3c062a19bd062a03100cde83060303c5e7432d90c6c8635461f81884179c8c4f19bd0dd70e650400447f21f100f94040a424321a350d1c34fa196c8d0e03440cde820aa1cc91bae375a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13672 17767 == pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 52 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 52 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13672 17767 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 52 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b52 : f 52 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 52, 65, 73, 97, 105, 145, 152, 181, 193, 205, 207, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 52 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b52 b72 b76 b90 b96 b102 b103 b113
