import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 79791760605869319544422404)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 81000834017453136196747268)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120295719893919480815894662)) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 88520954929301) (leaf 88520954929289)) (.fork (leaf 101715094446217) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 14698143899) (leaf 10403078283)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 88521223397517) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (leaf 122606352326811)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 31338833158153) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128104447402149) (.fork (leaf 128104447402121) (leaf 128104447385737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 97318524477583) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 64325524299827)) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135801968418967)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 128107132035271) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458639373) (.fork (leaf 100344827885064449117683724) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 121510062301325) (leaf 130306155323533)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 122609573945543)) (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405666967695)))))) (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 140244250521373594172883088) (leaf 1744981))))) (.fork (.fork (.fork (leaf 134704470319301) (leaf 134704470319253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116164807) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526963769417)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 1974385))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 66528306044981)))) (.fork (.fork (leaf 68727329300533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66527500640313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 141303956283625)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (.fork (leaf 68727731888189) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4358443) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4227385)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4505993) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4489649) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4489681) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4506085))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020)))) (.fork (.fork (leaf 13825564750) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 1925235))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39a9851283494153e0bff067187f125d532d0905ca85a54132a2f2906d7892a43dd217e91f94830ba49530c95059c8b804185e16e51f94c7894103d2f2992c4897242cd20b390617828943c4a0d250fac835a411b20a9f040f82ffc605236291714cb7043f553629864a832742cba16430bb782454140a16510f68890a611e617b30b7585b0a60530801064e82b0c3ed60cb3045987eac12d60d810b2e821d418fa1fa314c849726100216c30fb5823ac19d60cb30b59826cc11661e8b06c587eac10360af3054587e2c3c160d811524830bc1a720b391424858642bd2176f05ac8207c118a16851d8483274152616430f218597414a609230bdc8291415220ced0b184a926192a0a2506b082a7c3db21619048c889842edd2849869c82ce4133215e9054f83094103d2789864e82a4c2c861e4311c4c597414a60c6b04d98286a4b130801064e87ff42dfa15fd0617859741a720b390fd5859ac2cd215e9065985ecc103e0d73064587dac17660c2506c082a7c13322b090bb74ec2612a21df89584c26e419861f791e84c25843da12d098600832745ce216690b108248452e20c2f0af487ba4103e0daf05b2897c42dfa15fd0b2e87eac18d60cb304d98322c16961f6b0af987c2c7be21f9504dc8330c2ef21f389ef8c5fc43e5208a90b44497c62fe22ef10f94822a443e316891f78cb7043de52ef19eb8832cc3de60b0b06c585b0c11d60aeb0b59836cc15161f8b046587e542fe23d210bdc87ce42fca0c150b4285a24169217849eb8c7dac7b020c7f0fb68263272e31629050e4a5c63ffa2c3098b8c27b414a5217186598282c2bb12e71859c830bc3ffa3a310b88832a4192a31b106d78b8042dca081f0470827441ae60b730bb9823cc196616b304d985ecc3f56080b0f0585bac2bb20ac30bb48a90263633d3106b48eac419660d7304708274275630801064e822cc3f560d810b2e835843e32087504ec8582c3c160d0b0b59826cc2f6616cb067585f2c7b0224409e98c20046c620cb30459836041ac215d91098c782c1366177304e84d8c6141608e10aec4e8c61a420c790b1a836bc6fa22c3196e08200411660d8106b08c0c62bb220318f058ff4613662fd1867585b0a6fa30801064e835a46da20cb3045987eac1b02165d06b087c6410ea09d916c08342c2f6617ca9b68c7dac7b0217b5063f4ab463d422d809968c3274169608cb19a8832cc1b660d690fd582bac2cba164305614bd4616ca1e6919a887e5276a309b518a84ad461792094899a8c2d2c3e960cb304d987eac3c1626510b6c4a5466f220cea98a8c203442a30a7506bf4f9465e420b4a9728c2a2c2d660b729328c32743dfa2ee09528c325416720939044282d6258a316b30f154d1462e420d809228c5a243ca20d809428c9d843f553051864a87b9417913f9186d58584c6f2309b30bf549e463e860b1d134885d34111a09cd0fe6820b4165231910fe24a6463d461f1298c8c2fe419a121919ec087a4411d63ea10bdc49a46171a0d8d05944aa46192a15e5053c48a461756089c9e48c5c6c2c0d2c9186008325415b616db0aed85c6c11360d9b058d82bec1a4e17410b8982cc42eaa0b449e88c5cc41a412d118459836026a231df1053082b6c2e36085a9888c5a4c7b420c93044987c8c4c23176304694e8463be22a11856d8576c2e360d9b05938349c5cc124118b3585ecc17652811854d87c9c7b412011854e8266c67c20d9b06a38577277c3093105988a40267c31693058d8326c4ac2171b054d85d8c144e1f27046987c8c19252ee18efe859726dc30bf11370c5cc42e813ae198708330a55c30ce304494cb863fe21df105f8821c43c6209489270c31c4129138e186628e4842c2530e1865987daa41c31e7105d6877c25ec321a11ec04dd8615360c7a93b0c32cc3d553b618ef4857a466c315dd042c85d027ac308cb16b0c5b0c1b660aea92b0c2c6c1936171b054d8289c3e4e2e619ed08224a6cc315dd0fd08591c5c421df09930cf68419252261848a8201278c3160d0b864b186193a1e8b0fd585974157a1ebd04fc48186196616b30f5585aac4f430a1d044e4ee867b4209d495d0c2bac3f2a0db304654f686192a16930f9985ccc11a539a19f008251a53432ea10b554c68619620d2090d0cd48417713ea18b5982a2a5d4316b304354da862bd21de916504ea86153609469550c3004153a1ee904f48b2862e8234a18aee8928613360d9b06a34a2862e3616469850c32646c4120a184d982f2a7e43165d1790c32cc3f5537218f0989c863f0a0beb0b5987e2a66430cbb069c48c862e360cba9e90c26e42d863521854585acc11d5392184258a48619661dea9890c788c2cb921218b38877c27c4316471710c5c6c15b536218b2189886158609f90fb5832cc3d1522218b8d8776a78431df11610c7ec4129134218b8d8591c50413821842c8577250430a9d06818580c2bb93fc18400832742bea09f51ee0836f41b0217350b2e4f70611662dc186598d7063ed616c292e0ca704158539c18fb582b0a53830c9d0afa827d41a6a0dbd0b2e4db061b320d389360c5c6c16353ac1864e82bf413fa165c9160c5fc43cda0a929660c7fc4153a0ba50f6b82c3c173e0d5f066f87b7c140609030aee8591c128e171b054d82b6c2fb625418ef882fc418e20d3104a448506160a16c29f20c20042fe2167704bb823dc64012a41864e85974177a1ed904ec8789415d1244196c0827d43e5a0cb49820c5fc415260853062985a226f0317f10f5f8217c2d112b81854e8780c180615dc9ec0c79342d852d8184a687ff43de9258184818280c2bb92981860082b6c19761df1059c828e414061fa1124085d02650317f10ef382c5c2d112c8184ed87a6c3d752481854e82c6c1336171b06cd832ec1a8e0b3904818577276030a9d056d85b6c2e36089b0b2385e6c2bba1fb506904a4062e82310184a48326c7c030a9b0bed4b806153a1693064187a0c10f20dae9900c36042d121eb31600c26cc2be53401840085fc411661ef306c0830fc2d11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2704938b98267ab1ded0ae948f562ed2165c9eeac7a843db12dd584f482ce26bab1f2b0af64975611d616b30455857b263ab09630609487562bf63ed58efd85c6c11361ffb0b938ee8255ab0a930635826cc2be60a1b18b88de0249ab1f6b06598be9251ab171b0afd4c35619620bc8906ac32541b4a0d3105f882f242db6089b051d4cd563c860a150afc4f55618021ddb0bed85c6c15360cbb064d8905242ab1ee90ba04f95615262e558fb5832cc2dda081b05294a9567be2089c992ac250c14a6176b162ac5acc183534558f768c81248ab33e50eed4e1562f2a3df113ca82b0a40ab17f10f798be563dda16889bcac2dc417892795987087bca772b2761044e4ae56153a2aa10aee82ce4464216469acac2a4c16161e8b040d85ce414a61e4304fc4ba561526160d0fe5830ac19660db30fb58586c592b0cc30f218294a492b160d065987f2a512b0b39069c82e6455413f158f6a8224a5e2b0c9b04cd82a6c1b362114958ac7c6c2c5a2315844d85e1a7a2b0b1b064d8266c2e360a9b06cd8289c422b1f2706a382a742d2625611ed087d8c16c60c931e0ac5774582b1f2304694d0563d360926920acc8642e8138158b8d82a6c19760c9b04a382ce46fcb174105f48577277cb16470aee4af9646420b3899f2c5c6c144d23e5844d8589a7bcb0c95044283214125d25e5864a87a942e4a0a7698f2c5fc4152616ed0f768e4126dcb0c9d0b2e8200c10d60be30b598346c2c652ce586008bd9414f217410fdd836642e361e7b06024bd96192a0b1b0f8d85c6c11361fbb04bd829e410aa0a049ab2c5af42c6525658400832742dfa15fd0b2e87eac2cd60cb30bd9835cc176616d10f688230458cb096106c04d19619ca09b89232c5bac540a1ed09432c7fc4192a16a90f6482fc25f4b17f1054987bcc103631710b444ce96192a2bb91f0289094104a1f55062a825547d4a0af690d2c5bac4af13ea58600832543d4a1f25055283694185e0a9f040f82ffc2ffa0ca9055a821b4784a171b058d87cec3cf6292505c0835d43fea1e07044d85cec10f63e85060c821e2524b0c010ba0835643f22080506d785dbc16ca17e50f0c8cb443f293c258fa18581c2d8e2b789212c2bdc18021ff1064a82eb4498a0daf0fc882144638a0aa904a48776c2fb6171b054d8581c19363ec50ba04c716518a2ec51f62c35d471892ec5860087fc42e820b1b064d85c6c15360adb0bed8d31649c21df09262c2ae4468938c5855a87fd2518b0c010ff88581c120e171b0f4d82c6c3bb609db1e1085d02468b1ff1064a8f9145b0a16c90554831441292222106ad4f91618021ff1064a85ad4144217911c2282aa412921ddb0b8d8581c7f09384585f88276c3d3609071fc2c85443fe92f859ee0890126f0b0ce10b9085b42770b08010459836042d86172113024b616156a086d1f428226c2db61e07174287fd27d0b2f050ff84ba1618021ff10ef882fc410c21ec90ba0831441636171b06ad49216141a0bf11442c241c610b1e9b04ed482161b360d069f82cc81411392f0585ad87c1c18a20dc905464ac161aea17409982c7aac17560cb306d987eac15d625789c82c5a2414a61df30bd98786a7c0b2cf913fc4b81658020c6a9b02c23041b0126058b6885bac540b17b304794c8162fe20a930f798206c79b216889202c20043cc20b6106c04c0163d1a0a0d1ffcc7c1c11361e069bfccb0842e8127f9855a87a342e0e1f070b8d8226c16361ddb0b6d8781c15ee1ff1064a821b43fea2af9137cc2aa42d520948957cc30043be20bf1043089b8259f30c950fa182ad43d1a1f07044d8781c3d8e0af70f528369410da2b798f818283266f30ced11bcc20cc14a53d798b38835d43c593579844d85b6a4af33ac10b614e5e610f62979844d82aea62f30a270f89485e6181a367906264b9e62e360a869b3ccf244150d267986b9823cc196617b30fd585bac7b312c79855a87eb4141924798b5a857a411620d20983cc300416720d390af48dee62f32174093dcc34c417e13bb98f888360257730c010b30832a447b20daf1b9c832cc1ae61ed104e8859442e2239990b838321c2e360d9b058d82a1c2cf630b9061085d0417420c4d06bf4c2e642320c94905cc30042bc216e10ba04dce63de61fab181c830bc4ca23d38919cc7cc413e13d398bf8890a43da209d10b888e6642e0e0c870b8d8366c3bb6167b191c8a8e619921688991cc7fc4192a17c906a8825242ede1f0515484a0e65ac20baa981cc30043dc21de10ba082c6c2e361707055a87db4151923d9860082ae456b22cd9061787b843bc21741058d85c6c1ab617071ccc87fc418a20dc9055a82a3279b30c1d05294b366100217f113288d704196608b30f7985b0c2dd617b313acc23cc7cb13b5996e08e96256b308010bf887eac18d6166b0659826cc2f660d730af982ecc7cb31ed104e882244152224509d2cc2004193a08b30fd585b0c19d609b30f058576413b2096906b4836043e32165c9bccc7aac17560cb306d987eac15d63d99932885b0a5b331fbb15484d6665c420bf092ccc787416513999855a87a3253330c010ef882b6c2db609db0aed85c6c11361e9b06cd82c6c3e761e7b0afd85e6c10f61f070f5d8241c1a4e17410fa08b8644a32164d0f268253418fe0dbf0b5a828324a331731148c4e4662daa0c92948cced4444320dbe908cc59e41aaa0c78970cc78141a0a0b0506d7830bc64331ee9059c48866192a2ea90b6a829541aaa296906d78b7a469d20b9511f4830bc144a0d25054f8ab8417fd23e98400883a419292de9840083254193a1ffd0b7e857f4185e165d044287eac2cd6176f065985ecc19520d7305d98f5a269d30ca90400832546ad20c2f1074c22142ede16c30fb585bac196617b30459823cc7ad30d8104a88f4226ad32c3106b48b704756129698400832543e0a0c850bb782564185e0ca9047087ff4735227a904ec857641232166906c0859e41166171117d4c32cc1ae609d093d4c200414161e0b0659826cc1166177306c0825443da1) (ReplayFast.packedGroup 6 0x8f304d985ecc3c1616eb04ec82b0c123209429681cb80c2d661e4b1bd6857643c1609b30bb98a7b25c070b7314f64d80e18ea1ef49301c326c2e813a039ec087dac11d60ceb0575832cc2d6609b306d987f2c3c561e0b0465858343f2a0d6505b28307c3eda35bd0f5187cc4145e15d90b3485ae43e8a170d04fd858d41b360d870be64ebf611ca1f94957ec35847c1932fd8f768dcf245fb08010be082ba259fb094306c085dac2d660ab2947ec32cc61fb0aab050e483f62d6616ab050e4bdf62fb60a9b064d8251c611a3dcd109a48df610020ac104744b5f610021eab05d5832cc1b660bf30fb9878a42da21f211b02499f67c422b809d3ec59a454fb1f310f5187d1419f60afb0b8d8226c163616db105c82fc240fb0c950fe28fb54493937bd8b4f89ef63e621ea31ede4aef6198a0ac5058c82ec27b7b1e7106718e8b26b7b1f310f51882b46d9a308d05f8486f6192a3d4d05528304c183e1deb0bf5832cc13661ef30fa58c1042eca1f949c5ecdeb41b0128bd941e82522617b17f11eb087e541592373d9f788c1024e7b0ac90fca4ecf64baa16c2959ec22e41009333d8b4882742467b0a610ba04f4f615f6357904f84d4f65b9a2b80929ec59c42e81393d867e8a3b2527b15eb0f314c4f67e6a0c9c909ec2d8c16653e3d84a4885d411a5363d8eed88fd42e361eb50b0387a1c188e0a27197a4d0f64f1a26511eb04e0f615360d7a941ec325419c60d1505b887f125fbb0c01064a82a74110a0b39069c82e641b3237e496eec32542c8e2b350b8d87ccc6ae931dd84da85d0243bb1ff10eed87cec2bf60b8704a482dc43f8a0b2d04ba835d412b134dd8ff8832543caa0b15068a8b9d412913f5d860087fc4192a0a9d0b498c674144e16270b8d8226c3bb6177b0afd8591c164e09a7057d825247b420b3305b88234c3f8a0bc504518296418b21e850aee85d0413ca08190b5887d125f3b279d19f28f6324f3b0a9d0f898224c11460aa31ed08acd42e4e15dd044d825d46939319d854e87c4c112608a305518f684566a17270aee8226c12ea0a591a4ec331c11f9249d8bbd857ec3d0a0dc4984ec30043bc21ee10ba04bc7618020adb04ed8c8342e361e9b0f5a82c6c3d760907040682ce41aea0be90ba04847619761ebb0b8d87a6c3bb609db1bf689ee41291221d8bfe8f0761a4a2c1d8b618a5441825241d858d8326c2e360a9b056d85f6c41c237ed8ff889be419293bed905c8266c49da25ec91f6c2ab411393ded8b498349c194e32b492f6c325463da0a9c94f6c324413a131ed858d8266c5d1a25610b8d8366c2e660d6305138351c50693ced905c8266c7a2a24ed86cd8351c570128ed864a82a7462da0aa906388ff343be20aa3045182b6c2bb62b350b8d8366c2bba0b270693881d262db1ff1064a82a7470da0aa3045188fd4566a09490aee85aa41a621f63150882fc270db1ff1064a8ff343daa16a912a64beb6415a308c9bd6c25a416d20ae49dd6c309416ca1f9499d6c32543ce20ce3048a826643f8a15fb0efd85c6c11360cbb0f238f734711926ad865682ff4555b16c314a88204a455b0cbb0f5d8ffd42e361e9b055182c9c124e32609056c2a7416360c9b04cd85c6c15360d9b051387c9c1a8e3da11ee68224c5d1a0c9306b18c0d2425b308d04cd8f4541b360d471ee64e8b6561a09f09516c226c17b5322d857287e52445b1ff1064a8f73459820947055485aa4153617db04a44ff36529a21211a664df36153a0cbb051382ce43e2609e916da4f7364b020a9c96e6c5a4c2c8e09470b8d82a6c144e1f271ed08b33411a536cd854e82b6c529a171b04818280c77c93ccd9e8a8c232599b0b630b894d33618023d1514a68db82519b36c1144a4c3363d220db89066c32541b4a1ea506a785ff42bed3b4d86d287a94117e17fd0f674f536192a16f706d285ffa4a9b0c93122a82522529b0adb0aed85c6c1b360b2706938c9824c9b0b1915264e936480a1ed09526c7f941989324d9abc82bea449b160705138329c101a3da105168224a509b0b9705f08595a409b0d0706cd826ea5f1b2c5104754de3613b615f093c6c5fc4152617a50fd287e52471b33e50f894f636153a164704638577412ea08fc94c6c5c641a321e1490c6c7a8c2e253e8d84c282d125d1b1693058d8326c2e360a9b051387c9c791b08d31ed08c5d2691b08e31008492366e1a0aba9c46c3254110a200c9846c300413c20ae10ba04bc362c4e370d844d82bea4e1b2d8105564ec361a460a449586c2b6c2bb6171b06cd82c9c1a4e250d9ed085c4a721b08010aec85b6411423e0d8fb0836025c1b0c010ff887f44106215f10bcb4c836153a0adb04ed85c6c3d3616470f5d8577417320d389006c26641a713ff5854e832ec58ea171b0fb18ef9257eb177d0aee4cfd613220db891fac2a743bb617db041d85c6c15360d9b05138251c194e3074977ac32742cba08030fd5832cc1ad532f5840683254163a0aa3064987c4c3e66082d0ff68bdd241eb3775054e4fdd6166608d297bac2a8c3d993775865d826ec2e360d9b0b238341c2bba1eb504064d5d61146257585138324a72eb0b391cbc87ee262eb08a30649485d6194e0d9b041d4b9d62d261ddb041d85c6c1b360a2706538d0d416252c75865d8df543d7524758538877c270eb1e7f0bfe82f3a60eb15dd103acf68440693fb584f685a225f6b3ac11328878ba4f6b171b05c34eed61b0609e9059c8e5e410f13db58fb58330a5b6b1f630aee4d6d612ea15dc92dacd054120d39b5854e85a4c2c0e09070b8d87a6c2c8e0b27049385774656b08d31ed08358c11252cb58fc883484159a098c9c5ac2a742bba2b95121a8591a7e6b15fd0b7e859726e6b2651120889012766b2b0504064acd62d26164704a385c6c15360a270f938f684526b08d305b18224a426b0a9d0eed85f6c7aaa171b054d832ec128e0b39069c827a47041343584518234a486b171b06cc8cc82506b0c93181ac2a8c2bb920358fb18224a7fab1f1504694bf562fba165c9beac5c6c3d36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x335b85938589c4a193d5b854982e4c3fa60a330b0a82854102a089d040085fc4193a285b0b2e87a64147a0c3d058085c043d422d8106098d86a50b708010bf887c6447363b9a97cdc77c465c20a710ba04ee6e16a21ed095cdc20042fe2239b8408827427b3708010bf88327415262deb0fd28f06c2d861f6b067582bac5c560cb304d9836cc1b3a08b30f798252c13d61e0b05e585cac2fd60bab0aec8276445821f69051e830f41b020919058c87a845b023a1b0fe9828cc2c2a0c13044e8d86e2d120aed05564e86e79161e1506768fa2c54a53c1b8400822042d8617f10fb5833ac2dd60cb304d985ecc3ce61e0b0479827643da20c29047c82d425bd70801064e82a4c5b1617930fc987a4c6d962b6b1ec087dac11d60ceb0575832cc2d6609b306d9878ac3c1608cb0aec87e54135216b91d2c877542faa170c95b5c2004193a2aab0aea8775417aa0a5d040b85e7c147e093f059f834041102099d10188576413b216c30fb5823ac19d60aeb0b75832cc2d6609b306d985ecc1816080b05e585fac119608f305748b6043f2a15df0bb282e1468021ed11df683544117e1e9906318304a5557242b1f254caae100217f1064e826a42cba1fab0435831ac2cd61eed065985acc136617b305058592c169617f30af982ecc13b21f950b448deb41b020ca10b50878a25c570801064e87dac19d60cb304d987eac3c16165d04d485762485717f1064e85b0c3ed608eb067582bac196616b304d9836cc3f961e4b0f158782c1196160d0aec87e54147a17690b868232415c936cb8bf8832744c963e4b06ce85b0c3ed608eb067582bac196616b304d9836cc74b21e4b0f058232c2bb21f950bb482b2415c93d4b860982ab25a971f4d0af64d52e15b616db0b8d8226c3bb60a3b15a84f92e10020c9d1d858e22a4c9708010bf8834042d8608eb067582bac2dd616b304d9836cc2f6616730f058232c11e615d90fca82744119216b906c84f62e1b2209d096c5cba2c152616c30575836cc1196218b8b6987e527d1731d505564ba2e1526308b19458243c171e2f0a9945c8b045b823c8b854987eac1036343d05294e22e193a3f211ae04c22e15260d9f061f8bc2e14a635c11385c32cc10353b0b84d48c0c256170a9311608b8a42d86343d172a4d42e2dda0a529285c32741526085d062e87b0c13860dc305e18214c18a61697056f85cfc2dfe1dff0f4e82e7413260b931e598cecc2ffe373d185e82a5449e616b30b8582a2c15da1eed0bf88efb4177e1f4906648d3cc4de635731098827624de715d90f5c8782c3e7209b30bbc833ac158534f39c798c0c249e7176b1dd94e3ce1002080b0fc58211445fa0ae90b61828043ed60ceb0659826cc3d960bcb1b014d5ce100209690f348307c3d461f3116398eecc2d660ab306c082c642d3e3dbd1e39c79c46ea52c73840082dac2ed60cb30b5982b2c13960ab3065a87bd43d420d809dd9c582c11d6334299d9c5fc418261deb0bf587fac196609b306d987bcc16d61f4b06758242c60820ac304ec8250c19f2273c9e59c20042fe217c904048d8cc2ffe0c130ef582fac2fd61feb065985acc13660db3045982dac3c961f4b06758242c158615d904ec8250c182a34c29b19c5fc479da0bbf1d6987cb4767a2bd31961833c46ea6169f1fe1832cc10960b6b16f18d58c12861fc915614af4e152a1fe5060a85a7c3ce2375313de8307c5da616b30bb5823ac64c52ed3840082bcc3f162d429d69c20043e9a2a5310a98d70419661ecb0af6822ac2d66160b06e5827646d8609f49ba9c32543daa16551bf68776c17b617db0b8d8226c15360a270efd87dec6325215399618ff0c196608b3042587b2c44a52a538bf88a30c4d2522538400832543daa16551bf6833c43bb60bdb0bed85c6c11360a9b0513877ec3ef631930b4f899341b020c7514f6827d44142177298c9c338c178a17130f5187a126d27097d0aee49a4e2c52089c9d49c8c8c51da0cfd1b718f734145e1f4d0ff88d78c15b6171b0eed824ec164e35c1065985bcc3de6084b05b582dfc6426304106a48252418e23b630f0e8f28c1652169f04688aef42fca1f6e9909c5fc43fe217c90404825241a6237e30b4f87f946ac6094312ea82b0a6fc70c950b498f28c7b7a0b151a1a48f8e192a09151e514b78e3fca0ac49af1c30043fe20bf10ef885cc41a620c710b388a4026dc70c010ff88591c128e0d470b8d82a6c1b360adb0bed8266c17e21df10638859c45ec72da304a44dd8e3f62175105944ed8e192a0be50b8a834543ede169f1ab1c786419892563860087fc4153a25ed191182fc43be21731069885d043f623d229931c250c1585226386008ef843fe12c63854e82b6c2bb6171b06cd8591c164e0d271ed08224c62223ba384718577257470bf10ef8859c46d462da38f1885d026b471ef31030827ca73471e190ffe8276263471e7106718e8427d47090706064ba8e2d4615dc9b51c30043fe20c710b38825245e4617409e51c79c419c627bd0ef882b6c2e36177b0afd8fc8e3d0a0bc49791c776c107623f50b8d8366c1b6a224c9191ce4f47b853d2384a48776c2fb6083b0b8d82a6c1b360a2704a38329c6c473da1064982a8c114620229911c2a7415b615db14a685c6c1b360aa304518591c40473ded0aee4ff0e10020d730fb58a7b43da20d510f288b3f419853dc38f768cbf42fe217c9196183054185226c30659835cc3da136c38f50831d24d870b6b04a18ab0e48ca0ac29961ce80c58860bae9e61c58a4128634c38fca82464717938c386508360251871eab06d582eac196609b306d982dac3c160aeb19a1c276415860cf904a14b50e3f0a084505e0858c272870a9d069882fc415b615db1b6685c6c1b360aa304518591c2bba3dcd1ef64b10e18021ff1064a82a743eda32830517882b4190a2f7d1846825242bca0d31106a82fc417220adb04ed8db342e82171b0f4d82a8c2c8e1ebb0aee8f73410b20d389941cf20c45073d610fca4f20e5b820801045982dac5a060d810f288e9342ee6) (ReplayFast.packedGroup 6 0x3c4f17068598417c2224f9a478795a789f0adb0b8d8591c5042284e9c27cc13c509f280f0f2b4c13e153a0be1170682b6c13b6171b0f4d82e1c2c8e1ebb059c834e413d215dd0bbe87df41a59318f8692824943cae1f5705f085ba45c1a2a8f992683512651f1f570f5182d145e1a0c929a47c90a4491f3ca70b614e23e2c420a509447c2c3c111e1e8f0fc788c3c4ca20c6b04d98f7dc2be63df09187ca03c7de23df09687c2004193a1f6b0675832cc136608b30fd58782c1796310704ec8a51c2cba1f19043e83604126a2d809207c5b0c5f1a170c9407c5b0c3ed60cb3040085fc411661ef31202890a467ef09d1117b87b427bef265116fbc7eac18d6166b1cfbc32cc136617b306b9857cc176636f7840085fc46e6a3a4d04e888bde53da169112284b3de18020c95064e82a741a1a09ad150b833f43ffa17fd0efe87bf4686e28770fd4831a414ae088f0b2e87eac2cd635d7065985ecc2e520b55056a8dfb41ae60bb30eed890142e3609d10fdd85c443f712877860085fc43fe20c95064e882dc3fa208310f6b82f5c1a6e09b71b6b859741b4a32230b9487eac10d60c6b0af8832cc2d6609b30b30835cc16961f2b0bb5857cc14361ed1161b8845c2d1120b7989b897ec156a35d71bf68776c2fb61f7f0b8d82a6c17361607064d8251c526f20b91b134c4de7c6e37ed1aeb4f8de3bb617db041d85c6c15360d9b05138251c194e3916961bc35446df53437854e85a4c2dba0c83054185a0c3d061f370baf824fc11fe095d0bae88f5e1b7e3dd799d282d341afd35d79b6b8935a4baf08bf17da87eac6e6a2fa890ebc27447daf1fab0659835ca6daf0c010ff88325412821fd10418826dc1b4a322304f84935e193a0a9306548865c44ae085f0aef87afc2cba1fab0435831ac196616b304d98de6416960d2b0f9585aac14360aad044e8f6d4422e15ed041988c1c431522578bf88e65c13fe08bf17da87b7c6e6a37990fd5831ac196609b306b982d2c1a5615f3050d87b44155a089d108b887ea732f0c9506d28f3b451d921978bf88327415260b0f044787e3c2cba1fab0635832cc13660b4b069587cac3d5615f3050d82ab4113a21170af68ec5e2d1216d30b1487e52462f3a17170b4f45e193a15df1bc08b8142cb93917864a82a741b4a3622908bcf6d413da39c6970bc32541b4a2562930bc2e0c14f13a17957383252542f1ff1064e88b046b8e0ab51dbd8aa9c17ae088f049f85e74195238e70b30882e416361f1b064d85c6c11360a9b061d834ec2fb637ed1214827443da217110b288919c65ce09489573c369477d932e7864a831c43fbe3d9b0f0e83154165138e798338859c6fda1ddb0bed85c6c15360b9b0b038326c128e346691b3c2a745702080d06498224c15460b7d0aee4c59e1a622c2090b3cdb8c6bc60adb0b6d8276c2e36089b0f4d82c6c2f3609071a33cd89c3fbd2467864a857941a6226a69833c325440cf1f2505528347c13de27a7854985b0c3ed60aeb0659836cc103608cb18d387a4c102a202698d3c2a4c14a61f650fca87f945f4926a785f682f22754f1f3d0bd14aa9e195220a69953c7874129122a7846882ca2794f1f6b0675832cc136608b31d234a29e570232229853c7db4139920a796e08ac9a7e4f169305938269c7ee927278fc885d02764f22211bf64ac9e11661ef31202890a4749a09d1040085fc4199216890f2883604138230309b13c3004153a0b4d0ffa828342cea1e750aee85d04167a1f911e884a09e14ea302785a687fd2404f17f10575897541b6608cb139e4ef1e2fe21f4b06558f3ea478f0ac90af64f71e7ac2278c96e3c32cc791535c7956389b1c5f0939c785498294c2fe20a93061987e54159235d49363c23842bbd3ac78f8a82cca558f0801064e8e31c3baa0bd50aef8931e6ff62d809c63c90a42d861f6b0675832cc136608b30f798782c2bb209d918ed87ca41152378114238b8ac528f1f6b0675832cc136608b30f0582f2c530d3a478f058a91e2bb231db04ec4891e193a3df11c2a87bcc177a337a9c23c9c2c14a528478400832743ed60ceb0659826cc11661ef30f0582f2c6f02390d04ec821f43e32290716c04a61e721a09d90400832743ed20a3d156883602750f0a931543c7a4c510d32879df68a3b4790f2b811643c251c6dc60a9b0bed8dfb2510f17f1054985b4c2d860aeb126a836cc11960bab134987e52460f39710bf84f41e49aa16c29683c5c6c3d0d35078afa827d43d4229078be083602620f2afd04004841e2fe20a9305298c81410660a3305648ae841585220796e08f01e10362c0785498227467f627fb05294a01e10020c9d0eea82f542dea37fb9fe882f2a4ff70ad317e88de443c2533fb8549820cc2fa60ac314a88584a4bf71ffd0bfe87efa53f70a2506928267a43f70a290b444fbee6bc628850ffa4dbee2fe20a931eda8250c3d260c331e7dc9cf42bd92cfb854987eac10d60cb30b598f6d42ed6083304a14bdee2bda0cb30f9549dee75422b809dbdcf5841952278c99bdc32cc141609d89ebdc2a742d261f430be187f0c1aba317b844187c4a42f70a750ffa4f9ee19662e7b8459890126cf70c010ef88208413e12a7b8638827c264f70b4d0506489ee2e361fba9e3dc300477da256315c08591c1a8e171b06cd82b6c133636e09bddc936c2d1127bb860a8250a77770c9d11c482a4a67770801064e87dac11d60ceb057585bac196616b304d9836cc2f6608b30f3987bcc18160d8b04a587eac13d6081b0b398202c3c160bcb0b9585fac175608f30aec82764458209a91ead8ae6c100217f105498eb6c43b62a3b0f008302412120a5314c68ed6c5c552a3b84008327415260a531d2c8be9413da0ad30676830543fca168517698f76c2d3a0a3d0f4c87a843dea3a1a9eedc32742cba22fd043e87ef43dea3d4a98edcbb6c100121db8400822dc5db709d10f688270471853adb8bf8822742c52298d1c6d822dc608224db86648274271b708010bf882a4c5f4a1e0106048b8ac14a63b5b86b485bb47b15)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8310618828c43f120849062487cdc2d6e1f81062087a245072089d0fb68207480c209ad0bcb501862f2e67a129008355adf430a9d14a69de86194616a3101159e86192a63a104f8976848d4236d70b72824943ead63a1864a82d5415aa5820aed0c2a7415b616db0b8d8226c170e164704c383734127a15dd0b3e824b2a343081b1083586861b7a09f4a0d0c2a4c10363595050a8294a9d4316e906a25da8643aa0c94ab50c32cc3de61688a350d48041aae6e21399098a84136e0c6d0bcb58a86192a0a9d0692824942c4a1e570fab8335c190a16e906a2833ec15f616fb0b8d8226c15360dbb0b2382aec2eb60c7b0b1c87e64133215dd065c87ee410f20d8305285cc86192a1797229082b54190a09f10f2b83494144a09b716318335a8a4358211b6b827c41a4a09250b6d8795c3eae089b0b7482bec1a896e21a1e09cf04b8427020ab10c2734156a0a36a310c7a1c130e171b044d82c9c2c4e52219ed09888611260c93055189d7ab8430c950bcb8893c190a4fc12c10820dc195a36d6ac10c32543daa165527405c086192a395f041b9df046f321e57064293f06609e1796bbe0c3254440e17971b6b87b5415aa322eb5e0c35cc97830a290f685cf062e5a395f0b56820da87836b41041b947042e5a70c10f5582eac19660db30fd582bac4af217970536826daa38348c10456826dc2f2e224f064a82a74190a0be1170689a7c15b615db14a687cf42e360d9b1ffa8591c164e0d27069c857747b42177d0449593063c6e0b4d04ed829d43d363ea2a460ca0e4e18317f105498227419da0aed1902832cc1ae61f6b0f6882b0c145208331ad185a22d6831f2d3ca08227411da0ced05768c81419660a7306b98272c13a215f5059a83642f2831eab06d582eac196609b306d987eac17960aeb12e0579063e7a2bf4b720c2a4c66f2089cbb20c7dac15d60cb306d9833b4b4830aed3520c2eac7e094a41bbc0826dc1a4a09250b128795c3eae0cd720208b83415b616db04ed85c6c11361e9b0afd8591c15f609c73c40501062fb21fd904e28e8fc1a894f818b8d833eaef033b3f0f2b87894144a1f57066b916045c1a55810bf08ae042c8e1e470b8d8226c19f61dfb28c0556062cb659810f2d5160615b616db2cc0c5c6c113615fb057d94606178a091305a2506062cc208e11706899f4106d4e818fa68a3fc1aae52010b308b83415b616db04ed85c6c11361e9b0afd8591c15f61ebb04e39b404ae02788114538b2faf1031f4304db83494124a16250f2b87d5c19ae282106a2877a4138a1f990b8155c06153a32231417826dc3cae09250b1289a7c1a721f57066b877a43f3215dcb680d1804136e33050b6187dac196608b30fe58f01c480a0cad0f2b820dc50423fcf0b1a82ad4146e1e912b00c5834481d6601855a8c9ea8c0364010f2b9400464462e0d3900c5984a40316c33100c20042fe21f6b0b75832cc2f6608b30f7989d62c8033b590b30823845c1a0837056d8a284514d50019ee68591c3c8e171b044d82b6c19f61dfb1706859842fb21fd904e28351419ae1f5705b285b0c2fe21f6b057585bac19660db30bd987bcc119608f30fca827443fca38ff854885a2251ff16931917820dc487e263f051b88efc50be34cf04db8795c7b9a16470f238251c2e36089b054d82b6c3f76097b05dd87c9c5c1a16610bec87f642d8616eb0bd9823cc3da209d10b2885c443c6e1e790fdc82e0c197208d319dfc5d0c2c0923bf965f826dc1a4a09250b128795c3eae0cd70b748351419f60afb0b8d8226c2bf616db04e285f645c192cbf9d9f8795c3c4a1f570f5182d1415f6089b0f2d85b6c2fc22e0c9d9fcf7342c8e1e470b8d8226c15b60cfb0efd8b8342fb21fd904e28351419ae0c250fab498fe547e16c29d1fca35419f52a3f840087dac5a3e0cb30bb0825845a21243f9b0f880fc3cae08e11a47480fe153a2a9f142f826dc61be22ad16ee858e4735e089b0ba38b6bc4ebe15dd044987df4144e27b506964bb7e100208eb067585bac2d6609b30bd985b2c179608f30afa827441b820cb4986fc27a456be171b05138224c4ebf0a9d16ee8b6d256bf0a9d05c38591c2bba1f63069685dd43c6d395f840085b0c3ed60ceb0b75832cc136617b3045982f2c11e615f504fa87b4413a20dc105508360250bf080106568d27c158622070f55832cc1166239f19cfc5d8458c9239f840087eac780e0dab05d5826cc1b660bcb0fb9827d47f820aa10f6849a7e5c1a2c81059c4aa7e146e2b1f04db832b4593f16c31a4fc7dac15d60cb306d982eac780d209f864e82a4c2cba3bbb0fd5820cc77292b1f99118b8342cc23d1f8b618b47e100217f10fb585bac196617b3045987bcc11e633f69b0fca0bc3cae30ef1cf7826dc64462e0d119789abc2e360dbb0afd8591c735e089b05ad821ec15f60a5106a287ee43eae0cb906128335c133209c49cf7c24942c4a1f57066b85ba41a8a0cfb0b7d85c6c15360dbb0afd85d6c18f609c505288266419721fb89877c2a7454de09b70492858943eae0cd70b748351419f61efb0b8d87a6c2bf616470fa382714178a177d0aee8360c176a0ba3045e4a9be153a3223170688cbc4d5e171b0afd8591c735e089b057d85d1c1a8a1f5706128335c138a0bc50bbe857745b5f0d8305da82a8c117939af854e82aec2c4e16391f57c324c1126177d181a49abe153a1693065d833ec144e163906a28324c1126177d0fab8228c154615dd06128251c19ae0a9b0bb187c9c11a5232f854e85ba43bb209e90fab8309419ae09c50afd877ec2e36089b05138791c774608929917ccd3c146e0ab513678ff3c3cae2cf71417c34943c4a328f04db4ff3e153a0be1170682b6c2db609db0b8d8226c3d36164704c387aec120e0bcd059c834e4101a1f3d0fbe857724d9f24cf1a678795c50420be10b238b8845c1934cf8bac8b3da499f318f04db8ae04160616470f2b85c6c3c4a1e870fab87a8c1799334f9c278993c631e09b715c082c0c2c8e1e570b8d8789419f61f570f5182d124c9f) (ReplayFast.packedGroup 6 0x89305518f68447ea15dd0b938252412ea089b05b885e1c1659604984df857fc1606082eafc4c300417b217993bc4c7d142d621740b3c4c2a7415ba16dd044b95622d7130bcb0afa52e263fe21ddb049d82ca4129143898ff8832543bb615fb04a4834543f8955898f9b9ba42cb130c9d066182af42d855989947e87daad3130a91047282ee2e3130a93044e827b446f141898549820cc14395e8984d985dcadd1308010bf8899443f560cb306b983534bbe209d1060883324c511528992da87c4ac5136c892144cf454613a20b90bdb5b2262fe21efd132887eac10d60c6b0b35832cc2d6609b30bd9835cc2ed615f305d99ec242d116f098b038241c2e361e9b05938249ca4417b0986a682a4c6dee5df13984cf6d41aa209430f4987d346ba95d09860087fc4192a0ca9297887ff44bf60bbf050b8217c2bbe0dbf054787afc18be0c8f0feb899443f560c6b0b35832cc136617b30539835cc16961f2b0af98286c17660b7706d291fc43c4a0a250ef785c7c8b222c6306a68ad646dee09d11f1b87cc46fda09f104d0821c42e8209490fa0835241b2147f18bf89b7c4fc6253f10fca830a4bbe153f1854985b4c1a9a36f716a5577c61a9a1ed0b6f8c2bb43dda0d4d108b557c63e260b2d22f8c9ed4144d79f18b8e878a2b3e31e4305a85a7c619923400a4f8c7bcc13e60cb30b59835cc3d561f6b0b5587b44113a56f1bf308330acde34bc1044e51bc619867af186a88250ab5e31f950b69857b295e30c9504d2882b2a5e344f106e7828bc159e1fcf06b38595c2bee1ecf04a6901c289e30c9537b88793c15be1dff0b7b82efc3d4a308d05fe8f4542ffd6f71840085fc41a9a4b71064082a0410220a1710eb8c4f296e36d710b3b823dc1b6e097705cb901c416ed6d71864a87a94e2e208570b6b85cdc3fae308d05fe8f4543d6d7171bb3887aa41a1e0c4f06478c23417fa3d1506a75d9c64582707105d282c3c1b3e175f042f8c23417fa313d064d87b7c3f560a9b22c88958419661f270b7782d2c7b42278d06128d2343c3d7071bfd88223c151e40718b7e982c2ff630801184682c6c2e360a273c588577c1b7e0c5f23588f4543f7e3ac104fe82bf43fc608ad0fd5821ac18d6166b065985acc136617b306b982d2c3e56176b050d82ecc3da209d12b588b0dc3ca229ed06c055ac67a2e1691108b51ac6b9626ab11e8a87efad5630a931d6087eace7c22ad50659820cc7b695cb18bf88f4543f7e3ac10fd59cf8419666bc0bc58c2ff42dfa60b10bcf824fc5e2a08beb058c20042fe20a9312b28c4f43f56086b0635859ac196616b304d985ecc1ae61f2b0f5587dac2ed615f305d982744826208090514879441aa2089d06c087cb453da15ed066187a4c12854131951c85fc2fc631dfd0f7e87ff4177e0a17064787f5c7a2d4631854e85a4c3dba09dd0f6185f0c3f860c23054b832dc2d6e164f066f82cfc15fe5cd125e89e0c69fa217bf0ffe82ff42c5e1fff0f898289c2e360b1b184687bda9fa30cf50f7b9fa44417217fd058d88e343ffd6bd185a696d4297a30ca906a687bdc2e0a59d1067a882e4fd220b1b0b8d8289c3e261fff06928d23ab3a317bf2768858bc611a0b1b0b8d8289c3e261fff06568e57a9da30c951a47834943c4a1fff050f87c4c2c4e089b057d948042f5e16e50f9882d12b9a30c95064e8209496a21fff06a687bdc154a1ea5050f858bc160a17fd12148923c7be222470f79857cc196609b30505831ac47aa15d8ada8c29d4d6a30ab50bfa52d46192a0da50f7b54d465a1e16c2b1a8c313418863db4bea8cdfb4e4215d518b4987d4c3e2e089722a855546169a0a750606515462e6e3437063f56546192a7051054e5254618020a9d05139df84124d415186d287a943c5d5e51860087fc4192a1e11068882d9c15ce1767064285ba42dca3974b928c3254153a1ed5056a8dfb43bb617db0b8d82a6c19760a2704a382ce41a7208932f208324ae0a347910f6a8dfb43bb617db041d85c6c15360d9b05138251cb0214791a0888f684d8227a11054e82b6c144e7211064985f6c107616a3065182a6c1b360947101151646193628113608566467b424b10b4c8c26fc17c2082eb8c8c585c17c20b66b0c8c795c17c20836bf48c58bc17c217beb748c2a742d260c83054185a0c3d061f5304ae85d7447ae0c7eb948c3004153a68112b8885b3cf122171b058d8591cd62209270f4d91f82f1230c01065d8289c16720c933588857a4128a0d470af88366c2ce2099b0ba055c466fda23f50eed85a8c2e362574b588d7f8415394b118b498224c19260b6306518234afa2336e31e8a9844415b615db14a685c6c1b360b2706938f68411260b630fb18f052c2232ba3060050446164e1f27065385c6c15360d9b056d8326c10767210bd08c5c6c3bb6164735f09c84618021ff10ef882fc4166209311bfc5b046153a0b1b04cd85c6c1b360a2706a396046ef420c92b408c2a7415b615db0b8d8366c2c8e0d272ff0c224c19261f6317515df862e361e9b0b2391f863d760b391db0834e2d7c315db06cd9be82e7c31fab0635832cc13661eab0af98a952dbc30c9d055e8d592ebc30b250fca55786193a1fdd04dc5178612be66010b2f567862e620d3114625278611ca0a910f5c5478617b61fdb044d87a6c12f617bb159e53b8615b609db0b8d87a6c16361ebb183c56b862f6e0a6d0f1752b8610ce0a6d04cb54b86172e0a6d0f5b50b861aa21e28be70de3842fe15ce18fd5831ac196609b30f558f6d414366e40bc70c7f2410522d7d0f6852386138209d0b870c21b42f6d50e184368319ac1c357612070c5b0cfec31f6b0575832cc1b661eed352055d8615261e931f2a85b0af6c317f1064e82a4c19d60aeb126a826cc1b660ad30bf582eac1026089d04b1828a42c861fbd0efc56586135a0b76b4b0ca0e4dc814961913d879eae2c30c6d0fd682ddac2c317ad06d682ddafcc317f10549820cc14520a1cbb30c5a4c2bf60b27130882f12f4c33aa10f935698618021ff104a0835043fa2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f2d30bc82894e2f370d91e3985a7ac2f30c951d4987b542caa37ed0eed82f6c2fb6171b044d82a6c144e1dfb0fbd901e4a0f20cb305f98212c16d6171d1d9e991e45a3e0ac2b23cc250c57a60d510f148d58c136231930b4f541e61ae60a0b1523501e611660ab3065985acc1ae60a0b0fb585dacbbe209d9056182be412854bb998b38f1eae7737239395c820941a4a1e25051285ffc2dee0c1f0b4f966e42cc24e3929ec566e6f57217ad16318a0e4113a5eb91820883f413e55eb98ff8835247c6e1f312b5ccdfb41292087104f85eae62fe22839044e828a4eb5172b98b7b934e4e67162b9840085fc43bd60beb0bf587fac196616b304d9836cc11660b6b0f2587d2c1b560ceb048582274158615d91e61827629e7317f10bb9836acce73089d239cc28a4bbe17b398f0582f2c2bb26d3904ec5cce6e35208130bff8f5342f5a250b20ec5b4e66a0e0800a69cc5984a2720c6d0bff8304c3bd60cb304598c41c10da0bbea89ccb9ec19661deb040985ffccdb22e16a71cd98e4102617ad0bff598e63bd60cb304598c41c175a0bbea51ccc21441c172398b969bf64104a3d4d064a8304c2dee1deb0bf587c94196609b30b4f8212c16d60ceb05619ff643fca356304a15ff66437a17e504a15bf66e9b253d936ec85bdc192a169325ec85ffcf5b22562a5ecc304c7cf61deaa9ecc34943c4a17ff0b7b96544183d6dd9bf6c907642ffe0c130ef585fac196609b305b585dcc19d65df13d7882b0a83b356d90b7b5fb66192a169319d985ffc8db216f6ab6ccea4ccdb33e371bf651b6675267ad98f6a8dfb43bb6083b0b8d8366c144e0ca73e6cc324c11260b63160a88fd2e9b316610b7b963642ffe0d251285563667c6e37ed12859c3663c4a0a251bde8307a81b30c95051785bdc3d4a635905f08c234177e099b06cd8351c4d5a17ff1ee694d662f5a3d14b1acdf4642e5a7e5934ac8dfb42fb60a9b04a38f734504217ff065682efad2b341590bff832b4177e61599b718a08282b336e31ee65f966d1324e59170b85ffa9cb31ff1064a832b4115a0bbf1af18db8c15b616db04ed85c6c11361e9b058d8776c14761ebb04838bf743ede5e99052a83554190a0baf30cc87dac19d616eb0659826cc2f661ef30bf5823cc18261625049285a7c183e1e710f989566460820d490548825242da2165132e492e22ab331ff10be483544129216d10b8887a4417920bed053f586667b020a7f330082dfabd330c010bf882ce41a7216690b0c9c064183e09250609877ac17d60cb30b598212c15e61f8b0fc283114152a17490b18833143e8237b90b4f5a266192a0ad51bf69c9443bb617db109a85ffc2e360a9b05d7832ec19360947059c834e42cd27019060f82d94124a272106095f466192a47e9230c82b546fda1ddb0bed884d42e360a9b05d7832ec19360947059c834e42cd27019060f82d94cc3267e90bff59866124a3720a30cdc6a49fd17a19856d8a284a4316a199b718f454c2225219854e82b6c13b615db14a685c6c3d360d9b059387aec1a4e3da1059c834e4bc820892b80cc300476c20a9cb00cd654475260c1f06128c68c2d3d4fe9840985ffc2f5a2e16b3f4c5eb4e4a147e98bf8933a49dd245e91bf685f6c153609471ee685ffc102617eb04d985dcc1b5666f0b2f4c28a4113945e9acf48aab42ffd59e99ee68591c128e0d470b8d82a6c1b360adb0bed8266c9cd14ee9b9748204c2ffe3dcd04a382a6c2fb637ed0bd68db8ae5d31deb0659822ccdf520bbf141082eb4590d4ce9b1b485ffc10261deb0bf5832cc13660aab06d589e82e1d30c010ff88a08410da164704a38351c2e360a9b06cd82b6c2fb6099b1bf69ada612921df105f887ec44dc16369864a82c0c7b9a0bbf0b238791c128e0d470b8d8226c15360d9b056d834ec2fb6099b1bf69e1a414aa7a6937d4939a62f5a72112fd48ea4cff520c1ebd34c30043fe208b30f59832cc13661eab0af9822746082081d06a482dfc1292376306368db82f0d368690bd69c842d0d30c1f27d49bea42f5a3a932fd49fea6184a169eafd4cbe6c18016fa999cf820029f5317f1045987acc196609b30bc5857cc60820ac90fa48291418da166905f885cc453016da9858a8234a9b532839044e5d6a648525df0aad4c7aac1b560cb304d987b2c17960c7504fa5c6a67fa217eaa8d4c36643ff161a98ef685f3283530a9d0b4987d0c127a08a30441825f43cfa283d0efd85fec11360d9b0b938211c11a642a9848e82cb2f9530c95054e85a4c3e861ddb05ed85f6c1076171b044d82a6c1b3616c70513877ec3ef60ca71ed085c4c3d46093d045187a14110608d304be82c541b894b29864a82294da515329a0c482b0ac6531e570581826dafa530d97058182d9ada530d1505b88c64aea5369c90ff8554a613d21ee919b0514a62ffa16d8bc94c790c5f4959299e8a8b774de125128b894c2d34d6a15129860087fc4cc02080d1b1e87ad4136a094913af85d043c3a0d712af89a8a611465e48a514df0a42d257229854e85a4c2f861fc30f895f0a62c0e09070b8d87a6c164e09271ed08224c19260b631a1a5a0a653424188a414c30043fe21fd1051895882805333bb10135ff262fe20a932de482274440e0a3305648eb047ca21f94ade4c2a4c3d560dab05d5832cc13660db30fd585fac15d63ac10b0982f4c158565c98f0e82dfa8b930d390fcc85e646fc969c98eed857ec517971c9855187ad4179961c9864a82a7419c634dd2d6487c4c11260aa30b6a857743f320d38ad64c30043fe20c95054e8289c2c4e171b044d8776c2ef615fb057d8252416e2283d05e285e643f321e850ba0857743d4649510b58820641aaa1f44a7a4d292443ba17f925c459d2615260a53040d8286c196609b30fb5831ac7b3163498466834b286931ff1064a82c6c3e360c9b0b4d85c6c11360a9b0f4d8289c3bf617db047d8224c12921e850f2a8de52bc930a9d055189d7c2bba09751ef6820341b3608cd0423858b294931ff1054e8338c7eba21dd0b8d8289c3e26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x516523ea820941b4a22c10b3b9cd928fab65150f569a154fbaa166d0fc782d7c2c7e0aff2f0a5f756cbaa0ba5058782e7c1abe0cdf2572597563fe20c95054e85a4ce6ca1e2505129a3541ada0b6d0427878fc19fe1eff0ff78327c19c61e71049682e1c2f0e08470b8d8226c1b360adb05138791c2ff623390f6a859542e266b110fe285a8c6d2568d5860082a743e86755505a0821a414d2170f05278253c16ba0cdd05078783cc0aa0ce30f3885f142bf61dfb0b8d8226c2d8e0a270b938220cb32175558ff8832542d2666552c8a859943cca1eef048f9031419c61e710afd85c6c15b60a27119c87b5443196655854e85a4c3dba17c30fe182d4c3d2e1f5d050f87a7cc0aa6ac50f3888ce413b615db0f4d8366c138e0d271ebd5a15619ee1e7705db87bdcb22960558ff8832542d266d950b36835b416da171704278357c19fe1eff39b282894193e0ce30f38824b4170e53150bc35b656153a16932b4a827742f861fc304118308c16a61e97066f82bfcd58a73650f1282894143e1e9f0f3893b12ad2b0c01054e9225410d20a6904b382c3c2e1e1f8f05279cd943c4a0a2505078783c19c61e710be2877ec11360bdb1bf689ef2912b1ff1064a85a4cbc2a0ba50b328799417ce0b5f0faf9cd94144a091f0671879c4818a15fb0efd94c562e36089b056d8289c3e361e47105c8ae047e2a1df0b28ac7b5c1a6e5a6139b256456bc2a0b9f0b1f834fce6ca1e250512916141aed5e15b5b288b0495ca41e4bb0ac33d440620c010ff883254efca32870f08834443dce0ae70671879c4c88a27bd0f5194804162a0b55056a940942ece0a270b1385c6c113615fb043d87f143f7216190b3487b62efcb0c95054e8225c12ba175d054f8207c3d461f310671879c4ea8a6ac50f72827c454fa0adb0aed859a42e360d9b0f6c857ec1a4e161928f2c5c4c3caa1fc4a0f2c5fc42d861f6b057585bac19660db30bd987bcc175608f3339c85a2295cb1de70baf9c392a5cb78e5105c965445702164704a385c6c15360adb0bed913966fda5fa8bc72c266c49da4590b472c9e345b8e0b4ab872cca1c10be576513c682d2c3e960cb304d9822ccf67157658f12828942dde69850f0f56d96d05229c0b5b2c8b042cee6364b9b2cde64b2ca089cb1b2cde64113a16c30bf887dac2dd60cb30bd987bcc11e67965a39c85a22b2cb0a931d4399d24860a3204a8b2c5fc4101216090f0483524b60a08250f1282894b4c21ead312297f1414ee0c7705db82bdc3cee1ef706bb833dc18ce6464a632c591c164e2b8119305919618021ff1064a82a7419c61ea3371292c94dd4a6da50b8d8776c12761f3b050382e1cea5260a504a482e041a2a0b71381282cb416521f7d047a8234412b16da58ff88325419f60a270b8987c4c3caa17550b6a9f2a4ed421f4504a4859a4507a16190f6c5ba9618021ff1064a85ac4c14a171b051385c4c3e261e550baa85b547b427ca93b5085c9c3e4e0949044d82a6c16e2283d069d8326c2e8217a10594820749b5160a5860087fc4192a0b1b0eed824ecea52174104a4835c42f420d15381282ca2964b0c010ff8832543daa0b550b898289c2c4e171b044d82c6c3bb60b873a9482bec1292161905b8834a43db20b2d0b3483184ef116e25860087fc4192a502505138589c2e36089b058d8776c170e16473a9482bec12922b810b0c8345416e21ed90b349c094165a4f4906ba82d54ef1170258f0e87ddaa04b0c950b8987c4c3e66353cafe2c7fc42d267dc504b6835b416da0c9f0ff78338c3ce2092d0f5187cc4170e2d0706e65f716153a16933e6287b7413ba17c30fe18208c18460b530f4b8287c3d3e6ac53f62587162db641c5844d8261afd8b57450f3885efc9d8b1f3104f882b6c5922171b06ba82e1c1a596ac5864a87b546fda24550b8958b1679da3c872ca85f3163fe2169338c297d1414ca16650f328247cf18b1eef0f5187cc4168a0cfb0b8d857ec818b0ce30f3882f12be8b4b452ba2991143ba63d06aba2c327413da16c3126a98a142d3a6484a5a2c2a7415ba089704ae85d74153e081f0f5187cc4ea8b1ff1064a87d0c19c61e711ba9827c415b609db0aed85c6c3d360d9b0eed85dec2bf6438904e38349c129216190f8992ca43db208830baa8e9f2c48b0a0b0f05832cc1366081b06d5833aca88b7189056159116a4020c010ff8832542d2645853ac2878441a221ee7057385d9c19c61ea313de85b943daa0ad50b898289c2c4e171b044d82c9c10f608d3053c82e0c2d862d1f0f0b5d616650e1def34c285c7a8b0b0c17058f857bcd30b1e711ba989ef2e30b0c010ff882a743f520a6904b385c3c3c1e0a0f0f5187cc42e8a0cfb057d9aa162e36089b0eed85b6cad7162858bf89dc1414860ac30b7585ecc199208f304e85921610020c9d0b6187dac19d60cb304d987b2c3c160bcb0afa827d4147a3dd5063a5dc16193a209f0b2e82b0c61c21faaad82c2a4c6f32089d04f694684ce9243058659820cc73815d05864e82a4c10ba0c5d0f618270c1b860bc304298314c2d2e08b7055b8793c15be173f0b7f877fc3d3a0b9d04c982e4c81b2175939dc8be14840a3c1d0bff85eb42ded4205a77c95014104a7405160e85ffae80b1de31ea655016ddf217ff297c9a0142ded580590f885fc2d00b1f4d3f7c8dfb42fb60a9b04a38ae04177e5ef90b4f927e4608243f9065985bcc10960b6b15de82a54677617e5193150fe610020d73050587dac13a215d904ec8e68c158609c10b488b1cc128549f98f79857cc196609b30f59941e2fdf3250b1d4957be619c67ca8b77cc349467654ef98bf88202481f26af90bff83494c5720c12b57cc778c7a9a7cf9297cc2894e2f216f6a17cc2b6c13e17cf98b7b93ce413661eb33d9c82efc5702094706a382a6c1b3617db04cd8dfb441723a92a07cdbde42ded7f79854a8ceec2d856f79a1bc85ffc1a4a0c130ef585fac3fd60cb304d9836cc1166177304858a91a86f30c9506d2915e44a160a25386c85a7c19e23752a2bccf21c177e) (ReplayFast.packedGroup 6 0xcb30b59826cc2f661ecb0b398782c179608f32ef8827443ca20d9106e0827043dea1ed9043e831d2d63b17f11dac8fbc42d12791d0fa697472fa3b0a43056157476e43a3b3cb68ec2c6c10b617410b3882982ca3b0a430431858caf23b0c9d0b8e9c874ce92161512159787415860a4325f657876193a1f6b06758b8ac196609b305218246c3c1616330fde82762e43b7c1d05495487694527128b10ec32541b4a3cecbe0ec5b4cfef22282b60ed28a410194c1d8bae8f75c18fd541d854e8db8c57023d15308882b6c13b615db14a685c6c3d360d9b05938241c1a4e3da104068224c2e7a2db4bdf6c8c542e4d5bed86008a4043fe14bed8b2e8caac42e21faab1f6c300416360b870ba0859c41a594ded8456827daebdb09b50658820342f9a09cd045187f34bc9149ed854987a4c561551ed8bfb87d34699e288ebf76c325416aa37ed06a293e043bb556ed86a4994d4104a1695069287894144a58ecb976c32542caa0b55252091a82f9db0c950b2a8dfb417b617db044d82a6c3bf61f7b1f91563b6a4024f0d2bb6911b4fcda29fb053b8247c3d3e1ee7057787a8cc0e9576d860087fc4192a094106a087f44186208490f9b85adc3f020c4104db87d5c1aae16e50f5182d1419f60afb0b8d8226c3cb616db0b138b83498ca17e0bf36c7fc42d26446d2d36829942cca1e6504ef9e3143ced5a6d860087fc4153a786d0fea8305c197e15ef06bb87a8c3e6259b50f439aa14130d446daa9a82edaf0db0c95341687bdc15ee0c6704fb87edc18ee1ea30b728338cef594fad85c19dcd2ef5b0c010ff883254153a4b352e9a9dab43daa0ad50b898289c2c4e171b044d82c6c3bb61647057d8252412526c2d21c487d142d621eed0ba085ddc18b21e59065c857741b060878bb56c30043fe20c95054e9a4b4ee5a171b067d8289c2e261f130f2a85b543e663da13e549da845b9a1f2704a48a0f41536097d064d857743fd21e3d0fa2821e42d620cb9062c85d02ee5b0c010ff88325416361ddb0b2382c9cea5209491ed08345416e26c2d0b898589c11360afb0fa285ac42e8217a1381292e22d25b0c010ff89e3948e6a0a270b138249c2e36089b0f4d8776c2c8e0afb04838252457021f77361687d142d621eed0ba085ddc3cea7128b616c3004153a1fe90bf4857742e8209710f2c90e22d05b0c95054e85a4cfb9a17c30fe18308c3d2e0d5d0fae87ffc143e17af356285b943e620b453b4682bec2e36089b0b6d91232fb9b0c952ea690d34e69a161f0fd782ffc1b4616e523a682e8c3e621ff1054e85a4c3ce25acd04f882b6c2e361ddb05c38591c164e62f53a7a56b3618020c95054e82b546fda1ddb05ed85f6c3fb6171b044d82a6c3d360adb0fdd877ec193609470bdd857c42bba09e305e287f143c8a0da1052c85d0419721fc10fdc51d363fe20c950b4983454162a3e3cb9a6c7a8c1146081f3cba50d361b2e1ea30573575361802564d044b85e0410820d97057387cc419c62b0d37268249c3d36095b3b0a879c42fc215f0b726c32542e261ed513de559363fe20c95054e9093419c6161f0fd782ffc2dca1f31390650936192a704d06978207c2c3e2b0d356291234a2ea171b30da8289c2daa1712b826c7fc4192a0a9d0b4996a3415061e8304ae85d7417fe0daf356287cc42dca768d0b8d8776c891a09490b6d8576c1a2a0871044d8366c87120afb0693858643e8a17130b3485fa42daa1ed921ba8282c2ede0cb304f68d652ed1b1f43056d85b1c144e5af518bd56a36192a628d0fd785b943e625ff4b146c3254d58a2b0d224685c6c144e17130baa879c4b1e9448d860087fc4192a0b1b0eed857ecbf520949068a821c43f8a367b31ba53c3618021ff1064a82a742d26096d05b685c5c166e084f0f1f833fc3dfe15ff067b87fbc193e09af0f5185b943e620dcd0f438261c1b0e171b044d8366c163615fb0b238589c13f61f450ff485fa42bba17410471829c43cb251e4b906d1034129237ed04389d5d413e2171b0b6d8591c11360afb300651036153a1ddb0bed85c6c15360cfb04a3980363e8a1fe904f185772bfeb0c01064a82a74f3ea16551bf68776c17b617db0b8d8226c15360cfb0efd8326c128e1f450ff485fa42bba17410538879643f8979f58f3883004153a09f1056d85b6c2e36089b058d8591c87120afb0fa287fa42fd215dd0f2c85d02b5eb1ff104f882fc410e23101105c58bd6153a16930b2382c9c2bba16e304695d3d6871209490aee8234c3efa42a8ac7ac3004192a2b0d3562877c46cf64b750b8d8289c2e261e550b6a8f684ed421f270fe282a6c1b422602a5bac30041636752931bac36842e814375860082c6c3cf61741062c82012eaeb0adb067d827c43d8a0b44bcbad05d4a2ea37ed0bed89dec7c6d5175918b899f48b6941758ff88325419c61e711ba99d1d412920d151e519c9d42e36177b0f429d982e4eb0c95056d85b1c144e367b20d4951d42eaa0892ba3adf2a47c6d547586008325483520d1521a48224c2e8216d506d0881f2c0eb1ff1064a82cbc15de16e50f9890ed42e360adb067d82d14130a1f7b054d85f6c129237ed153d50ed63fe21ddb0bbd825246fda098506388f4f4168945b59d0b891d478f559b5860082a74146a15ef0f9882f32c36b1ff1064a8ac34d58a4cb505138789c2e360a9b0eed85dec2bf60b270603825247b420d15043882754178a16e50f42532d63fe20c950f8985c4cf9521e550baa8f684129276a10f93821c4153609f105e287dec3e621e84bb9ac5a4c7b4233d5046951cd62e261f131ed09e98457014b3586dd85eec2e361e9b05138229c4a195d358fdd821ec2e36089b19ad554d6e30a0b4eb29ac7d342d8617f10564827b43dda4028b89ac2004bc6a0c9cb09ac2004193a76352f1ac26a41b5220310f6c5d8d615267fd511609d0d41b261f930f6f83494d1c9723584288919aa46b1ddb0bed85c6c15360adb064d882e42be174358bf88fbc42d860aeb0b75836cc2f660bab04798227449b679650bf85ff56192a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb057585bac49aa16b306d985ecc2ce60bab0479997a4ae8568238bf882024199209ed2c6196f0cff870d730fb9823cc19660db30bd98206c175616eb2a2256f0e10020a9325e1c5b4413a217212d619570c15860aeb126a836cc2fa62290aae1d67c47a0d65c3865d87aec2e361e9b058d8776c13b644e4a8e1c5a0c3d064c1ca0e1c3004153a0b1b0b238231c2e8215dd141082dd410b208fcad61c5b0c193a1f6b0475833ac196616b304d99fd0c18161eeb0bf590684102616990b4e85c8ab1871e7304b9832cc2d661eab0fb58306ca8897f43840085b4413a2172105a85dd0e158248e0aba1d2d0c10016743861285a128e871f6b0575832cc1b666a40a5a1c5b44c7fa1ed0a9a1c33043d8209d0a1a1cd7041966081b06769950c15d60db32d205950ed2c20ac2a2a1c2b6ceffa7a18aca1c32542d261fb90f3c8275419720b831fea5f90e3eea1740af21c22b4c4856e43a0ac9e8643be20bf1060087fc418e216711e8a8bd8a94873d1530885c90e120e30853e215890e1a4a5cdca121c33f4ba117c43acf082fc2b8870c712df65b10e154639b4a621c3004153a0a0d0606826d43d6a16750f3a8b28290870a933e819ac0c14a5604386008581c120e171b0f4d82c6c13b61df105f887e844dc17b83860082a743f52086906c787a3c3c72204d33005f60e7ff2168caec1c2a4c3d564a8305d55d60e3fe216930532879943e5e4ea10f775a60e152608b30f59832cc13661f6b050d9dc0abd0766830af682274115616b304d559a0e5ef63204a341c3054142a31e517bd8be9295070cb306d98206c15d62c94a141c2f7ccc021fdeae41c35ac3ed608030b615d20e15261ef30ef9832cc2f661f6b0f0d9dc0a91071f790b685c20e1aa216d0a841c2a4c3d560bab0659836cc10360aeb3b81d340c14a557038f218330ace070c01058d8216c46795b038ae98234ad60717f11d6082bf413fa49fd3abe9cf82fa0717f10549827b4762d4d0384828790c1585550386828d192ca070801064e8775417aa16f4b481cea1ca34149038b768d152e20717ed0ae95440e18020c0d0506835d463b95e039026828e2dc071eb519b05380e75821612bb01c5c1493e156038bac82c144ca2595cbd01c29d4a4395a0385829000ad4070801046085b042e1952038bed884d41536094714105700e620e6002b601d3b8487ba6b3d065d89b04e421440396438f732f0070c1535fe5600e2fe23a4d1202828a46f7550038fd6897b2c007094d2001c7ff4f2b97ffd869c9c06416716ffdb9289a8629ffb6fa92ef85dff62e3616471ee659ff62fe247fdb7d48936af7fb6fa9151f8bb7ad7fb0d510afc52ff61802241d317e88382c7fb08c106c850ff6100217f1064e82a0410220c110b2e8fb5c2da145fd8b7c87852f3fb1631047483112d3fb16850622527f6193a0a930b2e831ac13660a1b04f69ff2414a54efda4f885a22edfb08010f79857cc196609b30fd9831ac75820d01044083382c5fb1e7104ed87a6c3d760d39059c85e643f327bbd0ba0513f6152249e1172882742d1fb17f106b987aaccde150fd8bf887eac18d60cb304d9835cc169615f32ef887e5418521688bdbec20042fe20811064b827447dae3ac0b1bec22fc17fa15debebec5fc42dda1eed1ddd9d5f6183a1688aabec35341952278d2cae8f9ec1695697d9410892846139717d854e87d0c3bb60bdb0bed85c6c11360a9b065d85b1c3bf61f7b04a3828e43d0a2821059e837142cfa1702a13edacf4d17a085f04a693af42c3217990fcc8266410de090537de859dc6fda0ca934de85bbccf7a43bd0f6f5bef618020a9d05938e0543e4d67bd9ed0831b4c7797bbd860082a7417d21e210aee8f8842de163bd900898f72877b0cad05fe824944f1a0b4b0fa5832cc1366623d0bf58788c3c2569bd860093b8487ba0cbb0b8d82c6c2e8216770598972f29d7b0d39065d87aec2e361e9b058d8276cb17a0ca90b829b2f42cee1e710f9885bc2b97b1e710b785b2f62dde16772fd4831b43dbe092505fe8f71ab17b37ed0b3b5a2f62cee37ed06a685c14ae7a0b1b0b8d832ec87ba16ef06549d4f2ae7b473d251c87aea8e7b30790b77832a4d8796b3d860082a743bb617db0b8d82a6c19760c9b04a3917241671753d854e9b0f416360c9b04cd85c6c15360d9b065d8289c3e4e0d471c46834e410de16190fcc857743bba623d065982d2c4f1a09250f6f829b46221623d864e87eac58c236210b2e5b0f6193a53dd0f6f824944f1a0b4b0ba58232c196616b306d987eac3f160aeb1d6082b0c175a5fa904ed87a6c3d760b391c46859a410de1f850b218c482a7bb0a6d31eecb18cbf5143dd854e82ce41a7230790ef487e64694155dd840083254110a0c85043785cbc13a25df10448825441b0141dd8b12830942cee1edf0b7782f8414da5950b36ec26b445825adcbd6edc58413ed5adda4609dd746b820cb304f58206c99ba16ad2cb05737615262a873aae53376193a0a930b61823ac19d60aeb0b59826cc1b661eeb05e585fac175615f504fa822748eba3c06bbaec7ab413ed575d843687efacebb0bad2cb051d76124a535d052985f4c1026083d0b9154d7615261e930569832744d5a16250bde8258aeabb0a9311038d704b7923846bcaec5d64b2bb17f10549984d42e5a625d054482e943bce1ed7048782c3c1abe175f066f8364c3f2616773472820941a4a57650f6f58976e26a22c12b769ac741a4a3d1f31ce5d1763dc608d2aa2ecdd842df5645d856d85b6c2e36089b0bbd82bec7d19705d864a85a4c7b7a09f1045182b6c2bb62c630b8d8366c1a26177b0afd82c9c1a4e6da918c95ce763e9a629ca9cec226c3e35639da90097672873b171b061d82f22bb3b17f1354e85a243de609f3065985acc14e60d73050587dac12e60ac30400977c413a20d9105008270416a20af90f6c59a761b0e0d9b04fd5ea761a5e62c50fd75aa763e9a429d0b619b2741559629d855690a767fa2172abe4ec5dc418b21fc4b64ec2004193a1f6b0475833ac2dd6) (ReplayFast.packedGroup 6 0x550305295982e3fca3baca305c215c111e1e4f3505c32a4a4154a0b842a87ee2e417160735e85482e1a9a620b97c29e57284170d4d3e05cbe14b2b95c0b84a692e8ad8171ded0f665302e2fca1e1917a85502e176a2f74b205d002c1925440b864a82a742daa1f552405c224c19261f63181a5802e174635b4a005c228cd8857ff3864a825dc91e670f30f0282b542daa0ca905d685fc4192a36e32979822fc2ffa1ecf04428321414de08af39219fbcc113a41f3065987ecc1ae60ce104e89a3f4ec0638fea0f9d240c85057ef38f55836ac17560cb304d9836cc18e61f73067082744bbe20a9106a88d002a5e70a9d0b499290ca83a0adb0aed8a53412ea171b06cd85774164e0d270f918a4d291e73b4d064a5c3ce19526c73045f85ff43d9e7d7305d693dce97fa7773a1698d78c1aea0975056d8276c5e3a171b0f4d87cec3d760b59069c5f5ce2fe237ed0eed85f6c426a6b3d0b8285c6c153608af068f832ec19360947059c834e45fba70190537827bc2fca3bad05a587d2c11960cb304d9836cc18e61f730670977c413a20d5134f85b1ce192a0a6d3a39d41cc3daa37ed0eed820ec2e360d9b05138329ca2655073854e9f4442d254073864a833d43ffa637d0f6782694db664bb33cd951ecebb661ead16ee8f454b2a54bb38f02824141a0a0a6f04578a334bb671ead11565b6ce2e0a49b2a6d9c5cb412ee45b325788c2328b670c6d28d95e6ce93661ead1476825da936716610f569090aa3677251170b586ce18020a9d290c9b90c17e21df10eed82f6c47ea16710b8d8226c3cba1741065d822ecc5671e21152850ace187a17b8be59c3004b2a61ebb0f4d8276ce16554b386008591c1a8e171b06cd82b6c133670b385f8877c42e62253ca059c2a4c2c2a350aaf99c5fc42d1216c3060a87e5419ca25d4a399c22b4b9b97b33853a9d4cc3fe96b33860082c6c170e3d790ba058cce15b627b50f165f4ce3c4a0a2527865b4ce19660b0aa699c31c43c5975338ff88581c120e171b0f4d8776c13b634c4a499c7f2cac0171338f7695a82a2677cd90b49584ce18020adb04ed85c6c3d360b1b04838ecd2ac676833064a598ce18021ff1064a82c6c3bb6093b05c38209c2e8209490f0e8dd8c165a0895068a8578aa8670c95055287b94551e0bf0ac19d20cc153968338f529856290670b3d069e83482a0671ff10f8d8326c11360a9b069d85f6c4b320948abe9c3004153a1f750bba8b282b7a70c01058d9f90c18021ff1054e82c6c10b61ddb05c38591c2e8209490aee85d443c3a0a610bbe82cb293a716712e215c74e3ea20a60a8e9c5b0c481e24950fb55fb4e153a16932d6985e342c3a3511046985df4c69215d2ad69c5a4c3c5a0b2d046682b8cb60562d385908360285a760d31bf68db8c6bc60adb0b6d8276c2e36089b0f4d82c6c2e761ebb04839654cf6a560d38eed85f6c426a171b054d82cec19761607064d8251cf6a70b39069c82034e0321eb504da82862c6a70a753d2950d4e2c8e09bb2ca95754e192a16930b2982d8c2c3a1f1504498cf947e4d5953860082a741a725529059c5454e192a15e504289214c3f72594305b185874197216550ba182ccaf4a70c95290e9c4a419aa0c5504aa8581c3c0e09070b8d8226c3d36164705938269c2d4e0927242985874ff254853b02985a4ae0a70a7306b995d0ac0a708d3045193eb2ff270a9d05b182ccc16260d43181a55e4e8e8616c2b3c9df4a42c2d4793adc98799cd7455b93840083254193a6e930faa83214d74609a906d48343c2f1e0c4f0b27857dc2db26135047083494144a1e2506db8323c1a9e160f2d318303add2762e306db9084c3bba0a9d0f3b833dc3dee0af70bbb9884c2eb260930b3099b74ba260b77184e9a5f41636099b0b8d8366c2c0e0d470aee87ddc2cea7128b049dcc4cb9ba54a30b1290d0c100217f105499a88c101258c33fe1827b419924bc2b989c325413ee09a50fbb9c44cba2743430bf89a88c101258c33fe1827b419927f4304e89a60cdf517113864a85a4c16ee0b0305a69eb74988616070f038e6d42e36089b0b2982e0c3bca08a3059385a9cee696213a43185eda842754131ae0832cc116617b71202984d2a8271e77064e8a0e4113a4343057b85b0c3ed616eb065985ecc11660b0b0f4587eacd20608f30b9c85974104a1695067b820042fe21ff12bb19a88cf7fa16431850988f42bf20d49066487bdc2eee1f7705bb836042c3208990b2882744169a0a750b5682ad43e820a770b3087fd4a406160704a485c6c16e26702a971c28a4ae8562e3840083274d74609a906d482ea41a1e178f06278593cd4c648e330b15a38e5efa6962a471c5fc4fec61661141c9c3048f457f63bcb18353c96c6097921a195d8e2fe26a2304049630cff866b6386649fd0a96c71ff70b6187dac15d676411a4f832cc1b666a230b4a8206c1756718913105e58e5efa37ed34b1c5eb4dc8549638bf885a241aa25742b0b1c57dcc26a16d90f12828941a4a0c0f0b078353c11c20c8f2d31c29b4a5c96a63864a820943d4a16d90afb5898e3f76087b0b8d8226c2c8e0abb1ee682ce2a8c70bf130e28273288c70c95041283694b9ba0cbea431d84d4480a08b30f59832cc13661eab0fb58286c15866e4138c49a88a8f476a2306649ff0c13a16ba38fa69ce8a97473dc12e015ce8e100217f1064e9a88c10121f490664827b4159258c33fe1827442da217213e919928ca94616c30fb5823ac15d624d5065985acc1b667f4304598302c1b1641a10fc587bac11960a1506c087e5415820c250b4c85a142d3a3b0caa51c2494b9b964a3b6919628c2c4a5cdcac51c20042d861f6b0475832cc2d667f430459906843cd61eeb06c082264164616c10560858f4ee096b23854e85a4c150651c2a991c2fbc2fde70e933005f48e480a69833fa15b48e152668232f1182b0cb3e22fa50529832cc18360c4b05a585acc164a0d4b22fe87e52bc470ceb05758935413660db33fa18292c11960a153af05a88e2fe20a932f4187a4c2d86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9505628359411ae1e7106718dd4ce0ba17310698963d4154608a3066695f4c11a67bed0f165f2eea17608010bf883274102216110b86878d42cba0a433f4587a543e3a1632a85dcf7c4a342089ca05dc2eac1b661f733f455bcee11a61de524295dcee2e0a22c106548f71c593d7b3b85e9826f477756b3b86cc8298296770a93044e82b4c2fa60a52a19dca334409a080cae9dc2eb417c2793b3a9dd970c7119553b840082b0411821eb8bc9dd58cc504239a11bf6524ee18ea16f4b89dc2574d645513b989e8eb043f7d413b84c585aac2ed67e610f7c8250aec770c01054e857543faa0835061a828d43fce1dd70f87834fc3e7e08dd06a685c1498776b9b065f826b419520c9523ed833f42ffa0bfd04e78777c3d4a080d0b038241cdfb7171b0f4d8776c13b667db9bf69b06a8fb764db06869176ca3b637ed0eed85c6c2c0e083f18138777c195a729b35d15d76e3c5a0d2d0499834728bb70c95041287a9488c6473306569a06aa3b75edb06568777cb5b6083eaf6dcb27c2c4a2839058f822743ce2081d3199877c2b5b71ff1181382d343c0e09073a998226c3d361f0704ed82fc450ca09c90b465936e192a17df1ee09306cea36083f0eef85d643d4a585b25ad85c6c3bb66c1b0b6d8226c130e5b5b06988c29ab6b71ff1195397c6a96b717f1056d87a1cd8361df105f88838417b609b10f9882c7c113615ef0b1285e1c184e16ed370d8774c102a0c630af1858b4103a1f6d0f7687b3414460c130ef585fac196609b30f7982fcc1816084b048d87d2c19d616890b6299474b2164d030f2882a62b0b737ed0eed82f6c2e36089b0f4385e1c3eda09cd0f66823c43e620a230696857bc3f460925160e5ae6e192a0da50bd698a6c2e5237ed0eed82f6c10760d4d0b8d8226c1b3616070f4385e1c194e769b354d85f7c7b82751b274d8777cdd370b03040653a6edf523d1ebb4dc33f4101a1ddf20388c4f448226fa8b54dc5a4cfa36083eb94dd4804a5373dc137d458a6e1a9a609b067e820fc2d264e1b0eed82f6c1076171b044d8366c144e178706539886c7919609ba68d85f7cae36083eaf8dc7fc43bb60b87269982522ae371693270d8776c17b6083b0b8d8226c1b361e870bc38329cfa37621b04698228cd8154d1bb28d820faea3709cf120296572ca371693270d8776c1076171b06cd87a1c194e16ed370d8774cf83608d2b70dcbc2c15254e1b8b499b06c15b616db0b8d8226c170e0b2704c39f06c11a6621b8b0e82d8c2c597c1b845187db43d996c1b92a087fc298370cad3e855d06e144a1e25046b89ef42ead781bb8b095d72b037094f28f65a06e86d60d252bf55c06e2fe20d093f45835cc11e60cb30bd982aac2dd65328abf5d1fac48527e8aa3f5c20042fe20c95064e82a4cf81615d10ee885f443f4e08570b6b8775c126e1e01060482424186e1fd705cb82ad42d861f6b0475833ac15d616eb12ea832cc2d6609b306d985ecc3d261e730fd5827ac2ce61f8b0b65879ac2fd608cb047987cd415a616d30609821143f2a1757055287cc4677616613db58597414c608d70b1b879c414ea0b4d291a8dfb47df57b6b864e85a742c7a31d506b485f941b227f42a1b5c7fc4192a0a9d0b4987d0c105e0c2f0f2b858bc2d9e09cf0efb82d9c1ace16570bdb8373c179e0ab53ed5820942c4a092506678233c3ce21f31291a8dfb413e20adb0b6d87b6c2e36089b054d857ec170e16470593828ec130e0b7b06039ceac11a60b150f7194eac3f8a091d0f19825243dca723505f6827542f9a0a8505d1829642bb973ab86d1986a2a7571ee30596829d42f9d7dab854995cac3d2669aaa6d5c7dac15d60cb306d982aac119623070fca5a6ae2fe20c9d054985b0c3ed608eb067582bac2dd60cb30b59826cc1b6617b305858362c13d61673040582a2c2fd608cb047982b4c13da16d317d28304c3f2a0c150ff2830a43e7209630b4295d0c2da2169d1769826e411220ce8a795c5fc4a5c61688ab95c5fc42d861f6b0b758809c4baa0cb30bd98202419921e7304798be94142a7f42a695c5fc4152617fd17da827f415fa1fe30bf18359c3f9e16570fd5821ac18d60a6b0b35832cc2d6609b306d985ecc1ae60cf30ff98322c2f16164b05a5858ac3e560d6b0fb5825cc2fe6176b0af987c2c10560a1b05c582ecc8d960a530b8e9df2c778e15ed050a85854d6c577cb8bf887bb42d12160d205987e546dca27890f9c9772c16ca30cd22e5833a2bb97080105729172c1b0279fd3ce585a128b976a0314f65e72e1b621e510f145a72e10020c0139218d78c101a0adb0b1a826d42e36170d058d83244c5a61740a365c2a4c3d2617f10549827b42da616893165c330c4f761f94be65c7d34c2960cfd0bfe8bed413fa0afd05fe820bc3cae16cf04e7877dc16ce0d670fe78595c3f560c6b39f08373c196609b305a587aac2be60a1b21859210c179e08250b12824942f9e17b738708333c119e1e7135e887cc4120e52350f4d8dfb413b609f0b0a5c2004193a0a9311608b27c2d2a09950b1283494124a0d670b2b9f42cd7463305044e8d70484970cb3058587a2c13d6081b0b61823ac19d616b304d98202c15161eeb0bf59ee2c3d260ad33db08204c3e72096305dc8f4842d3a09c106745ee2e2fe20c9d05498294cbd0617d306648204c85661722aec5c200413fa3ac11630859ac196617b306b987fcc19160bb32aee82ee4137208c106745fa2e100217f10408830442da1768b8bf882a4c10ca0c6530455ea2e16960ccb065985ecc2f563c06a945c2e547be20a133e45ca4843de55c8b860082fc4490a0adb04ed85ad42e361e9b2c45c2c6c120e17410f3a83032a1177ce121705822e84fa0acea045c34948a517f0b84369c90c17e22485060682b6c2e360b1b0b2383004153a09b50f5a85d0416ea15dca185df5f411397d0b8f2698382ba170c011b5082a729a17086d392182fc498863421056d5e42e18da6984ac85c5fc43f2a17650fb285a24640a1e28a085c2a4c3cd24c0b1dd687ce4102a) (ReplayFast.packedGroup 6 0x7657860082a74bb662ddd252b834e4136a6e02a52bc3004153a5db316ee82ce41a726c1d04ba831846fc97457867e82c0c1a06160314109a5f42c8e094706a385c6c15360d9b05cd832ec3f760cfb0b038371c2fb60bbb04cd9805c13ee0ca905cb85ab4cb2e68170bf88fbc46b820cb3040d902cc5f296597bf8b9e25c3f6e68171ee08b70410021ef30b6185bac5a3e17b304799ea5c2da249330b9085b041b017a978400830042fe21ff10b88823241182168906c085f24164209490ba08aa84136a31a0a24bc8f1c2fe17897a9009a05cd12f08011ec087a44a3a61f6b0b609645afe2f0c953b8b83214f62e1fb6bb8bda45cf62e173936998d702f62f5201268b9a05ad62f0c011dc285b443e8216510ba0835d42ee2179905305345e10023d810f48886443ed60ac12c8bc32cc77096917ae0b85ddcc22e41670fdb5845e192a1f430b6182bac1b6608cb0fca824942c4a0c77053b85ba42dca0a3904cc97e2419720da30bc1821e2b82f0ab5141387dda982f168906c085f2416420949123c85d02b02f553b1a285a05e3eee177705a682ad442f56017b3ae9e4ea802f7c8b1ef85ff9e1a6270e8aff3c5fc415260ba50bd287e9418ca1de7056b8243c161e0d9f0baf8237c19be0d4d29b39879c19fa45e734be859dc175a793aa2f3c217cf9ce7ba70f6f85cb42cee2fad11165879eb9ce085f3e7387b7c8dce172d1e8a859dc611a45b2a373dee9c627a1fab0b35832cc2f660d7305d99a99a85cf17ad1e665f39e195a7366ae73c3254cece0ad504428321410de172f06549f99c3f2a41dd0f0f97d9c3dbe167705f090d9abecf0dad1e8a8b18c613a4a430b3b59d9e2cee0be105d690b4c14ea1e5ea5b3c2d0c1009736785fe9ee9aa6cf0c950f52859da86cf0c95056a82214190a086f0b979f99c3f2a09252ec585bbc3cbe1f31268582d3414be41678f488bd82fccf0b4b0ba58232c196616b306d982a2c15d616c32af08b182d4cf0ca937d4957742cee17ad36b88f454ed1672511b71986cae8cf0ca9044e97384cf4e43fd0bf89419c181247fcb833dbea413a150678549857b43d2617f1050e8242414522564bbd3c7ab4135a09f6b3d3c5bb4413e0cc2bdd3c5fc4e28e082506ca82e54132a6da70644902ece036089cb6d3c20042fe269c70ae885c243e121fa7042b85b5c3bae09370b9b832dc3c021701060482e5cd54e0d250512878943d6e08d73c8585d5ad54f1657399385984611a16c304cd87dac11d60ceb0b758366c196616b304d985ecc1a8e1ecb04f585b2c11560bcb0479827d42bea09d1058683274153a0c75065e85a742bba5fc7048194d62e64f0c9d371385b0c11da1f6b0475833ac196616b304d992f1c2dda1ecb0f7582f2c2fd61eb730c382494102617230b4e936eadc4f0c9d2a1385a742d861f6b0475832cc2d6609eb045592f1c15261eb70fa6858942bda1e9305698258c4d5954278b6187dac11d60ceb065985acc136609eb0b65822ac17964bc72fe3c7adc3e9a0cb50af694d742de967c784289c8d43cf21e3b0f4d829ea978f45b306368f734415a164704a385c6c15360adb0bed8dfb46b7a5fa90bab8309411ad69c7aba388b04a53666c72f639071e50727547044e57b1e2fe20a93058487e4cc58e16c2b363c5fc4152652010b0482c241b261f933a6398b1e3ed60aeb0659836cc15560bab13d05d31e193a0ac31ec09fd1c113a1eab06d5832cc13661fab05e5986842cb97f47987e832cc13961f2b2db2857b2ae8f17f1054994a6c507222c1044e90d1ce08e16c3063298802868f17f105499d51c16121f9320bd5d51e5b824946aaa3c3004153a1fd50beb82e7c11ba677aa4a3d240cd74571478bf882a4cee761e6d0bf882a4cbb0e0ba50bd287e9413ce1de7056b87b5c161e0b9f06af85d7c19be0b090fc987b7cdf0e0d05065487e5416960ccb065985ecc2f5630fd044e5c11e193a16c31e90833ac147a09b335c45be1e192a172f0b82859dc1b4a17ad29c382b3ca6a20a5f0fa68b3daa70f0c9506428bdf46fda4986aec3c5c148d0d6d878bd6884b29b0f17430b0e884f2ab0f0cbb0f5d85c6c3d361ddb04ed9b06a930f2fad34715c61e4d827cb2a8c3d054419296187854987dac15d60cb306d98206c17560a530be9822728d0f08010bf883254193a0a93207d87e8cdff608110608828442c2217a70b338579c1a2e1f17054b8580416020a0904cb9f01cb20e7d7b2efd82b0c3ed60aeb0659836cc3d161fab040d82eac2cba0a530bde85f4c66aa166304fa822743ece16e70b3085ca4114a08670bd688f8ab20f0c9d054987a4c2dda6e070561826f42cba480704355b81e193a1f6b0475833ac196616b304d987eac2d960bcb0b2e85ef42dea0ced065a5f01e193a0a930b4e97feca2f60a93380382b0c17a60a53060d9201e2d66293cb803c23ac2d6608ab0af6834d4fef55ffb8f1a8903adff708010bf8933ec2ba21dd10be887e9c10ae16d70eeb824dc2e6e0cb70f5b832a49bf55dfb864e9ecec15254dfb8b618325415261f6b047582bac196616b306d98206c3f1608cb05d592cec172e089d06d285f4c14a6617b0fca8211418da17570f9887a8c561a6ac505f88d6f42cc233bb0b2b533ee91f616c30fb582bac19660db31d4394684452148fb854987ca470aa0bd31e83503ee3e9a497abfbdc7dac19d60cb304d987b2c1796493ab3bdc3004153a0835061a828d4182e1e3f069f87cfc98760d76bebdc3274152609cb05e5832cc13661fab040d833ac2cba7d1d0529525ee1526567b28bdc7a4cfcf5617b8b6982a4a82f759890b615f9ee19524da9054985b4c9b5616c2ab3dc5fc4152616c30fb5823ac15d616eb065985acc1b6617b30f798212c3f56081b048d878ac115608cb05d5823cc14a61dd33bdd9beec1952089d0af682824a3416fbb8bf8830242bd977bb840085fc4f97615d105e885f443f4e08570b6b8775c126e1737065b87adc195255baa6ddc31d43c6a16f4aaddc325415261693044e82e5c103a0a3306d2831b42c6e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f6f2077cf7047de270aeafb7d3f5cf6de28cd04fb97ebc10ed676f8bcc87e6457297b6f865d85c6c163608010600827dc3eee3ac1053a87eac18d6166b0406832cc136617b304da835cc2c56082b05d985d042c1a416f85909172c1b015e6f854e832ec3d76171b0f4d8591c124e15dd055193192d4df0c0114668e2d419760b9905a185c6c7b1a0b1b058382a1c2e821e0d0fa882934185a6702b437c2f84849e706f8fa694abccf5e48af369b97ebe2dda6faf9d60827f43f5627891d7059ebe10021e9122d78eb043f560c6b0659826cc3f660d730b15820ac2da209d10b0685c84d4060ce0a2d7c7dfc155a4b77053a834ac1656080d30d7c32cc2d6616352f57c7f2c3c563c60a757c3004153a6aaf059c834e413d2366115505aabe197620f50b8d98e3aa55f3dc11f789d2bce15e0c9504ab83214d65d74af8f48954bca3a616370b1a829d496ee080ca457cf794d91d70af8b6187dac11d616eb065985acc2f660bf30fe58206c3c5608f30b069172c965d6b2fa29b858da965f08010bf88b47c1b021f210b9085b442d22168920599e7c2aa5f68972900594be10360c1b065985acc1ae61f6b0b5595bc42da1612fa3a79433c2dda0a93201787aac17560cb306d987eac10360aeb1d608294c81ee5c2ea917c2c9c124e08d3045193192b85f782f05f0916ccdb1e35e329bb95c0c19dd782f864a827dc85123d153b2b82214ae060876a017c3254113a1f6d0f769240c19661fb306b9858acc59e77a73f679e73c3eee09f7053a90a247a2a7657360e822142c6a0c91043b8ba542e1979cf864a82f848b666d8f27b99172c110a2e9506775fb3e10025acf05f09b4dc3d2237853367c5fc4ec0668fd0b4456b3e3eee09f7053a9333c164248ceb167ceb0413fa0afd06358b00486154ccf860090a247a2a462116ee964a4a2ae75ed0ba05233e7c820ce1347e5433e509a0b9704369893c758209fd057e87eac19661f6b33d351d3e3dda16ed25a79b13cfa154b4f840083254af261e010b808a134172e664f36c787adc593e16c30b128249419d616eb046b85d5c136617b33601831cc11e60c8506708255c3d2209d0b327ca1348c9f45b305cb5e93e989e0c3714269b13c172e4b772e275893e3d6e424fb9289523c19295c4fb300858dad89f086d05cb5313ebeee468eba27c32ec3d76171b0f4d8591c124e2366b427c30041aea097515508ae5416720d83065d82aec2e36089b058d82c1c2f361f070ba385d04121a2cb5045e54e3edb1e4f72b1c7c2c6c2c8e595316408abe2db1f0c01064a82a7415aa37ed0eed82f6c2fb66b3d306985c6c11360a9b065d822ec1936094717ee834e418c21f7d05ac51a3ede1e6ba30b969e23c17c24b77064a9b23c190a16af2aa887abad91f45370f57884d4d16d548fb7fe8db8c2daa52f2bc47c32542eee1f770fdb83214be1e309d058d9fc3e2e36720aaf87d3f5c806d6f0fa9008f5847de23dc10b30983dc3e9a16ad0400830042fe21ff1360785ddc806e16070f038341c2e36089b06cd82c6c10b61ddb0b2385e6c13762fdd043b85b0c3ed608eb0b75832cc2d6617b30f3982a2c11e659f704928589418ee0a77358b85c4415220891260b5b03e100217f1064a9fbdc2d861f6b047585bac196616b30bd9879cc151608f32cfb824942c4a70773e7b83554e48635e3056d85c6c1636085b2881917dcd62e17110548822442d120d810be482c843eda51b6a2fbc227c169a1f1eacfbd31dcbe6569f78b038341c2e360d9b058d8591ca1ed7ef7a57b8dfb43bb617db0b8d82a6c19761607064d8251c5fba7556a57bc3254e48675570442974eceee57cf7864a82b546fda16a90eed85f6c2e360a9b065d8581c193609473ffe94c8aa1ef09bb17ee583defeee40f7bc0d9eb72feef4777281b57ddec46e0be10fa696adceaee5d3723bbd16cc3cfe1f7f35bbd980496ef16071d939c90aa6ef0adb04ed85c6c3d360b1b0b2387aec5fb975779d6082bf43f56086b0635859ac196616b304d985ecc1ae60c8b05a587cac3ed609730bb5857cc1766675d2d3b5e9de18521f94ad3bcad64df6e7077393bc5fc415264c770b44857b43d260ce53165531de100217f104048239415227f430fca85b4416f25816b83bc24942c4a4537044f85fbccb8643dcb7dbc2004192a0ad506aa94edc11ca0a910b6885c841b020ac10bdc54ede100217f1054985a242f921f6d0af687a4c1986094306a885b442e22089106c082c84a36f0c010ff88d78c15b616db0b8d8226c16361ddb051d85d0461aa0948ad5bd1cdc758209fd057e87eac10d60c6b065985acc13660a7306b982d2c3e56176b0af98286c916d68b79bf693dca916f50b72f9b5c2de83120cc2a85bc27b47b6a21170ff18827abe6f17f10b4493cace0a673e10ff18b0da8e6f5d37064a916cc3efe1faf0f3f83214426a66011bf69c90aba6f0a6d2bae5b4de192a45b30fbf87ebc190a4537853a90b4af26f0801047585bac2d6617b30b3982bcc3f1608f32ba1998dc3ca27a373ba183602cc6f080129a1858c2f46f0a4533a185912d46f161536f0528de100216c106e082742c46f1f4d221b8c2741636171b0b0385ddc3eee16ad35e8510de2d5a7fd70fb5832cc3f563ac1281bc27dca2ae4037bcab85ddaffaf7dd704ca82a54f7ad4fd78b038341c2e360d9b058d90d4af7af177739eb827dca2ae7956b9ebceb0418d609b330bd8ef1afbaf7d571d60827f43f560c6b0659826cc1ae60c8b05a5857cc2eee1f7733008581c3c0e0d070b8d8226c1b360b1b0eed8591c147609bb17ee821dc86ae78d72ca982ce41a721fb70b349c064aa060c77066185de4124a1f94bc6bc5fc43fe20c95056a83554190a1fb7066194d5c2d1217c906a883054129216d10fca82fb42e22092505e482ac418ed535785489220cd311435793c48330afaaf09f7064a9c55c2daa6556baabc35bccc02096eb2abc5ddcb2ae7957b30087ddab2af09070f4d8249cc8157157a8019d95aa2af1607048385c6c3d360b2704938f684c815) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb04106a7822fc197e0bff0fff9d8fb60830cad0647836fc2f7e1ddf78c070107bf02bf813fb082b0b7f03e181054977e062fe20a933a419420c113a1eed19fd91d0c2d120a53056183055fb01c781864a82a4c2d2a09950b12824947a42160f060782fdc190a16e95ec09420c4c42089d0f218294dfb032c55209d6f6063fee0999051c826b4cb85ad819d4397a0c152217f104049ff0cb18649e13fa18322ca1060cb31e036e60615020a17363f8265bd30308010f4087f5cd8fe1eb6f8c0c577ddd01b18194038577ba30308bf3acf87efbc303fe81041982f4c7f22089cff40cc9541525be81840a8318c71c19e81a3c982fdbdd03675d5c8082abc1a9a3ef11eb08f704e402e6818400830042fe20c952900954bc157e16bf2dbfaec042caa0ad51bf685aa43bb60bdb0b8d8226c17360adb0b638316de10217413bbf9274c16421e6f0af883604485216c30f98822443ed608eb0ef798ffc196616b3049285a243ce60a8b263b7c20610021f410b9885ed41b0215f10b90879c42e3e16254380879bdee0217110b689645c1ae5f701854e87d0c1a42583305ec85c0c14fa51e0c380c5f9475fa5f32dd80c20042fe21ff11af182b6c2db6171b044d8776d0002179b051d8261c3f8e1f410b9885ed41b0217215a80825242f9216890548b00036a0316930bc882fb460a2583305e485f343da617a2dc80c3254190a0d4d3ebf96dfcbbfe16bf064a82a743e86ec010b2a82d546fda16a90eed82f6c3fb6171b044d87a6c17360adb0fdd85b1c18b617bb41009274ceefe15f1065c87cc43bde0925164fb08041a1ae20105ec825f410f21e3d0b8178806e2fa27a70b8f7080681de0abec100d7dfc157e3dc11f789c2bcc1c1ec01840082a743e8635e3056d85b6c13b6171b044d87a6c2f361ebb04e38f7047de280010fa087ba42e620d81051c85c8412fa17032c1985c45800324290b686000610020c010ba082c843eea167106c08230487fe0d491bc098ffc3cde0d990fa899c0ac7ff2429384150ffe153a76ff2de9577fe18020a9d0b5f9d9fc157e56ff1af182b6c2db6171b044d85e6c14765f7f391a85d0493a65bd30fba9dbfe3cba6632ab7fc3004192a0b551bf685aa43bb60bdb0fed85c6c11361e9b05cd87eec18b617bb2fbf85d0493a6777f0fba832e448525df104e8859442e220a6105ec87ee2beff1ee90fc885ed47a21777f860085d0493a61f753dbfc3664e3a55b7f858d8326c2e360a9b056d85f6c6fda35e2bebfc59843fb2308d04f082c6c3e360c9b0b8d8226c15360c3b0fdd834ec2fb60bbb1bf685afcacfe7235055f9d9fe5a3e6a1eab3fc7fc4129249d3064a87874a73e0cb91214977c413a216510b889282ca0656c7f84a69f39a98ff1ff13b1f85984dc7e094d3acf85cb4848665bf0f5b827dc611a09e1058d87c6c1936171b044d82a6c19525201131f830ec1a7617db0fd787dfc3cfe37ed266f9c8d419de094924e9956fe3c3a539eb2dfc32a43fe20c95305f8f73410721fd90bec8591c3c8e094706a385c6c11360a9b06cd87eec3ff60aa704bd8369c2fb60bbb0f938266c7b42308d05cb948044c7e1fb70fbb85ddca2a67e3f266f8252410ee171504688cefac17f42e7054e82e5c5bba5201131f87edc3eee1777266f821dcb67f453f059385c9c2e36089b05a38331cca7e15dd13af85dd416860b99047e594fe13d22daea29fc5a4c7b42413f04699f8fc114616a711f28324a827f17432ea95f8fe192a6f3b0b495b8fe3f7e6d8705bb5d8fe19520d4d301f87efcf87e0b76ad1fcdfb4e4a217db1d508f732a47f36e31ee68f454c3657c3f860087fc481ee20ad22d98f7342c8e09470b8d82a6c15b617db1bf68e50cd6d1603fbacf85cb4c1be77df05cb9100c8c9d77df864a9bd7c4c7e729b286f87edc2eee1f77064291ecc7b9a16470f238251c2e36089b054d87fec154e0da70bed87c9c7b424cdf2f6f821dc2caa0b5526c39214abdbf1ff1064a9337c10ee3dc10b6187dac2dd60cb30bd987bcc11e6625f0be4825242bca09d50f8a9214a99bf24291ee0820042fe2706727fe825441aa20d810f88887c2a1bf440322d95837e3d6e09f727af9ca6cdebf0af5203853d7e192a1faf064290e7c19fa1f7f131f879fc84be37ed0b5482f6c2fb6089b054d8316c193616c30fb5823ac2dd60cb30b5985ecc11661ef30b39823cc9ffa70670b289d97c1aa25f9ebb2fc30042fe20cef312f820241b221f410ba09274c3eea6b3ab12fdfe7c2fe1425f8ff88d78c15b616db0b8d8226c3bb6093b051d9c8d4129217c9063887874a73e0cef16e097e7aff3f67fd0b4457e7e100217f1045987bcc2d1216c30b7585ecc11e64ffd3833825447771539f864a85c54454d439f909a8dfb4d83636e338c382b6aeb3f7ba70b7e857f4627a1fab0435859ac196616b30bd9835cc3e561eab0fb585aac17667466bb4fc33d41a9a511eb34fc2a4c9c063ac10f0994a7c14a60bd3046154a7e193a16230b2e826f411855c9f855a85ab4504d4c9f84369addae93f62b30ba05527e18020c95054e857742efa0d39049c832143c420a18b04fc300454a2174129ce822eade3f0c95059d832ec1a720939064282862f63f094717ee56c7e2c0e0d070b8d8366c1636164704dd9fff2fa3f1f95060a8fed2da3f0a9d0b498591c118e0b270aee8234c2cea0d430fcc85b8c11f9511fba2b832a4f49e0d0d309785cb4d0de7fef0b308c274509a2d1f340f9a87e100217f10b618eb043f560c6b0b35832cc136617b306b9857cc17665df114f687bb448a1681f9e8a827da903f09d106b982dcc196616b32f575ffbecdde5fefa8019455c192a0a9d0b4987d0c163a765716ee9102ca20616d506aa83214144e16270f1385c6c11360a9b059382f1c2d4e16870ba6829d4b2526e9b0f5a826d44ebe15dd04219070c1a8608d304519c40acddf68ef05cb827dcb5df08010f48954bc75821fab06358ad64196609b30fd9835cc2c56082b0b68858342e4258efa2e583382d1df0c950fdb83214172e) (ReplayFast.packedGroup 6 0xf110d288c2004192acd41430887a04196ebe113b4f7a44614ce1f974308724463fce1dd743087c446192ae111043387a95dc21e111864ab35050c220cb7288faf8463d4a0b96ef08c7c5c2e6e8610f708c32a5cc227e8b4708c35cc11e60cb30bd987eac4349e611e6a0ae844196e511ec308f35041952ba11840083254193a0d4d4cb0bef84130209a905d487c3c189e164f048087c05dfc2098f06db87a95b022172d25bb9e4ec14ea8441040682fdc2c6a30cd0f4882a2c903e16b3043983383b02316ed5408833f481c1a81185d6a4044135616b305458c335b2c19011844e87bb492060cb30fd983384cd9dbfe1a19d826d43d6a6a6ef7f0c5a3c169a098ee7f0c20343fe20c95054e93dcc6dc635e304ba835d414aad760fdf0ff38557c2e8a10fa6abe8560c1abe1864a85cb531429de15ef0a0f84ed3e1ea50fbb82d342eed83e18bbf82d342cfdbde1854ebc1842d259de1ecf0903bbdbc30c01064a9970c13321e71048a828e4100a1ee906bd85d0415361f51052d82983b3c30cfd057e827f43fc63ac10fd5821ac18d6166b065985acc136617b306b982d2c2c561f6b0bf9857cc10560bb30b06aba8418020c95054e85a4c3d4a8ae1383787f0c1046177f053a96dfc96eeb4a1040662b8610020c0106bf829d4b6fe4b770406826d482de1740fe70c3004192a0a9d0fa185754127e0b3f0fef82d3417beb7610b96825dc14ea793b0f5290b4cdb1e4b7742208db8c6bc65b7f0b6a83554101a0adb0b6d826d43d6a171b044d85d042bba0b87059382f1c2d4ecf618b3887db410867ed2dbb0ebc84c1c1d761856d85b6c3db609db3099857742e36089b054d87a6c2e620be90fad8776c12761f3b0afd8261c2d0e1ebb1d808a9442f221e7113c8825233ac3793b29c77b5861a5a0d9b042373586192a1ea5064a821b4156a4b7705068a084e1d27fe70b2385aa46b31d961c22082fdb32c30801064e87d3538c2098104d4836a417521f0f06278593c3f3a098f7330a398419fa0db7064a87a9410daba60c730f6984aec2c0410412b1e041b6de661864a85cb41b6e793b0f52ae98696ee4c42ed30c32542d1e9261693085cb41b6e793b0f529327ba4c3203142e064986192a08250492836dc181e4c9f0f98afc84e1d19c61ead0aa284192aafa1583085cb53142d861057b87bdca23e08250652897944f4e0c76ec30c3254153a16930f52a0a84a23ef06186419c4eb60c30801064e82a4cd74654a3164f8cc146b82169504ca858948496089cd7d0c33f415fa09fd1d6087eac10d60c6b0b35832cc2d6609b30bd9829cc1ae60c8b05a587cac3d561f6b04b985dac2be60a1b05d9a3684113a48430412a62859b421ef70b3f9327c2efdcda1b7489447b1b431fe37ad0d22dce4ee2b58ead0ea285d142172d4c50903bc19fa0afd04fe8eb043fc61fab0435831ac2cd60cb30b59826cc2f660b4b0b1587dac2fe615f3041582ecc2c1a8ea15750c5bb58d423bbac750c32543d4a82a13437835fc14ea4b77060671a86100217f1064a82bdc3dee511f06528979418ee08150fca9a87c2eca1689060e9e72cd4060d80c150c3004153a16930fe18208c2efe4b77053a96dfc3feab4a184da98fb42e82171b0b3882b6c1a5a35e30bc38a8b46fd998a1bb1d835dbd143df2130706a286192a15d5049f82cfc3fbe09770f52821b496ee4c4338749ff9d7e4316a9268577c875e429f219d608a144c59daf21840085754127e0b3f068082205f641972185d59420c1b66bf81057582b0bf6430cfd3ff96ec863de615f30ef9832cc136617b30fb5877ac18d61e1b334f64c86192a0d4f045f87b7c13fe0997065f82ffc3ffe88c13b4f6b4862fe20a930f798206c123632050b449a8dc14a5a521fc9087d35ec418521d8c09b1fbf2430c9d05498217418ba1ec304e18370c1786085306298325c116e173f0eff82e7413260b930bff82efc129a0bfd065690364802e0812fb10ee105ea82bd4166a0a5305d382fa2106a7ad303f443bc2105ca8f7c43de615f30ef9832cc136617b30fb5877ac18d61e1b4110825342d85822186478577ccd3dbc21f3e08323c1b7e17bf0eef8577cfa160d4d05499ae8ca94635c1164f8fbc450723dc11eb09658416ee0ab90659820942d2a09950b1282275cd025b7f0f45827ac10368c410b61879bc11d60ceb0b59826cc15161eeb0bf59ee2c3d267b60f3e0c25344062fbc114039b1fbf7830801064a83274130209a906d482ea42f521f0f0fcea5704104a0ca50b929ea2c181e160f5f40bb7043ecad9c0f6e0f01053d023bad330585f9449aabf810561657074b82f9c106db69706750ec04142e0eb6053d01f9c184cab1e05b38357611e90a7a03d3830cfd31beac704191e0bfd06a76c706192a1693289d87eac18d60cb304d982d2c3d561f6b0af98286c7be2b4c1363f836fc2f7e1ddf06a682274103a48432cb082ddc104a1625049296dfd1882171f0ef7879bccb861e710f988c1e42be20ad50b6a8295415b641110b8d8330cdf5e0c4306699d1747e4db4c18fdf82535a30194c18b96835355a820cfd31be83255e1820d4f065f82ffc3ffe763f4460c7a9413edf0c18bf883254193a0cad05f182bf413fa1fe30647836fc2f7e1ddf05bb859743d4a5b7f0fd5821ac18d68c414220832cc2d6609b30f3782abc16960d1b0af98286c7be2b34106729f47b66830a93052989e24142a16330fca8307411ca3780dea0c2e3c187e1ebf363f827fb5a838d4166a0c2e7cbfcd8d418654b5503ea8308010b40ba603aa83994106a7822fc3f7e09f7065f82ffc3ffe5187306f66506192a0cad0647836fc2f7e1ddf0aef82ddc3d4a5b7f4c20a1104155e3ef11ee08f584a402552f055f85afd18821e6f0b61890a43ed608eb065985acc3ce60a8b2cfb85894124a171f0ef79970c3ce21f31183c857c415aa0adb0b6d85c6c113680010bcd87d042f6a15e91dc285c441a418c41a9bb8d78c6fda1ddb0bed85c6c15360cbb3d8f61106192af841864290e7b708308010640ae6033083))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171b044d9accc130e173104e67abc74f220d4d164f72bc62e5aa791164f825342d5a09bec978c5fc41526bb510f36b53c413ce0ad704878367c11be0acf0f6f82c142ffa0d252abe753c70ce20d4f045f85ffc3d6e0997065f826dc3c5e0b050654a83c4104a09f72105833f44bf680f1264f87dfb41e3b5715fb8a03c63cfe1e4d48b86fdc6180217f10549834351ae20d4d1bcc822742e5a1f7f3e05833f45f6a373512eb87eac56b20cc90659ad9c4a1fa0a7305058592c3e5616510b699125c1b224ded0fa08deb415b20a752aa8858642c0e171b368e635c63f7e25fb2e056d5c742e20d4d4cb88bed43f56086b065985acc3ed6d9718b559c2db32e3595d1202822cc15660cb30b5987dac2d565328c8b8df02c5bee2fb4d0b8c5fc410120c1d051483535ece21e7f3e0587bf43bfa16ed1ddd7d9c61a1ab671be058bed46e6a1fab15ac832cce0a58671864e82a4df8e209c306e18325c116e0a2f058285ff41a4a0c130ef5832cc3de63df106a697413f8e30801064eba4c42baa1dd50bea829742fce15d705eb824fc167e0d010440826742f3a1ecf058285ff41a4abfb10aef82534195a650304e582f2c196609b30f798206c1b563df116036fec74a62172d0456825dc19520d4d53d8834343fbe0c952e4f8819c96eda7b185ef85bb43fbe0c95053aacac42caa08d51bf682aa43bb60bdb0b8d8226c15b61dfb555885c75ed620a6f16e082a4c17e6081b048d8294c2c2afeb105e985b0c481e221d0475833ac15d616b304d9836cc3dd61e0b046585c8c3f2a0b850aec9022c15a216190f14826c59e6215f0ff58e64c42c660d1f0fd1879c4f93a7ced1131857c3ed630a93060a835446b820cb30b7982fcc1036091b0f148294c2f621e434c986aac62d861f6b065987bb46801b2b185498d70419660b0b0f458212c10360a530ee987bb43fe20c951a0085f242c2a16c31207823ac15d617110f4885acc1b6608af0b9c8792c1196f5310fca829bc3eda0d650572a9cc43e4a0d1f0631888741b0a0cc50562858641362cf311aa587bc39e631ff1069885cc412925bed05ed87d457261a731860087fc4192a0a9d0b49952ccb6fe35e3056d85b6c2e36089b0eed82c9c1476098704a48234c1a6215e50bf682f252a620b910aee85d042ce2b530fa98c354466a9b5318fa885964ce0595318f5a8268c2f99a5318654835350a633a874b908881b72630a61044d8316b326308157ba87a4c610020c9d5f18826a41b5215f7058285ff481161e0b04d9833ac1a9a16c2df18c20042fe2e6310408830441ace0b050bfe8353448520ca90b68798c6100217f14e68857443ba217d10eeb85cdc196e1e010b80830241212165774c082c142ffa0d25067aaf3442e5a08ad05cb832a5aea20d0d0f2685b0c193a1f6b0475833ac15d616eb065985acc13660db30bd9879cc18161fcb0fd58206c12360a8b0fc58792c2d961e2b0f0585fac119608f30b1b8583414eac7d10f4885b44fe86170d045a828f42db20d79186671f46192a0a9304abb57442e3a1f6d0b768294d5ba21fd3050a8205418260b57046b8288d41a21f251070826d42e6216db20e285f335ba30c9d0fca9947415cafad10b2e75746192a165505aa8235415aa16a91bf696dfc3bb60bdb0bed87f6c1076171b044d82a6c3d360d9b06ad87eec3bf61f7b04a385eec194e171d064e82a4c2d2616ed05298774c11a6d2d10b2eb6b443f2a0ae57d68c788c2ed20c44ed68c327415261fd3050a8205418261e99061e9022ba5a30a9d065e994742bba081504c1b634411adbcd1865483534f9959cd18654bd34599a1acd18b8d830eb99a30d4d0b829f32be9a3172d0656822b5c9a194d18f26b1343c9a3b7510f26be34389a30b050bfe9882bf1a317052695903bbb1a30c010f38948d42e621f310ba0829443d0a0a7904e2831641971a0d18600832543e4a1e712dbf8d78c2e820adb0fa8831642e366702fba8c318c2c65b7518b82b5d461a9a9751a6959a06bcea3171b044d8776c1476fb51b91a8252376a30c010ff885d6557220d410ae887f4410620c31051885e9c18ae1ed705eb834dc3e6e0ab70b5b83104171209b77aa89b1fc106df551864a833d568a20d570682b09442e5a17970f52857c415b616db04ed85c6c11361e9b0f9d857ec170e0a470b2382c9c130e1fc70f5d8241c5042ae510654bc9435ca30c95054e85a4c146e48292aa882ad564a21ded69c88ff3c179a17a30469825d414aa1f3d152887b8c1789f2518f2696bbb64a30a9d2aa882ad5a722600b05e6709474f22f4510bcbb5e4410da2e0d0b6d8226c130e1f6d24147d14748a20c94da28c325415720c856228a91463d4a1796e228c2a75ff22172d170682b6c13b6171b0f4d82e1c2c8e1ebb141082ce41a7209e90aee85df412ea0d2cffc8e9e45af220a37055abde4419fa179704368ff3bef230d4d0b829ae8baf231e4d4f9085c14c1c1a79185ca85e5576423df0fdc8c32542dd216e506a2892341671ab918b82bf643972328210b23bce462e3616072e4f74e462d260b1d3aed78e4613ee0cad05bb70e46189e6c7f06df7f64618020c95064e82a7415261f43058ea948419eaed11042e831743d8609c306e182f0c10a60c53064b822dc2e7e1dff0bff835342dee1ea5494885cb496ee793b4220a7584b6fe6d8f0b6a83554a20636e31af182b6c2db61edb0b8d8226c15360b87059382f1c2d4e1687694885d3414ea080d04da87ad42e82cf610aee74a46156acfe0c948d4a2cba0a0cfd0fa6821b496ee6d8f6648829fc156acfe166b073246192a0d0d0f76b6244183e0925050982fac2d662ed305b2be104175dd891864a87d0c163a1f3105f89fc2c15b616db0f6d8276ca6ee171b044d82a6c3d361f6f058d8776c2c8e0a3b0b4387aec2e9a7ffd06aa83214175e1e915988832cc1ae60c8b0fb5877ac2da20cc3050987de4132a0bb8d988c5fc411661ef30fe585a242c1a559905b9829d42d661e2b34e57b446100293211160b78459222e911528882a041a9a) (ReplayFast.packedGroup 6 0x967052b85c3c109ef2a95d549d67c151e0bb70f52b9aa4169e0bad6354833f4c1c254a30f478363c141e0ab505a687cc4fdda54333d9979aa616060a6d6354c24e419766fdb0f5d6eaa63bee0bb73105899446e6a2b5952249606be55316614954be8a43bed92a9bacf82a3c17c20bb6e154c20dd05530dbf0bdfad2a379531ef70bcb82bdc19eee228d654c58bc185e1e570417a0ca3695309bf6394752a619fe60494644820bb49530c955b94836957e52e0a90b179d67c2f7e0a6d058187c4cd58a0d2706cd8576c6bc5e0a98baca82a70152ff28e054c7ff4f74d80a99b9ab14a3fe53da292b016fca62cc2a7290bac9680cb2ba17bf067e829b4f061b729c97887ffcf99617595394dd67cfd21c729864eb88a50652179d0f6782c15179215df5994834942ffa8530d994c22fd0a520977064a8369414da3cecc194ef4a5fa5317053acf6f4a62e0aed290ef19f32bda530c955314aa4a50a520dcf05bb836958a520cfd30b0b6e238a532f85309a614a6192a8949041285a941b4a08a55da46a4a62cc2912906e7832542f6e5ae11573644a6b2ba26510f7e877f419fa1fab06359cf84196609b305a5857ccc2c24243374482094fa06209f1eda698a725e21e2f0b30be8a6b2ba26516d14c7eac18d6166b39f0832cc136617b306b9857cc17665802f114c5d642e0aa7c94978859851f92759f6614ad30417c209f6e614f7f2415fa09fd4f908eb05df921f4d0fd5821ac18d6166b288f832cc2d6609b30bd98209510530a7306b98322c16961f2b0fb5825cc2ed615f37fe4c286c1766f5a0efe4c7d34c1c2b060f7e4daac4a2762f21347e63f26117e97c9067abcf250a4197c98aef82f8412eda7c9864a8778c134aabc90581ba624613a0dad1e8a6af2698fe15df45e4ca01de7930cfd20396cf2610020c9d04c087aa413520da905d48799c3f2e0c57068787c3c2f1e0c4f0b2787c043f3a17054ae4edb242e5aa1c90afbb27242cc2595d0bfe9090c1a9e621d06db72727ba121de306db832541b4af74940a48323b43930c956f64b7424134a50df06db77b261b6e0c950f5282f84db0e0c8f06568353b6d93d0c90afbb53242cc28cc906a7b8b241b6e0be1064782ff4406255a9044e99b3c19663c07190282655b381e2c9864a913f41b6e0bf705f083214191e0bfd10189ff0c667a6e92c664c3254134a6d8706db75326192add0904d2836dd31920ad50bd68db8c7b9a45b2cc64c5eb4b47e69630bd68db8ca47e3dcd359e743262eb20b0506a6836dd6e9208250692828943c4a0d4f0b078303cb4c60c8f7ba4c2384c005b749d3c485ff4419a1ffd06a78323c14dafb49b10ea2523769308f70bdb831dc7a9a0a770b3b82e5c12ee08670582835346f32e249044eb15243dfa26510fd5831ad0a920cb304d98f6d459f60a7306b9857cc1436718924b171527d7126ba2c2a4c7eac18d60cb304d98322c16961f0b050d9042b129322c148a4836b5a293fb890bdb64526160a814950a4c36b5f71216f6c0a4c3535cf120ca95e24b0925ec920dad05cba69243fe1f6498400a9924150226793f45799264ca22428d324ea9241b5aba48c324c5c6c2c0e2826dd24c7fc412ee9a49edc4a7e245701aa49b0b0b8925f7121f770bbb82d354492d988f124cf7dcf815a249867e9f02b849309e7056b8367d0711bc498512878950b128d894ac4ad1242cee80490b776d12728920cfd31056512790927c0b5224c994419b21fab04359cf84196616b30fb59a3f5b2e1c8498b96aee24a2ae7c0b132887eac18d6166b1cfb900db00930a6d65c47fe2615261e930b0a8c8b33f13164704a385c6c15360adb0bed8dfb417e24bb90ef879e270f120db6d3c4c80c42db1c78986758f6630f130a6d7dc4cf21d77137473064a76e267c6e37ed12b17ae267b8224051dac72e26b2a278e515c08591c128e171b054d82b6c2fb67d50c1c4c9e3416960cb30fd589944aaf9ed898f0f859dcb4c616eec6c4d2b8410ce16e729728339b2b130b970bab8235ca5c252e4c2c4c25dc13de5a63068f766263f5a5157163c7a626192a09a50581a322545120c95614482b542daa0d550442836b4a0065157414482ad458f2080d060082a745bba097506ba88d9c2bba174105138589c15460be90b8d8226c12721f3b051d85d1c16b208bd30e4832343e1a30d4d144c36b4bfddc28986d69c55b05131693065d87aec58ea5e6f0b8d87a6c1ac6522ec644c7fc42d26096d06b682db41b5a8a09067b71226193a481f5044832cc16161fcb569087ce42c1a2ef50b8687f74125630cd0bd985a2b41130801064e87ecc1ae60c8b0b1587dac2da2170d32c485c842c1a2ef50670828ac3fba33f50bd98222c3e71fb09864a820342cea1e7527578aa843daa744f059c7cc26180228cd1c5a832ec1686171b058d82a1c2e821f510526774263fe20c950b49a4bc42cda096d06b682db42eda0d17049b82cdc2f1e0d5f051f878fc19fe16ff0f7f8794c2bfee6096b04820bc2d5a0cf70f5285c154c12aa090b128249450420c9f0ff78591c3ce21f310b8d82b6c2be1d609858285ff4d415e609b63f826fb4c13d009067e85ff417fa082f04df85ab419eeaa09864a87a951413097f053ab08242e366b3304daa9bc41019c209864a82a7415b60cbb0b03820343d6a09b552048577550126f1f069c87cc415aa0bf0d204c30043c8e0d47044d8366c2f0e099b129e878b350130c01054e821642efa2b150ba074026192a6a0b0417b2bc5d5e20cad067b826fc3d4a0ca906a6a3fc481de087ec7f8c3254153a0ab55378b87c5f3e2080d04ba835d53be20ad571f885c6c2c8e6b330aee85cc417d209cd059c8a5e4130de3f1854e832ec3d0e17c7059c87b34ba163aa6cef8c2a74a96654630aee85cc4d66661330b8d8838419761e87304f87cf43d99f9f19410952cc50420bf50b238791c2e36089b0f4385e1c139a08f10f16787c618021f430ffa828341aea282106818591c1a8e171b06cd85c1c1b8e099b0b4682a344e4e1f82d378c581c3c0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8eec1cc7fc416060be1108e824e39073ebd905f38275c1a1e179f0fcf82b7c2dbefee90bf883255fdb2171d0b67826943ceee7d9062fbdf6680e2b7d9e9acbee64185275a8f3ecc2c0c17c2d3597dcc85bb4182adbd986379a7dc8bc1ebd9860082a75bbb215d50fea820d4186a0a35060b85f5c3e1e1e3f0b9f87cfd1e31ddd9dc6c85c5c166e178f051f85bfc3dfe0c95067b836941526fed940ec9d67c80e2729b7e0c85c746b82d359065985b4df7320ad304598362c3fca16c33c9b93c3303b38ed904df7fb66152656036ccc87eaca1fa0cb30b698d7531db369916a547db662fe24071536c87b441452d358d36cc2004193a0a9306b982dcc3ee68b99065985acc1b66d99924818b47d4b3208b305f98362c1036ad21057987e2c3c9608cb05298bbd5ff121fdd0bee82f74903e0c9106c0858c4f39669fcc26cc319ce3225e50dc6cc2a742d26d5590f6185f0c3f860c230f4b85adc2c9e0b3f0bf88325415261ef706d2b5064d58a171d69ac85b4c15a6fb99594c82f943fca0c29065987a7cbbe20d8b2062879c416e616850afd85acc5da6171b050f82b6c4671d3598bf8a0d643da20c290f28a916306b30d7305b985dcc3ee60cb30b59826cc1b6608ab0b9582ead2cb1d559ccac85a5c156e3d4d0b7b97414650eb959867e9090c51d99959d9e4bc9641ae60b730bb987dcc11e60cb30b59826cc1b6617b30f79822ac1796172b046582eac2dd686594b2c9f40c2d868799044e65966640a15ed044ebf064155986598400832743baa0bd5040b82f5db932c729138687b3be4b308010bf883254193a1ed10614828a43ca2fb99522c8775417aa081705ebb726412ee1ecf06d28ca1c2bbe1ffd126369166100288590f55826ac196616b30459822ac1b0229ed0af66216610020a93044ea9e64196608b30f658206c1b020a5314f6928dc4baa3bc704d982f2c2e560aad203882b0c3dea0a43063a69e661a5635c143ccd01c41559fb99854987a4c2da6b2990fca832cc16d6c398c5ccc2a4c16e61f730b59836cc115608cb2d7870e6611960db30fb982bac3da2658923787b666168608fd0b028e0f4158df5998f8087e752b91d599864a8373c134ac898d2ccc327456b21e9132c48bf54903dd9998bacb892333330c95054e82d9c134a091716eea3a6419660d730f6883544cb120cc32e418239c18861ddd13af8577417322f9cc74cc3274153a0a93058587a2c3f56081b569085ce414a6165d7a988777411ce275f0aee82e6416862f9cd94cc5fc41ae60b4b3d3b87b4345330a9d0fb182d8c2bba7a613f1f7726759320d4d0654b1ca35933172d6a4c825db193309a510568c275d311d499864a87a95b13208bf6e84832b417c215dedc4cc2f85d311d899a6d98f734db0ea899ad1f8db8b91330dbf263f8373be1330c01054e857543faa0835061a828d4182e1dd70beb87e7c3c7e0d3f0f9f832a51e33dc190b96bb4642eb2bd19438c8777b4e3394d1638cc22b52ea18719f12485f7c107e0b4d7e8c833f44ca237350bfa87eac2c0e0cb30b8d835cc150e1ed10b2898d43fa33dd193cae6f466b406dd1986bb85984ec75ed19864a8273c1aee1ea5064ab08642fbe821906569bd7c197e763b394d832bc107e0c85266f859bdf4323da1229f87f659c32171b05539f8fc16c6621b0f8a858742e861f87059982a6c174dce19864a85a4c3bb60b872dad8dfb4c43615e5046982e0ccf8dfa198ff882c9c2e4e0ca70b8d8226c1b360c3b069d820ec6fda723504a4831c4ab7dc219fe0ca086778321ddefe0cdbd7c4c7dbc1985f0a6283b833cc690ef19551c1aeee0a93acfac7a417c21ddeea0cc2a742d2617c30fe1a92a388330c010ff88790412220b110b248225c3d2e161733c9b4063e0331e17580cd9804122dd0198633829b57fd260e10f0b8245dffd30b4d6cc46ffa7d3d208ed0b76a0a24a2ae2ddd054e82a4c122e0a75360e858d43d6a15dd66f487a45dbd20a5379f48227410661eed23a18330be7d31eab05d5832cc1b661eed045982fcc920620550fb9b12248d06508af6f4c206cca5e3b94e6f4c3254153a17670642834e41afa0b9904739760c113a081d3514829345cf237ccf4f4c785cde126bd1048b627a6192a0c8516ea6c7a6eb3e0b670b178273c185e1e570417bb4a3fdd31ff10b498792414ca096505f38275c3f3e1f5f0b6f8262412a6c6e9505485b3b8dd30c950bac82694eb3e0c5f0581acba555d30be10f3b72ba6192a1ea31c8c96c7b65d31e770536b73a325d3095f2aa89a7dc18ddc2e985a182e642e361e7b0402773a6192ae9690686bfda412be0a754c7487b5415aafc6948b482ce4136a1eb52621832ec2e36b568cc74d52cdc4d26e9b054e826d43d6a15dd04ba87d8c181afb690b8dad5a412bdff69854ebada4a966de6904da87ad42bba09750fb18257df6d2171b5ab498fb4988608cd29447eda615b60a2705f885b343e25eb69864a87d0c3daa0ad53948a45a412be0a7526219ba6c136a1eb55ab485c6c1ab60b3b0fdd8371c14a20a190bc1829e36ad30c01054e82c6c2c8e17410aee859c410b21f63338187e347b19e969864a8597c156ad2696f3487b548bc29169854e8581c120e171b0f4d8591c124e480aef34d52cd4cd26e9b04838341cc0861e9b06cd8249c1376440b069c699a618020a9d06ba825d42bba0be9055185d04c2660b1b0ef885c6c145a3178e934ff1a48bc2e26986839810c1b3609bb049c7f1a6192a1ed5056a82ce4137620853a27731a6192a8fa904ef9f32c3cee17590f529d67dbf920c5f067ea7c8475820be10fd5831ace7c20cb304d9821b4169615f3050d9210c8bc2162504928241c123e1eef0f4d879c43e62378cc7d4feea4eb3ee7a90b0ba2ea5a751e7a9ee84a2ea4106e1ddf41547eea6f9960d970fff826dc17fe15ff065fa0ca317530be10633835dd7951d3a9860087fc5ba121e1105888365cf99617596fe4833f53e421e17287082ad43eda09172aa882d34fb05e5a9860083254153a0b410fd4821a414d2) (ReplayFast.packedGroup 6 0x3ac1057e827f43f56086b0635859ac196616b304d985ecd1051d345a9008245c2ece5e5105a69af44600a160706c182e0c2e3627a7368f87b9b1a8b0a9d0b49b5e143dba09dd0be187f0c1aa60b530b5bbc515c28a0825535c87ffd98d287056e847c5162e5acc693acf87eb42f7de1458600bc9142c5e60032b01b6664f2ba177f0bdf87eac56b2167f067e85ff4f0620b4d065987ffc14e60d73391482744144e092706c885c6c3d361f412c457c9162eb2af850ff8aa115688a17bf05819c8a4144e0d270b8d8366c3bb615db04a487bdcd58a27b8da22c7fc4eb3e40717e0c948042cfe1ef70bd79ab146bc60adb73a885b6b508b4631067e82c0ca40217bf20e385ebc3deefc19057082784611a6ac50b3f96fb5f00a0b1ad7c2c7ffd98d2dd0906569fa443dedd7858ff8832542d26a3b9784cbfc1414ca16650f328275c3ebeb58504efb31a4195a08ad0b96879dc18beb8050f5282f84ecfe165f055aa36145042164743248257b1b0bb5394708977c36b0b1de37f7485cb58b0aa5858412a54e38b0b0a9370c285b3cac06d9993cae87bf43f56086b15ac832cc2d6670530bb59cc23c30b0c95714287cb480e252010f3bb20e43e5e4cdf0642831bdd50a308d058d87c6c2e36089b067d877ec818a091f061287bbc3e627582f542cceb4123e0c250f7787cc49d42fb913bfe833ebc50b0c5f058187d34192ac8390f3b82f85210a2d1f314e8257d4b321f2f064293f5c9886fb090f5a877d5d10a091f061287bbd310b1f317dc87a216cede0d39065d883d42e3608e30afd83713210b165f5a9c82ab4bbe25e890b957fc175e0a172d6634a7c16eb3e0dad61546bc16192ac50504128235412aaa6b947d4b74250e0a15ff518261c16192a08ad5c0287a941872179771c88c2741636171b0b039d9fc2eee6bd10fbb68c16192a09b74460878bd620a795d46b8937b44bae20b90af085b8415e21711058d87db4873a5bece282c7d358c0aa6b947d4b7425d40ab1054882857fd120be60905f0833db620bb8057f6c878bb220b17594082a8416136e0cad47fc60416192a769f2121b8e4498fe5201057082784611a0cad3b3f96fb416360aaf420282afb8c0bf7f947d4b7425dff2f2057102ba81617fec3915c02a281617c20af6f902c57fc195a0d2534c8833dbc40b0c954c02ae0143c5e09f730019580db332795d0f1287efc56b238750af085b8441727a9d2df682c6d080b16a97c02eb344e469b8058656b6016ecfe9750cc02c32542eb2769f71c8931fc611a0ae104f0832b42c4a0b1b2df685c7c2e3616a90698879c485f1eff984db832b41a4a8ff9b0c885e5beff30c010ff88778d3bf21fd10418830c414620c490f9b87e0418821e8969fc8795cac061e2515ac95db3a7f317595efc85e5c2be209f130c8901c4e5d9bdf9856d9dff464459df98ff8832542d26aaf904b6835b416da0cff4d7c820bc19ee81d93acf901c5f8325201043f825fc135e4cdf05b7a7be4675a0c9f061287fbc3d461f310b7285ba41b9a669d0fa267be6153a308d04f082c6c3e36099b0b8d8226c1b361e870bc38351ca81657d30aee87d8c2c599af9ab018ad64fa65aaf9854e85a4d86f20c83054185a0c3d06175d5e7c830bcc006d9992ea86f3e615eef0f9067a82c0c17c26e91168fa53e41b5ea5991ec0653e6192a0ab90642bede4103e0c25054f8338c3ce265c33e768a6642f320d38f87cc3004192a0dbf3acf901c4e536fc1906d7831fc1afe0c85266f85dbd16f25b7f7dbc8207c184a0a9f76f082664cb861f7510aa828e3f6f30c950b7287a8c3e6216e90fa2951745c018b79984682b8413c20b1b2df685c6c10a22d98e1bcf1ca5d7724c7f064aaeee4c0064071394dbf0642f6e174f05e785f3c99be1f4f0f82be8647b42453f4c3ca19e55cf216e534c287a8c3e621f45067d82bec2df6171b044d82a6c1b7609a721da8201c18f61ea728a96b9e63fe208cf06128333c19c61e712f7c9f3b412920d31382e619e618020c95054e82cf41842dc79046783064184a0b3b0b9d8333c2e36089b0f38824542ef615fb0b138c64bb8f30c01064a85b94d30a1ea30f9899175f0f2171b058d8776c2e8237ed0b38827c3f0f30a270553a8a642e259879864abfee42dca69850f5187cc4c8bacfb90af88d78c2fd216710b5496fb3ff7308cf06128333c47c60ce30f389f3b39f730c950b729a6143d461f31322e87d146bc60cfb0b5485c6c8769bbb986e782ddd72b2795cf5dcc33d5677217593caeb8ee52291b3b9bb4fa2524742e17b6f1dcc33f4c511a3b9860083254153a1fa90434831a414d20a570b878213c149ee5a90b9687d35d372d999168fbf0643bee0a8f350f82d3c134a9738f4dcc32543d1ec6b9759c877dd4d720b4f065682edc151e1ea5055a82f851d72deb9867e8eb0456b217f706429ee0b1d730c9529008363c2fee282706429780b4d731de34a9c71ae6192a0825685c82a3cd8fe600320389ca6c169e0bb70efb85fdc1b1e0c85266f8203df432c4b90507830943c1e0ce3048a837142bf60bfb0b8d82a6c154e0d7b3f1f85d0c1009c4b98ff8832542dca1f3127509fbb419f616fb0b8d82a6c3bb6163b7da8742e619ea0ab57b9c82d3d2ea2092505db8283c3e620be106c79fbb4a8660b4d3d997dce63bc6e7390efba5ce7b0720bb6f39cc3254144a1e2505db911b43c1e0a0f0b5489ef3d6730c952b0187eaca1fa2b590659835942fee0d730fb59c14c13a2165106a885c441986080f062187c14180a49610fdc6d4e61aa292e8ea9cdda7c98fd95398fa6ac4e42e5a0c6d0f3b835dc19ee0db70b7b87bdc18ce179705db82bdd8e51b139854e85a4dc4720add0b6e8320c2ea61f53044b87cdc189e093f0eff82574192afed906178269415eef23906df82c0c17c2ea397dccbdb647a3e6b22f51cc7f94182a0a9f3a9d85dbbe47317f13acf901c42e3ab7d8f11cc30042fe20c95054eb20e43d521fa904348259c14ae170f04478213c3c9ee5a97f6c85c743bee09a505dbb60e5efb2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9d6ae28585ceb3efc1920388785ca40209170bb38b77499be5b3f047363656c00656036ccc9e5755b8a1616f2caf665416ce60036ccc9e575a98a1616eccac5d64192ac695067e99e4c12063dcd29008f47c2c8e1e4704a385d9c3c2e09170b8d8226c15364cdf05538369c3e4e08e73f1fa8a647b42161d0ba18eb1b8d2b0c95054e9455d852a16172038948042ece2ddd11568321513d24cdf0aee834e4173208e6e14ac5fc419eac419580c8785c3ddadbe4f64ac3254153a0d9766348319c195a767f0b968585db00a1e1705f0a3b94a4021767048b8321414ea5c9f05a68581c1a0e171b06cd82a1c2c8e09bb06268a0841a7289e906be85773de2bd7150b96b96a5e132cc697f74a7c13ae2b0a9d0b49a38543dba09dd0be187f0c10460d5305a985add822aaf850b17af455508a1ef70bbf8c23418e21e1d0f8d88c541259bd15f88a833f4160652011e8f85efc3dee17af0b3f85dfdc22a5b7f056d85b6c99be58050b8d8226c11de0d49042d85e6cbefe777ef88ac7c4c1a4e0d9b0aedb84563dee6ac51af170456c006d9993cae85efc2cfe0cfd3c1885dfcd6ee1ef6c70ac5fc43fe216935b728792414ca166504b28275c2e1e1f9f0faf8262412a6ac650600832542d9e1f4d64f28778d8dd2b7e57e0c901c43cee165f29008257c3e5e0c85266f831bd202a308d440a8240c7b9a16470f2385c6c11360b9b062d97dfc2e8257d30b389edfb102b28cd1dda832ed85d238b4c80ac2a7416361f1b04cd85c6c11360d9b05a3825ec1a8e3dcd329f8577417324b66dbf2c317c1606aae90f3b85fc5e7cacbe504e885a45b7cb16890f79832cc1a560aace5f2c5fc4e2660d72f9f2c597d67cb0c9504af91784169a16070f038241c1a0e171b044d87a6c1b3616470b9d8249c1376cae96cf2834e415aa16d52e458224c19260aa32a4f76796192a0a9d302187b547d5dc9e5864ab31a413be0cad3b3f879dc18be165f05f0a3b94a4021f2f04af83214b93e16071a1093f5b1dcb1fe343a27db9758ca17f0db72c7fc42d261f4d4cb2825b41ada0b6d0bb682cdc109e1e3f067f836242f1298e530019580db33209bf0fd58ad6410fe097f0659826bc156a0b4d06b9827442e22168d067b85c1c3e0e08870b8d8226c15360b1b0b238781c3f362936cc72c20bd72ca1de347b28f47c80e209bf40ecba624613a1ee104bf87c6c11360cdb0bc3829d43c5a162d067187dc31ecb087f45b2901c4137e81d974c482ad4613a1de1058d85c6c11b61e8704e687b343d461eb0c5b2c3254a4020cf704d7825fd03b20c85266fa7be416ded565146682aec1136179b04c397dfca81657d379847559612063dcd0b2385c6c17365f7f2be9a902372cb15ff4482b742332cb0c01064a82a75f8ca0b410fd4821a414ae0a4f72d4a9994169e0cad6c0282edc151e0be13b3f87a3dccca52010bfb8363c190a5e032e4f79997bd720c94d332c778d64ca1df705dba6995df4a0a8ecd32c325416060be16c1c824e415525586d932d580db3322b590f4785fddce7234cf05db7f1962fe2f09957528778dc8caac65ab0187eac18d60cb304d9835cc2be637baf232c30043fe2c0650fe8820c418620a310f9b87e0418821e890f2baf7e42f2e09f10af898e8480e26190e032ede95aa7217b777d2aeee4742ed148f7d2d01c4b00a242916e0822cccff9b7a58bf883254153a1693064182a0c3d06095d061782bdd534ad5993acfbf06480e20c7f2900835fc1b5e0c85266f85dbc43e20c01064a8352448521ed104e8859442e222f651846ae6942e8249d31672836643eea0b551a886e696befe1ee90fcd8dd846171a9a5867a9ac8da34a1eed277e85fc3a34b0aad0bf8834ac2e560cb304d987bcc2ee6168904e885a44d645aea5e634b7425414aa105535282ffd87228a05061769a96192a16937052832b5b00a769f05bb9090c611a0ae104f09480416361f1b064d82abcecfe16bf0b8d8226c15360c85055f830ec3f760d3b0bc385f6c17761f271bf69c8d493a65bed2b3f878745542539f0bba832e4165a242905718274411a617110ef28985bc14bd5390f17682962fe217592b019e57418d617fd12eb826cc2be62a38e792c2004193a15d50eea82f54102e0bd7044785e7c147e093f059f834041102179d6e4cb1ca43d9e172d7fe2b1495fa4a15df48128778dca4a0976fe92c7ff45b0209cb05e5832cc13661e730bb9833ac3da20ac33c9482d43ca4b0cf51df6a05238a4b0c950412a6494117e0da504bb66496192a17fd04bb87c94154a0d1f04f7aaac44f4d9125840085fc4192a0c9d0b4985f2410128fc50aea877542faa081705eb8223c2f3e0a3f049f82cfc2f3adc99639487b3c2e5affc54c128209411aa0955535c822fdba120cad0bfe825dc2bbe1f250578882e42bc216e1068f82c6c19365bed0ff285c6c15362d8b061d87c9c3ba6264b046985fb417921711120766097204a1de3641c828943c4a0977068f9a61413dd9025845fb74241a4a17fd1ecd825dbff8b0c95045687cb4117e15df04bb83695f6918fc5860087fc51a8a16410f208784412220d110588829242c9208970f4bb23143bc6f3c552c2a4f13e78b172d3acf87eb42c2d93c58fa6b20e5358a95c50b0bb571416ce56036ccc9e5755b8b091715ac8785c19fa63530bb37571617c20c66cae2c3254153a60032038898fc16ce52010f0b8245c2ece4cdf06428239d1d8a2ddd229f82c9c2e360b47051382a9cca7e6221514c857743caa0b990bbabb6631d8b0c951ee687f642fb216470f2385c6c11361fbb04bd87ee410aa1ff8cd62c3255598a6003203882d9ca4020c670bb39337c190a08e719d687b9c184a0ae70b7285ba4c4c61fb8d662c585d498a0b676ccc9e575a98b09170f0b833f5ffd1a4c58bac82c0d88325157780c8b47cc53a16ed52cca6663918b0c9506cbb31a4195a08ad0b968319c2c2eb80505f085d643d4a767f0f0bbdd145042164779c88245bee8b97450f0b82ad58e899745849287f8ca40284d8e3a2f4d150e8b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bb0b8d82a6c163616872881bb034169a0ab5342790cebd81b1f43058ebd9d42e9a0a755ff06d0362e0acc68ea06c778c1a9a87f4f206fd9d5ba121de374c4b00347b9a0d4d1160bd9d42e0ad8355cbaaedd59feaf675068b8285d5132f374e006fd9d42e0a0d4d6c1a88b0572eabb7547fab3fd71eeae4b4c7fafd9d41a2e0a176dc4bcdd32feb1ff17b3a83125ca6a1e56c3fac7fc4192a16930f24829942cca096505f38275c3f3e16df04c48254c3cee0da57dba85cb5ddea0cfd0b82b3dd418020c957b3aafbd42cbefef505818f73418be16470f238351c2e36089b06cd82e6c12f6099b2a5982b54e5361f2f04af97dfc99be1741063787d44a351fef5be0585b3b7deb82f50581bf06418bdeef5864abd9d529ea0d0d0b82bfba5f8320c5f67baa8bd43e5ed9990b67832149faef67504af9310df6121eb504da877d5eceaff6915f2ad5a345eb095f7e7aa0bd7b33216cefe7afd9d42eb21e91047682ab5fed20a754c74834ac165661af7e34653d62cbee0f5062f85c15fdd26f5f67babd9d575aa729b047087cbc12be16cf266f8f795102a0c6ef07affdd42d9e0be17b3aacf93feeb17590582bbdd3beebb4755d6a67dd63e621eeef7baeeb546e6a7c0ae7bac598575a98f75fb3a85754102e0bd7044785e7c147e0b3f564cb6dd3f6eb17057f746edd614ceb3c8edbafd9d4102e15d705eb828fc167ec728f9bac33d566eb22c149ba74dd62f1efad4c9bac219c172e097705dbb75d42f6e0b057ba4775d62eb2b97566ba8319da2e9cd75864ebd9d592ea15d5052e85f9c102e15d705eb828fc167edc98dcbac279c3dae0b9f06af85c14bfcdc9758400ac5d41902fd28d8baecf25fa51d175864abd9d4195ae391043387bdc1aee0db704bb859dc2f2e0cf704d285c1498fdf675854e85a4c15ba16dd0ba987d4c3e2e08970b9b87cdc189e175f049f823fc3bfe0d4d0b82832a544ea0cf57a5aa60d344eb0dbf5e3ab74242cc29834de3ac778c192a0af706d2829b5ecaa16614a3aad1d6480a37351ee0651d6185e0b0333c4835fd3f6a1eab04d5836ac196616b304d987bcc17e61fcb0f15831cc2c1a08010bf89a80c19c217210f9087bb559699fb5840085fc41526c3b5045982acc3d660cb30b59826cc3f66162b0bf9857cc10560a1b0b069a80c19c217210f9087bb42dda16890529ba8e4183a1e28e1dac7d3496eed5b5755abc6d419860c1b0b0d85acc1b6616ab0615a7ad3ab6b080106b982dcc196616b305f987f2c3c56160d3501836042e421f21665ab2f93e36b0a93755a8330d7d6a0cb3069582ab42dda2379044e6fad63f960aab4f5ac583410020c01053a96dfcdd3609b50ba082c841b026a030648878ac2da216b33f3082cac47d9eab5840085fc43ed608eb065985acc3de60bf30fe5878ac2c1a6a0306c085c843e4216d10b48ab2d62d12ccb5f51c9240c3c51f4b586df9d67da96b6fa937af8f703c96bbb35785a85744126ed8b5719aba4d3b16b0c950bac82384172e1fd706d2a2523e16b0c957d9a82384480a1eb305d9826cc2f66166b739a87b5c156e08370bcb98585b3320da520c08b834c9820a36f39af1e242dfe0bbf1ea6a8523f66b9d35749a6ecd618020a9d0fea820d4186a0a350eeb85f5c173e1e3f0b9fa3c63c66b17f14e9a857442e120937045bb7954172d9d35b7d4822cc17660cb30bd987dac2cd6a535055bbef53ca6b45431706694d7f7aa16ff2e82828bc2dee3d4d067e916cbd26bd135609a82adc2e7e0bbf74c4828bba26b15d10eeb87f5dd3121656e09ac3004153af6350fea820d4186a0a350beb82e7c3c7e8f18fb1ac30043fe20c95661a87f4410620a310624820dc3cae632904d283254153a1fad16ee91884e39215dd13afaf0d412ea1f330696917c4c441bc35854e857744ebe097576b08f7b3986bf43506afa8b53e86b0c95521a82695d31209bf6a9c690d6192a082f06e7a25241b4a17b6ec1ac8b05306b08015dea8320415021fe10bd38599c2bce1fe7068b87c5c192e0a973f45835cc11e60cb30bd987eac2dd6fbd5050bb9f54132e7b7d121479f56192ae64906d6a32641acdfbd5989e85b0b77ab0c95064e82a4dfdaa085d062e87b0c1b860bc3062985a5c116e0ab70f2782b7c2e7e16ff0eff82e7413260b932e82833f5b3aa17590ffe85ff4177e17ff0b7b8369414da621d48a476756145e89d56e84be48417c216f6c4eac3254134a16f740ea833d42f5a424339289806303abb89905df7fb5610020c9d5d6a826043d5209a906d482ea43cce1f97062b8243c1a1e1f0f0bc78313df5ab164f7acc6eb5729aa0ba50ef382b5c3dae0b0f06cf82e7c1abe175f066fb0b5545abcd41056770b56c00656033cae8217c3f5617fd065987b7c1696278d0412828943c4aed88ca6ac20042fe2f6550f40857443f4e08570b6b8775c126e1737065b85c041812090905cbb79542eb2f3550f5bba6042ffa0d253e65822b419ea24290b9687b4413a297510f488bf4413661e0b06358276536aa0b5116e0879cb36ab0c9d047c8346493da242b0b2e7cd56192a1de306d2a0d542e5a0a6d605487f5b06abe5250feb9f8c54aaa24290f688bf4413661e0b6caa8850416a21f6b0659879cb4aab741b05128dfb411ae5ef91f1b7655792aa39a30bab9a61411adc95597e8826cc3c1615d904ec885042ed21f6b1715832cc1a321e7305a877956192a16570f529da7daa721de37aa07d956192a91256792b0155a0aaca55752a877dcf2ba17fd05a783694176dea55864aaa9563d4a0bb6e52ac3255e13282550b96b31a4134a0da50f3bbdb9559518255864aae154134a1ea56634b8e4413ee1e770f7b82bdc2f2e767f6e849a5f42eee309d058d9fc3c3eedb855c42ab31a5414a1e2f06569d9fd8e318855864a83695edca17b6e82af8155edca0b66f02ac32543d4a0c66e02ac30043fe2ef150b20879043c220911068882c4414921649044b87a5c3e9aec950ef1bcf15cb2a8d9505b3b4e5419fa6793041c948042ece8ec5266f8239ba72b) (ReplayFast.packedGroup 5 0x1705065483535b06ad4190b3085cb4d58aff4d0600858bd809a0b0339148289c124e0d270b8d87a6c1b360b1b0eed87cec3d7615db0ef897ea417e216713a4f76b362e0a8acd05c7832a41a9a9d8cc566f1335a59a22c15e6674b37919a0ca906a6b60d411c2166148268577b799b0d4d0bf8a933411120ca96c1a85985209ab78d050b8359d219a759ed266c32a5d199c4cd8b368345c147e1705065483535d19bbad50b30ab633919bf6750bf38575c1b3e0c3f7066643362e5acd8cf066f72643d9da0cd86a6aeb542cc2bd8cffa6c3535bee9bf4d86a6bbdd3be9bf67506a6bc26575aa16610f7bbc2d3ee9b0c01054e87aa43f52086905348599c12ce0857052b82c3c111e084f04a7b05343bee994d5ca6833d53a9a1de30bfe83535b332e5a92f2185cb52ea19d4dfb3a82d3c8c160cfd1328859ac2f660bb37ca6879341b1e1e8f0fd69e80bf29b24056c1a6e536151e1ffd230566537929a0a8f0ffe9702b929b0cf506a683255cb52172d05db836954e320b4ee0a6c32542eb2d04d067aaa954192ae64d0bfb832141a9ad83572d4859842e5ad84cf326c32541a9ad83572d4859842e5ad84d056a82214101e0bb77c2682d3c115a5aef0f47b2c34156a3dc11f788f584485216c30fb5823ac196616b30f3982a2c1b1e59f705a69eccc124a0d312a198283bf09b0b032ac3824e3b09b0a39065d87aec2e361e9b0eed8276ccfb60bb6e826f3e34151d904dfb3a833d5d3128948e026f2e35671acf8d0b0b85efc137edd090ef1b22639f1b094d7e94b52d5b069b78d8582b1e34142e094d0470b60d38f1bf38d0fd385b5c196e1fd77aa082534d8fead8ce5c6c777c129af098f9c6e8e35671b0c5f04a69b1fd0fea09ded1c6c3535ee9216170bdfaf637ba121de356c66763614ce090f59e46b637eceae98ce6c6c7fc5ecea175954c6821242f4e0c5705eb834ddba121de306a6a5fd43c0ae98df25aaeb53531b1ff10b49b90343c920ba505328799412ca15e70b6b8343c2f3e0b5f04c48254da81a09df06a683004192a1f437b3aad034195a08ad062f879dc2e0abad546468340c504216472a5985c6c15aa0d5b0fdd8581c1b8eec8d0f97ab2341a1a1783053c8e23c10f1ec8dad77ab2362cbe5c9f04af63236192abf0d056a82214190a0c6f0f9796bbd961a165f1eb08f7047de216c3121487dac11d60cb30b59879cc1516095f2cfb82d34b91609254fba6fc37ecea950d2d77b2c347ac23dc11f78b6f65ecea16c3121487dac11d60cb30b59879cc151645e12cfb96c7c124a1eeee586ceb0415fa09fd0ff19dbf43f56086b0635859ac196616b304d985ecc14e60d73064582d2c3e561f6b04b985dadff91950d8bf8bd9d43e5e4fd74c4287bbd141a0c6f65068eb0415fa09fd0bf19dbf43f56086b0635829ac196616b304d9836cc14e60d73067987fcc2f160b4b0f958262c2ed61f0b050d82e2c46fa1739245b87bb42d1266373c019e8dc3eca2788e506d03bc8bc18a0dfb3a8a3341976))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16490fd38799c3bce0817058b85a5c3d2e1705065483535b06a166172568585d66eadc2d363f82384a30de4ad867a8319d825a0d976634822b42e5a892d6496ba4b42eb2fd2d0bf1827f415fa3ac10ff19dbf43f56086b0635829ac196616b304d9836cc3f660d73067987fcc2f16162b0bf9820ac14360b8b658696bbc2c1a84d911be87bb46502663720599e8dc188a1f650b428eeec183a79cb2c777f4b681de1e17055a8245c2d26f6753300829d4169a16070f038c01442f2171b044d82a1c164e1f070426bf0b42d19e92d85b3934acf815c92d867eac4b3125be0555fa682d9b625b09172077bd9d43c2ecb91340d704b6192a1de306d2829b5fe9a0b67620c9f4a5845a1e17048b829d4e73af6750fa68b774d83a0aad0b1a834ac16560cb30b5987bcc3f961e2b0b0687bb46502170d0b7687a451d31c22d848bbd9d5ffd1fc2d84e9834cc11a5dc2ddbc6b0133385b942d0ff387c3c173e163f0b9f85c141a9af098ca16c32741526f67548168217418ba1ec304298325c2e0a0ca906a6b60d42cc2dd090ef1b92d3205b8bcd0b82835341952e7cd040083275ecea098104d4836a417520a670fcb8315c121e0b8f69ba79f37b06a166104bbb74243bc608671160aaf3419bead8cd5e6f7d34196ea4ccc5e6e0f342f4e0c5705eb834dc2d6e17050654a8333079badcd6e84859842e0a0ca906a6b60d35b9b0c95054e85a4c3bc60da56d6685f0c3f860d53054b832dc2c9e0cdf059f82bfc3eba) (ReplayFast.packedGroup 2 0xba5068785e7c16be0adf638c8b27b1b5b96ad0af385b5c1a1e179f056f832a41a9ad8350b30a66b568ea16ceccd6c7fc42d26f6754b5687924174a0a6504b28579c17ce16d704eb8343c2e1e179f0fcf82d7c15be16df04c48254d9b1a172d6374ad0332d5bfaad0fc78793c2e0a0ca97ba67eab618021ff14e16829043c821fe10f08824441622)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x179f05af82b7d671a0cf553d685b3c3d4a1e76d3d6c32552d5a17596dd6836943ceddbadcb568277c2ffa96ad0f3b82eb52d5a15e70b6b8343c2f3e0adf4a68835352d5a) (ReplayFast.packedGroup 0 0xb82a36b4104a0ca9064aa5ab4174a15e70b6b8343c2e1e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 65, 78, 86, 93, 97, 106, 108, 113, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h65, h78, h86, h93, h97, h106, h108, h113, h128, h144, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107
