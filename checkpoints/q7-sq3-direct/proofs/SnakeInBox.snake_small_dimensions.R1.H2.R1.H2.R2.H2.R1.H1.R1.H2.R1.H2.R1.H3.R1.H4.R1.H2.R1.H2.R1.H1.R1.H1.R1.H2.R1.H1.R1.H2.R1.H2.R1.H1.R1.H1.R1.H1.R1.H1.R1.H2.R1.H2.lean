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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 79791760605869319544422404)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 81000834017453136196747268)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120295719893919480815894662)) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 88520954929301) (leaf 88520954929289)) (.fork (leaf 101715094446217) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 14698143899) (leaf 10403078283)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 88521223397517) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (leaf 122606352326811)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 31338833158153) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128104447402149) (.fork (leaf 128104447402121) (leaf 128104447385737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 97318524477583) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 64325524299827)) (.fork (leaf 64325524299813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135801968418967)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 128107132035271) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458639373) (.fork (leaf 100344827885064449117683724) (leaf 130306960662733))))) (.fork (.fork (.fork (leaf 121510062301325) (leaf 130306155323533)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 122609573945543)) (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405666967695)))))) (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 140244250521373594172883088) (leaf 1744981))))) (.fork (.fork (.fork (leaf 134704470319301) (leaf 134704470319253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116164807) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526963769417)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 1974385))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 66528306044981)))) (.fork (.fork (leaf 68727329300533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66527500640313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 141303956283625)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (.fork (leaf 68727731888189) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4358443) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4227385)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4505993) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4489649) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4489681) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4506085))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020)))) (.fork (.fork (leaf 13825564750) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 14698250284) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 1925235))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa0e2d6c21480095205496d5a214b81cf40eb603c283c381f3c07d603ed163990af25af2079b2295c773c1525b56889ae2d76a14b4773d6ad10fb88bfe2d5a23b9d0b5c5ab4473d03ad80f0a0f9e03ed116500b2a5ab4429701e141f3c07d603ed131c4f9356ad11cf40eb603c283e780fb404a902ca9583510cc5acc2b8b0f36847fa3259ae6e5ab44493814b80a640534073d01cf81d6c075c03c283c381f3c0f9f03eb01f681f6c048c032a16365169c4bb1b02d5aaf478f83c9c141c04a9b2ef0401447fb687108240827043f8221c0888044604930397c1cce0e7b03a001d181d2c0e970507012a40b2a560d443316a4c1d0cd7666d0eafe340870e18a0af207316d2081d35963285a805a716920b4925a4b44d71697d18fc05fc02fd041ad18fe2fdb06afa1ac10d6286b24334833580cd8066d066f819d40cf20cff068f0351819fc06a0036101a38b0d2bdd60583136412fb00b770814aec6466803b174288a29bc142c9bbb42e08d39dee34f7001d0e856a03a223259ae6e201942b9016581c0c8e074a00a4f411b1c06c8038501c981c1e05906d0f8b16839b2d4b1a07c17e6d235540cb2fc1cda0e88bdc02b9b83a1d89d2d8160a928c7b0296816c8b2fe07366608a94bcb4420e8743a2215c85ce6d737059785dd85c1a85aa456301a950d4c8669066b033dc1a7e0d47058302ddc20528b0e45bb0225e65c41d11ae6f2ffe0cb806650cb158f6b2035a14473f83c3c0f9c0fc607e7028380b2b321e0b92864a6b9b968110ba005d1061b819400e920a0e025481654ac1a8866242ea31eeb49d67a0141c05950254967cd080085c96b9b81030095804ad025701cc81d3e075103c201e3abb2d583510cc0774242ea31ec0e6010682cf521f66c6d565f50ed3664ab3c08e5e03a881d780eca0ed60507012a6cc15676890ba88660507012a40b2b58360a9285ca464b231ec0a5a59ad461f030fc0caa074a03b483c980fb207e603fd02ebc141c04a902ca95835982a886605a70a354b2fe040147a3364050c0c2513439121c910e4a8d8e06cb81b340d8c0dbb06e78375c1b7408fb52bf011f911ccf92e141c59a843c7012a40b2b6372b32259a50834599eacc4a12a40b2a560d421c02198b2083eea0b2a08fe6cc9212200952560d443316410b1ec0742439ab6611f35c12a6cc5c2d980e8a07e20507012a40b2a55ae443358daab9b839f81d7407cd03f0d98385a758d9a64e8f3782ca956b910cd637a0b2b5df60b2b5deeae6e05952643956b910cc0ef7ad0f040142e52255c12be04b00259039980e68075003a901e180f10079003ca165041df6d94c2ca7215e4b2b88c7b05ff01654999a4ad3584f02d3a2ba55cdc0f2cb41842fc845311acc8cde03371653d164e078d478ba2d7d80bc5012b06c1e2917fed062b292078a45ffb40e82bc816540a92cad345a701db90a5a4c720f2d054944d7164150af2552a02a4b64cc1dfc850902ca9583595a6886605a7590d82a4a1654ac1acad3443302d38b21a855a028401e010edcd90f03cb216a07bac0f176c34815a820ee11ef086b84a10186c8d6f435c219a419ac0ce7034501e3577cc8596199ba149008ca330a0f0506061c3504e4827121ba51bae8d8e06cb836ec0db836f90edd58f90f15573702bc9232e4a4563a4b1cc58f9074303f780fd8485d463dcc8982ca1297dad2b58360a0c58f143a12165008715836b1ce8e5f075b01da41d7ec15742ca0fe36c6d43eed0b29321eb1c487d142ca0fe34afe01f720b2a4977074303f7890ba8c7bb1b5073203c249e6ab9bd8cb847fb5cdc135c58ca4248039780ea2075e03b29217518f605952bfa2281cad2756ba11fe8c966c09a249c0a5c05320533814d01cf40eb603c283e780fac048c032a160540fb885950200a1525185e57372c0b216a40b5007d14773a2838ab5cd8984302842091c4cb34a46c7015680daa0ddf070301c74b1360f4f6c4d21614183c04f24f1184f09eeb03e997c9c1f520a92d87e42ad014200a1207b147a7af758b0d20fa6486b841dc23de0c364942035bd0d708669066b0339c0d1407d45df321658689c8524aef957372c2a2f758b0d210d7083b847bc9bdad737061b24a101ade86b843348335819ce068a10f42ef997c6c05241eef106b42fd017f018fe2fdb06afa1ac10d628d664334833580cd80cde0339019d40d12069606a7835bc0ce80d6e93ff08fe6b9b83d3d75f8508c07bbb60a00f62d8294835a17e80bf80c7e17ed8357d0d6086b14359219a419ac066c0336819c80cea0679067f834780d2c0d4f0346035b81a1e06c2034705f60139c3b4445bb82459763230075d8ba29bc91e4f7010f455cdc2cc486e946eb236380d9406c6070b0c089b036859602b50f215b98430bc0b8c57370597215ca1ff4283a58cc31ec0b2b5fc2ae6e485d463d9232cb002967742ca841a0ae6e0a0e2b06b5d38aedc57f96b9b81d140e84cc8aaecf5737050701654ac1a90682ba715db8aff05778ad27573703a281d0991db5d9e11fed73702489594c753c23fd0a928c964493814c814cc0534039f01d701f3e0fb60246019501dce852d2bb7a2d38af7685f9050715de4080285496b9b95ef81f4cd7bf4303059dd0fa28e264713a1c551b1c06c8036681b380de806cc19a5215686ca60f4f43ea2fef87d98082e43d8a22bd2b14d03c79b55e810c0c4c1f0fa305496b9b95e510b0a0a0e25dfb307c0fa2d7792bd103d3d999a0f3642848ebf0ae6e07d45846321bd15ae056c057d95cdc96fe14fa96ad07d46bcf9333479b55cdc135c089702dc016a996fe057225c621a950d4cbd61963f0fa66bc181f45141c4bbf5f5e95de4ae6e55ae5b29810e01e9e87d4479b2fb3029ee54080f63577f079b210f8ae6f4f9a135c0506aef75716ab5d08cf1eef55ae4aceb40f843355aeab9b82ae80e80075e03c403e780fc407e6264d576d85074bbf839949e6ab9b81d001d74075e03f101f9a538c15e420d15d921e3d56be0e60074e03ba01db8aeba0ede4283497784d715d38aeb28731ae8b05c96b9b95d25157405d2073f01d001d74075e03f101f9a64ec1cf01d6e07ce03ea82839cff41001ae8c840994bf49e694bf05496b9b816a489c68730077b81dd40eda0774077303a780ef2052c05073f8c82e5232590bb40bb60657032bc1d1e0748076703b3c0f220fae03f201fe01ff605950507012a4ae4485792b4bd60c83f6b5c7890ba8866ac190c7b02a4a1de90a5a05b22a9ba2198ae2894044ace907783d0a181848f287f56b7e2355d0d5886ad4334833580cd80cf7033f034fc1a8e067105830100111fcb015021ca2138109e0b77ad350400447f21929adc2866843352335d0cd20cd603360337c1a8c0cfe067d01a800d840b06180a810e5109c084f05bb82dd8122c86526715817044a3c2cbc776856d52b5595b1d0c3286c146c3233580cda0d560350d6bc8200219d50cec8669066b019f81a7e0d4705830c054081a884e042795a669f4c1929ad5606196b5f219a40d4a05aa05bb04f602e4434fc0d540b060200210050ae43fb61b2ea15b0105c84260206ac05508920d47445b23358433e06a62df10400447f235bd0d708669066b033dc0cfc0d3f06a382c18602a040d44270213c116c8896048b338ac6048251e0fdabe6b52beafaf483bd59b8ad0e88ba03b215a34acc7592e0a9289ae021c01d391d7e852d929105496b37a10e028088cd74337219b019bc0d662b39a3adc0ed40760474f28684999a052d10300583941921d8a91e28ff603f72595e4a155972b25c10050b948abf02b0015840ac40ebb075f01f381f8e0fce98f108fe6b2e222e8121c076403b4154f43a7495f50cd0866e4334833781ade0d662b2921daaaf7cc2a0b07557bd1fec282e43d123bd92cae05f966d156452b20a1da81f9c07ee646587a2845d03aec1d7ec8cb1d4d040142e5358dd157e056002b0815881d7c07ce07e3cc788200a23fd0a92d619445f8118008c4049103b023a9d4a62052c02a4a172916be1776108c0938c17749f5c2b0f215d0199e05a551f4211182e522ee93eb8057421ad96f7ab0ba1f56ad141525ac24852c246581fb272ac15250f40079d64a4214b476f441a00800d5ee42048102810fe0e5e0733039e81cfe0745074781d240e94345f433aa19e10cd20cde06af835d8abde07426af981d315f6e4a120a92c93302d69326039ac5e4461b415250b92864a6adfa17400ba20c37030e818780ca20e9603b401da81e4e07da07e703fd81ff605ce032601938505c85f92ae6a26b817fe0bfe03f723ff91dec852d02d90b8464a241e89ab90485d6127a10f877b415250a580ef66ae0215e416bc30901149a601a64707ee820021725ab5c840c04ab812b0095a04ae073383a7c0ea2078403c283c3c1e3c079107934cd7aaca214b81cf6075a075b81e180f9a07ce03ea83eb80fb255a120ac879a98008c0695d4e87d046afa2ff80cd20fb7434b058f10a4005220523c8db8200223f9aa6e8817045d0397c0ea00eb6075d81d901d9c07690407012040908074e6a9ea26b8aace0ed76065a2ff80a4a34cf42d4015e425080b4e045ba11718ae8889708bf219b01a0e06b1026e355b008ac907619cf05c9427c013145bc81a84174d0549463d814b4aac08b4e02d912a0475fd494c1d7ea31f2aa904a10116e917e43360341caa9a1050422b235bd0cd2339e6c1685220b7ea1d614fbc763eaa9218b307572a1943ac445f90cd80d0704dd2137120a0896e06b7a6a390cd204c50673845682a4a3a9914ae3e5b272aa31ee0abc1525a48852792a80b5414aa52d52b077daba9d17fc07964296876e82a4a295c3b741525990e552045a712c650a58052d077394ede54d41525aa1c852c052b92c6589c6877c477383bdc0ef40e9e1fcd921755f4a0eee4b90a1b19787e3bbeaa104b19694103d1d0b523f9b98e30549429694edc76f5540ca76e1cda0a928a570e630401447fb51ed104c0827044381110088a04460249024980e900e9705979526d18f651e72a69b53600e6cd4e542fc8c9e509c020120737346e07d981ce20b94d1d507432f9ad983e23800743a80480e888e6e4bbb0fb307e6c1ce26002301a66668ba9da3b43a1aa99a07365800933345d4ed1951d0d09ae02a4b52c50bf232794302059dd40241f1707132389d0e288e6e4743a1d111b1c06c803650fb300e54072d072781ce17e3ecca2085b82e18185c71ae0a9285ca5d51152841d0ca3801009039b92eec16a8028492f207d980bba4272a133839c423f90af24c11660303a1d16ef4fb60a9285ca43a6b2c650e6285a91fcd82d381d0cd00d4743a10f8a7702012073721d110a1205721f27216581c0c870546c701b340e140e26037601645210404e565e4017d45dd551d5169c4ad3264392c65977f41f20b948c966a1c22edc0bb80c3e061f818800caa0656076b15104a1f48f466a2f344291dee8fee4b10a11c4170e0d8f4a8c05a4aa23a17e40c0c20120f8b83f791dee8f5e47f323fb9a886bfb6036d236d97d98280646c701b200f7084950368036787f7cfeee191e87254366836e81deea8d531eb300126668ba9d1fbc8fe642fc88c1c1fdcbbb51def08fe447fa3259a76c89270299029980a68075c078703e7c1f5e048c032a14c6808028549479b22cbca7928c7b25d8b4fd9983e23800773a3e99402407d447a7a14247d9807b16a0205884a81086040b3ba38991c4e8d8e036401b380da23fbe04172cbe811ccfede2cc495bb0374b2e84ad1c17290d8c8d8f4366236380d9006cd038b01bd00e2a16771f9482ee9099ce6d20fa2860625d503b9d11fcd3e769f481171112c0916467ba19a40d4a16aa11fcb3230ceb0fa642a4a1f5143d0859607032381d0e08870546c701b201b2e06cd0713037380e4806ec25d494f3409ca855a055b0d1390c90864943153e4a82a4a172961028ab73d5f0549658ca1f710b523f9b0773a1f451f4c843e29dc080481e9e87d442848f9391c0c908575f90c7fa2e1531a11fd08ff464b22cbca69885b402da816d816dc076603c803f1c0ff2048d048f14e316002301a666681fb11abe935a03f821fd10cd207ac42b5016580cea045c444702c590ef28e0e4707a1c211b1c06c8036501b181c4c0e0706cf9d9283d034d3918f653784f8ba8e000fd8cdc02465a5c8510ee07f446c7a1b200db20e1e02b902d1d168c863911df07f069b428e000fd8cdc02465a15a82e42887b0363236380db00e1702ce22cdd18ae235e0a92a01203bca1eb10fe8cdc042848fb309f7807b669aa859890dd486c806cf01c307f7c340a197d48678302059dd1c4c8d8e03670fef865f5204a1ff4d04890bb040142a4a1729a63e841604af812c00ea407922569b4cc80f2c85a92806a1db90f14843e1fcd83c5da6662012077f21e350a12301e7c9d4ebd0a930c7b299303bed0edcd32c297d878a82a4a1818087c4e0d4272212a9c354c069999a135a078ba3bf99ce61e650edd08fe664394ae918f65313580d2357d0d6286690336019d419f46ef6080288ff6980a22fc08c00461023103b3c103e0411048b83a9d9fbc0e9e423e223e942e2a38044c352f6272a83b79a5f64eee4e85c94591c00a0192508107603342ff9847f215250b948c96430481828182e05d403d0a1de9a5944cd55f35b307c470007f1500901fd50f5a85091f6603db923e0840142a4a1254250808b7422e22298111c14de0b1094b38105cb2e40a732133415de0556222b3fbe44bb8367d21ba4e860af23135696282ddc5fb823fa0b5488fe4352a35390cd2066c067b833b8122c845c444b3135a58cb2175a5045042295921ff989c2d0280f430549464b34a0d0b52500d5f2d81dd961201621421d010f0402406c646c7a1b250f54bf9b07eb236380d9006ca028481fa90dc20ddf0372838781b7c06ee072785bf4562632e416fb2fe69170e10aa5f3902bb809d205a64942018e808b886584447029ece86539547a3c23f9135c301a5753a1ac517fc1d744336033e89c5410010b928aba055d815780e80075e03c403e780fc407e403f30101408100b9e264e929c51e6e8b4e28ff94944a4be0fba6902231eca4a61dd217fe1036434e21a790cd2066c0673833b80d7208b7430d2949c22b415e42df725020a928520292601fa10a5a1dd20a928bfe03ba2293c0a5407c543de31aa8e5e4100111fc854942e4a3259127c048028fc22ae815760abe03a001d780f100f9e03f101f900fcc0b9e264e929c51e6e8b4e28ff948310a40055802aa13ac80fd0c85d42d482ff80ee88fba4527811e82740887a043b01f150d8c86c956fb229fc1b1c06ca0d1b21b841c9e0cbb0d262196116fc049e44471e04a902231ec9c128522052381dd10f8aa8650f7907e8642ea149417fc1b370ee9054942d402d3c0fd08fba43ba214b64b7c100511fed15844130209c110e04440222811180924092603a403a5ca3128c7b28f39434a8f242d387cd60b5f1d0d0b2f2704b46b1a3a80e8668ea81cd96034cccd1753a1d1126b40e8742fc8cac4737410f8398c15250b94b00111c007e300e6ca0120743a1d111cdcbecc028481ce1a37017761f9421c991b1c0716039101ca87e522111665102ee9154e04ce05774cdb82a4a59dd137e09be07132389d1b1c06c806ef81bd013be855013ff054968cd2c00447000736500901cc51cdcbecc028481ce12d720e77429081ce914ec097618c889df8743346480e6ccccd1753a1d111d0e85f997ff09ae03031304575444c074f8b0b94516ec4cd29999054943a6b2c650b5205a805a701cc51d0cd00e421f026b814ae3f9b0743b45dd21048e2662738744a8ba03a1d0ad545c60a480c7f10094d90a8b2a41ad0bf405fc06afa1ac10d628d664334833580cd80cde9411201203a2239b9453c8596117aa50051c0c860d03070363839783e2d1cef05ca464b343d5176e05dc061f030fc0caa0656076b1451ca2868520275903ffd9632d07090bb0b4e258caf9ac16be3f7a0802d12707a32c0046034cccd1753a3fb91fbc8d5f49ad03f990bf20bfe1183816580cd20fff4339019d44a26845c439121c91089a8d8e06cb820bda23426b8a1f488ff6885144581fbc86061289a1c890e4a8d8e0366836ec1b740494477baa3549de423fd7cd6a380260f880481fcc8ef747af2a35431ea86da62b98db6918c217e40c0c201207ef2e3811ebc8ef7660f810e808781621546a83f995becd00f0d8d0fff658cb21750b52225f1def08ff42a4a32599dc44c87283fa14c814cc0a6703ae03ebca1ac07dc658ca16a40b500b4e0773a1f45a01c8a57021f0fe6c1f4c856a286c242091c4cc9300fa94e56221c23ee863d92efd169c50d142904e5483253430c1e6cb01a66668ba9d17ee0d5f435824d680cd20cd61941a35b9219c1525a1468b4f11c0080481dcece0947a7afb300a1207b16855a58850d8c8d8f46c701b200df20dfb146001f110a420f774467b06b8b5c81f110a420f7744678857189deaffb0df307d1430302cbc0a92ce094773a10f8a1089f161728a1f5199a40f4f42848ebf06118c86f456b82beca11607c4429083ddd119f13be7b7204e54374a57811b1c063806fd051d87d3339580b54a3ee522f0d4ea83d22d389632be6b02d6caa182a4b41450a40055802aa13ac895f0c85d683803fea831415250b50500e452b813841d3c44e34b90a1b191b1c0e061fcd83bb945ea3bbe0a92876c20c403d1da08caea763ac2b7b13ae893a0443d021d808f4088e036322dbc5ce0b7da165e5031275912be190bad02b2823341111ff4c833421f0779a807136fc7a3c26b8a080876c42d4cff882a4af96c612044e35fc6280480874043c0b10a16a47f362df6436321ea9a0201faa9fee4af8642eb3feca04e502343ff31385a01c843e0ef50ffa42d48149444ca1de60a92d00c280703d1d0ef8b001180d333345d4e8a4707efa4d682b86887a043b04e815caeadf64363225588b34ac4e0b523f9b8ae9054944d70f96c89c6bf8c4b10a10e8087805a9052301b195bec8f8e46c70255808ca08e74fa1076c42d48149444c23a7a080288ff463d93f71117e046002308118809220ecf040f81044122e4fe50753ac069148e135a5b7509ae27ef03a7911f4847c5130a8e016e9c1b695ff6622611fe8549464b33ea90b6805b502db01fe49f5807a043bcb37017cd6a380260f880480fe087f443d62fb300f6ccfbc0b5c81f250a420f7f462b8233c14ec097602ceab964517c17292c42843c03632363d0d988d8e036401b341c2e0e1e038a8d02865f40bba46378b46980d24d69997c1729192ccf61430481828182c0c1705d713e780f42b0012666a2ae83bd33e1d0af20606021f089753e2c4f9403d6b334881bc152509d4050927b781f010a4207ca431c8239c61d22dcf099922678272c10050a9287ed5f35a8e006ca64c1f03d6a1fc50fea85091f6603db99ed03fb627b781f010a4207ca61eda133061d20aef0aa804e282a4a29d818ae08cf04bb028bd5d14403a2c42843a021e01b195bec8d8e02281336a538b3bac7f18054967772c00447003653260f83b791e5c879e479f2fb301e5e8a0f2617842dc7e50cf0c679813ce914ec2865062b8233c145e86f9437d237d91b1c06c8036501bb40e582b70438001bc41caeca8a11fe8798429081e650c7208e713ef0b73c092884655d07040142a4a17290bcc0421278e81e61098285210373237390f328d8e03640239c0a880dee06fd03918c98c10050a928a7614328315c119e2e892787a36380d8c0dbb041725bf411cc11f20e44072a26510c8e82a4b3bfd14ec2865062b8233c5d124ef9447d263d512fc08e604ab2df683cc214840f3298f8431c8239d6e7c152514ec2865062b8233c5d120a2f4c7aa1be512ac0d8e56e1079d43bb33539753c15e49dcc89ae1753b3b8e4a24f96c92909d0b1dbd05f948a3040142a4a172912be04b00258812c80ea40f0e03c801e4895a68b4e059793b2d999a1f16260f83bed0f14be1503cb214b273a415251e2eceb1273583bed9d64079642d481db90f148a5702b5010f89d7085f90835a4d681dfc850960ef0549500901e351dfc9c824284b01e863dce5482a4a14809d0a078a5fc68c0044700365303cb21db91df68efe43c6a14247d980780661793a440f0485210783a18e40a88051d46fd21bf91b1c06ca039501bd47e3e8c2e0a0108ff42a4a29d8119e215c56ef81be51bec8d8e0365036ec1b8d15be0af2056a273b81e598ae8852403b721e09119e043e03c6ab77c66140596666f0c7b273983bed9c1a1dba0a928522052381db95b108f0743c122558bde4152560348d5f57e124d680cd20535077f219d41ade3283422e2229808aa088e030ca1e010c220a0f0280a86904efc11565d24f96dfc642cbc9c8c8b4e02d883b9c0eea077903b683bd81dee0731074f01db80ef529c60b948c966711a1768176c06090657032bc0e900ecf03c881f901ff605d402a4b36fc0f42852c03bd3389c0fda8606021f138ac99de4db70f8bb135853f815040f94b72b1edd08fe5f35a8e00171d37da080288fe42a4a17299c12895704af812c00e680752078701e200f200f272569b36fc171c0efb429601db99c1a4df70f1508ff4303010f82e2013929bd6873e03ae01e141f3c0f9f03ed03ed8977e88fe42a4b36fc171c0f36429603b9d9be607d151c01359599de84a14ad70606021f1359599de8b7602a081ec577ca87a2080285ca66eea2ae8157e056002b0815880e820ebe078783f1c1f9c0fcf98f14d8e474701d981e3c07e207fb03fdc0a9287794296819299b7e4dc05f35a8e006ca64c1f05c7041d59aca8669065b133bd0cb406680346829fc186cbb2758794db80fd9064a580d333341abeafc24334832d8abac899654ac23f947004db2045ba128a6b2c10010b92864a433aa19d919decce84334833580cda4ccd181207c5899a40668033f01a340d80425a033d0347c1a4e06980329257b991fe8bbf05df017787c0884490206a231869cebf960e62a263453d05ca464b33555186e0c3e061f818841d2e0ed6079301f9811fc8549432523bdd0a5a4c15546a82e389aca8cb6032d133bd994c853e053f812840cd20f9751f721a34518088e7033b228581bf48cd60cb7036380f8486da273108fe66b0022dd094208a79a250675433b233b919de8669066b019b00cda06a806a701aba69a535311d2c076a0b2b83bd9505c9c2902fc8c240b71527989a4e8675433b233b919de86784334833580cd8066d066f033dc0d50069e06a701a600d5c0d762698134d1605e0c36667805c88a0482de90b90cc1f0b55040042e4a2aec0abc074003af1327494e2961c1e6f0400447f215250b9288b7425081288114e4cef268922aec0abc074003af132740ee88f374296870a41f748bff38c9040066842355d0d588669066b019a00d50040d4b790b7a8200219290b90ccf24334819a01a6e06c00206a19492de43b140aba071ed0cd8069e06a7016a94700061a457ba18482b8c1a9420eaa3800b55064a464b832d8994c8a9f433481ada670c19290cec8cef466b019b40d50069847ad06984336833bc0d7408b75234a3d8830b017e1140c97830e35080f05cfc9d482a4a1e750a5932260b92935a044b891a42afcf812135d248e0a9285ca439b214b00e889776265c219a40cea08b7422a891a40c32b04e439c2184417761f5c05dd21338b9f417250b94864a43430345c1abe06c0212d027380ca48ba6632b82eec0e709f5c05dd213380c2c5cfa11fc8675034b0ee5c45bc172918de063605dd2865df8fd32680b2a04a994e30b4e264a8774829605a802e43232e0a928a57264681fa190ba85a9021f0fba821f48cb99b6259dd70da3f1631db07ed1fc6079d8200a172915740abf02b0015840ac40741075d83af81f3e0fc703f283f3c09524c1d45a71316d135c4c5e26380fbba2ca016a22ba5248c1f7c87e042cb1317d0bf2114c4ace82bf91abe8e064334836380cea070a045ba2299158d3175753cc0590eea88666e37054943ce21dd514ae0549661083ef9984085a91f5e81fa56e36b65303d4a1f810a123ecc07b3330bc216e3f2844df930e51b1c072a1f8fa18d86c228a8f05c3030b81c3e86664365072e82a4a32591b76070e1b5b25bf46c220a7a032c21839c7cc23fd0e4c8e4e4394a36380d9006cd037081b940dc016fd15898125108e2fdaa983e4c1e1f773ebd3f19043e85194b19463d8e2a90eeaca831f3592f19087c3eee0b948c96461f030fe5494100511fe8827022201118124c0748074b83a1964f330161d0ea0190e89073142d912ff843820e8743a22165a466d2f2d0b700b7624500ea882eec05ca432521d110ae42e0d456302b5c1774cbd9444b92f6c0ca4cbe702e42198016ee30b80c330d574357219a40cda0b770334019f86048154046779224560b0d10a0d80bd292a77054942e5239b90a1204e542fa813380e70b06e02e4217004a2a059249e7167d8743a90f445ea1d120a9285092aed3e6b039b03d180f3807a1075381e8252dc23fd192c89270299014d00e7c075c07cf83ebc1f6c048c032a12ec495043cda0a9289ae02960f9ac0fa2860625d3210f8773c152518ae13137c6d0ee742d94b9d83ea28aa977ca1ec60c2c04ce06c70379c280415259696858525bf81f510ae44b8c455b81568963ecb440273215b015ae308c4374a363a5ab4cd289646365d42e5215b015ae0bba42ba031bc0b02cb6f46c712d583ea4172996d6334a259ea15b015ae0bba42ba031bc0fa8cb6f46c712d585be2b08c42cc2452836d01c8808fc8b36191f0549461782adc0ab4225325a201f510ae4308c5b2ea15b015ae4b5646c701b540dcc0ddf038e8114809848c1e09e5040142e521b181c4c082e45dd2239809a00c6f181ca2c7cb1bc15251f4c856a2592b2cf5156e21e842e5238190e088d8e06cb838980e48d01266944b321b2ea1c110e0ab08106cb81b340e4806ec1a0404e58200a17290aea057405dd212f80c54082e599081b1911f68d8e02d113d1a58f887a10e0ab081036681bb027241525156e055a027321bb12840f22e0a92caf843ee2d33d1dce89ae052b8f9ac93fa87d142fc909f020d6843e06afa1ac543e686690336016c00d2c0cfa03610c21143d08a46029201c110f888f7746cb8239c119e58f695debe6b2579a3a1995d12b9690bacae803b003eee5504d33c0e9a0fff03b601ff81ff407e994c1043e039881dd654f4100511fec85d4443811180e9ab4cf44d7127f50bf2427c0743a87080ad40b6f03a228aa90b2cc1be0802854942e52105812be04b0025901cd00ea40f0e03c812a9c955cbe6b03c521db914ae4ab303cb216b8956285f910e08c5281e2e878d43c1215a80b2c08cf16ef8cc2999bc18180b6404e44374adbf46ebc3bed0edcb41148a62567426b449126c0d08662552128bc77dcf9ac0f14843e0edd076003f683f7a54b43bdc1d3c077a03bcca2387a301e841d4e07a094c107ec94e307f91240922603d04152594ec852d253f12a0c1e8cbe6b07ef216c80c0c0c8f546a81c950d9a0dba31eb09ae25404a7f85ffb9778aceca51a516b01a8433129c9135c3016175323f790bf205b2460f47a447ffad33d135c3e6b44bf05c9651192981173c0f374283127a01f74ca66429282ffa32841fa194a0877442a4a14b40b645b9e94bc8a0e7cd70a0e252da31eda67c15259464ca4a252801e750eec852d2528a17e4434323b6287cac860a92c9484290029580a5a052892dd0866252201e750a928ede50eb1cea97532453117ee0bfb02fc8357d0d62a1f34334819b00d2c0cfa10d08c24148ba8520181787c80adbd1e911e8e88661753245311abe86b146b3287cd0cd2066c066f019d419f4066e600d09ae0507127c88f48886624fc0f9ac94324196421f077ca4fea17e80bf8427c0835b27ed165e0d5f435821ac51accbe224334833580cd80cde0290019c80cea0689034b0353c1ade067406b7033e80d84066e85af0b2f10e0c30691aaadc89213cbf160fd0c9f442bc9279e12843ee9087c1dd20a928c7b0296127a90c0c48cb4b90a16b4a8bcfe311f749c0242fcb380820021725081809570256012b4095c0e67074f81d440f0a0f0f078f01e441e4c080f05cf82838936c8b4e24e103be993928866175322ff8612087955708876da42ea31ec0eda85494296925dc92801e260a92c9bd242ea14b07d841db60eda8549452b810f870da078942d48795a4c283be9932a886624cc01e559346076d421f01e250bfc118012b50172179b286690e03a50250a9907360a92afc803b6a1df9087c050903c4a17f8230030ff0bccb25d82a4a14b070da1db60a92c85d429601db59318855a05af063b42ceecda216bc3f1618d2a2d7831da3f124b3baf3584d7014180b2a076d64bb214800a4a0522052381e551e0c878158cb01e250870c00691e48bfe0b3002ffc0f2a878942d90b8464a441de01dbc87714b2b81dc91dcc074e03ba01cc00a0c0595099e9248c0b90c95145fb845311abe86b164a8019a40cd815b74df3219c80cea0cfa03610918d8d2523ad8bac357d0d628669033601a240d2c0d0f036134208834125100b5a48ef1dbd050624a0216b491de3bda0b2a48f30254924789242493742d681d39925823fe0800c932420504f31a2fc4530942524a90b5b24ba1b1c0e06390508ff43ba323b591f840ea43424923247783bbd1ddc8596249148cd8efbb40f82fcb40f839e01d680f9b23820a440a4724681236091a849164773324007bb524510bf2d0469212340f48a6213641abe86b050f9a19a419ac0d6f17e2c74d85a7123b87544340f48a62357d0d628d664ef9bb0082d948e983252325c150c5a261c4c871446c701b280db40dbe0b7e811f94ee823ee91e01db6230026da0d724cde0b641c2719c585498ec785bf4c6a441dc28084d6e454ca9c7081d238990e288d8e036501b681b7c8abe2c78869643348357c2298beaa1f0e8ee658cb0f7690ea01cc11ceca9d20e73074e475721d6143a4a74a0ee887bc58cb07c585af8ea889e3415250a580606244c122890a92c8a142ad02ad80aaa050802d68c008754448a002b504f190b00840142e525dd80ae805750e6c22ee9105c87224723218a8097c0d8e0364013911b9e06e20717013590bd0a4e142c482c3cab0c16b5eff416b5d51c32590dd28dd74ae32f6791b1c0d97031abd12847fa32590b6805b502db016b490501de60b92be046441219a40d0c0d3f212d0273c160c15ee458722efc0d489661466f0d1682002172519be06750344835181ade08b64587291a4109c0b064af7210e50d448bbf0afca33780d10273e0a928580457302b9c7ab890aa055b8f22c273410052cc495a34374a18581b1c06c60385020b9115e164a11fe8549464b31e9116cc05b402da816d816dc074503b201d981e3c07d503f103f1c0ff20ff607fb8329c1ff4c833641a81e8116ac0779452b828389064c82a452301490210487c947bfa389911ce08cf06c701b6847d4141817fcd0567f1a1fb2900a85f905ff017f80f4087ec45ab01de50a928a5703fa215c890428d8e199aa15b08f6416020a9285ca436d01ba41c0c0580456b815b090240bba64050f8f509ca88cf02ad047e8200a389d0e2a86c80366838780d981794168f040142e52134017dc151a105d05495a0a81e818f5247ab42d481de50fd88a570254816548ff03dc00fe1054942e5215a88f6447c363e7816010ae8057523ee215688fc68d8e07130ccd5177488ce025f0167109cc93d20e1905ca43748385c1c7c04e6459bad0b8e55c17296694318a45dd22338666ab32106c7043800dd20e171f20a2f3c59bc42096694908242bf038991c4e8d8e03640385c1c3c059c423c0b478200a30bc15fe858242ba842090c0a0e26438aa36380d9a0e0e038e81b30162c858a4e4e0c1f87032381d1b1c06c8199aa1c30119c167289e405953e4d0b4e227907c990b280b560fd908fe4325315b816ce4795439e01d680f0807cd03ec01e691f6e850605ff014957d551cc00f2a07e807ff03b5c0e9807e903b603d1d0a0c04a923c1214800ef8b41042fc86fd18f00be4c1fdf475623bf03f9d164f1d12080288fe4325216148eb08595099e81721169c0fef5a07a17e42b7c959d0eba2357d26b40499033491cd95f8486720341034981a9e08a6065b0e921089aadec441785af409b485721155226181c0c8d8e5c5b0fdf4dfa340ea3a1016548e9895be46afa1ac10cd20cd606b783559da1cba99280886684335219a419ac0d6f06ab25329a07a77d8adf423f9090005c10251016548e6e0fe75a07a2fdc17f60b76377705851a07a56f92b3a0d5f49ad019a5941c17250c94c71f430e018740e92076803d12141817fc05250320a35ed0cd20cf708fb81655417410010b92c64b455d02aec157c05d2073f03ae80ebc07e403f301014081005cc05cf03cdd0a0c0bfe029291bf81f74859402d48c0a50d38869e4334819b019ee06c00356847dce0351949169c05a803ba212a40b2a46f242c283efd0a92be4e4e603bb483ef22dd81f7e854942b911a99154c05580b7ea12a81b7686de46c701b200db40dfb235522e388d6e07b2483b019290cfc06c0036201949150c46bf432f030d93c089708435c21ae50d748cd60336019b41aee0d07034c03139153e850e04dd2d10108b4098604a3a11b08cf223ea8c980cc643e2a317c11ce2e4f16e7a632047d419290a820455083aa19a419ec067e036001b10128e8652446f2309e326430d91ade866905bb90058325241d50cd20686068b81a400d800652465d82ddc11fe85494802a24f8150c0c364f0221ae10d74888e044b833580cda07a844e70349c0d304657054fa1ec916de0535029d319c9149e07c5431885c210a1a0519428d2261808d846790d2a88f7847fa1194119c049456fb21b79115f193a080288ff42a4a1729192cb34a1fdb063d50db48db646c701b201b760726037101c30092886584232829e816fc049e632a011381774882e44734656822a955984578269981cc2b5c0c582cfa095205950e15909d0e04410c90d901b460a8115de080085c9631f212b0095a0efa428302ff868808d07433601ae40b2a30da080088fe6319a110008820735428302ff80b2a1284025488b68200223f98b3888ba045d822f81d760ece03b48201c101c0481024203a998196850605ff014940af2459e45a7016a00e9c84a922baa1614164e0c3642e4a35bd0d7086b9435d235d90cd20cd60336019b419bc0ce70340834fc1abe06c0036201a281a3e0d27069b0351c1a0e0d7e034c019e01d8c8b0602b9117c5112e08b6585fa2c390ad085e204db213d4b30c15250c94875462ea82e3816de0b76032931769197e054202a0019050eac8758431111609149e10e042b6023381b6ca8e0167d05c9454fab8a40a74c5af174d05494553015580ab0055a04ab05bf57f6c0dbb436f236f91b7e86e046c701b200d940d97036681b541bbe0dfb06f781c501bbc072905c7017250c948c9645bb019491976065862d282e998b5a0a9f429d2311c12dc14460b92864a465f815080a80064144cb81785a20417290bd22e2945dd215000c18458d0eb104a902cab4cf82549165e2ccc3638370c1654141cd33e169c05a902d445938593c591a2bb22c9e2c7c141817fcd046141c352c7b81040144738ac49119c08cf041721148142e04f2428e21344274c10050a928a4f04738fed831ea882e436d222bc09a20d8e60730631198d0a0e02ca8d4b1b02c36380d900dbb03710ac4c24a4100511fe89ae227521054117408bf02300118408c40e5e03a883adc0ebc0765076781da81dac0411024701db18aae3f8d0ec1054942bc914580eaa85052290a2d381d3c8a57047d21b691b6c86dc46c701b201b2e0dcf06fd01c380e240e26039301c301c7e0dd70382042088a7484a98a4f054942e5232590ec4a5045155015a88a4c0b7b2272a79fd0b3c8c5e432c215d00aa40bcf08a5231dc28f42c9deeb417294554056a2272ad0042cf513c88a2e0e9e627a816c02c1c8db6436401c3016de94128a2415260a9284ea02849144514ae3a7a0b94c4ff45a7058390db486dc46c70365c0e1c0e2606eb8420809cc84e5425e02ee917dc05740b4b44f2227a81d890ad444f742fc83a790b6079fe0b2a0a0e62eb0b27213e028390e0c1538153c426e23ef054944bb029d80a2a962409cd0a0e89bf10824713236381c0cf93a192c85c66dd7077c42d4877683c88fe343f6c10050a9285c942e521929185e05c62129215e488b685d002e8830dc0c38061d030f019400ca2074903b403f381ff60ffe42ca83bd914ae44a445a70eed06e4e411021ae2fed878da0ab602aa8c08931da18f5436d236d91b6e8d8e036401b280e1c0726038f039581c2c44a50597215c80b00856c056b820b986f22eea0ad50fe668a4282e42fc82cbc0b603bb41e36912640fe4856a21fcc35982a4a161416ee448d03e0a14900c8486be466b065b90a6c410f0f5d0549461781718119e047e5a1fa1b691b6c8db7436e2eec81b1c06c803650365c1ede86c606dd838980dc40e1606eb82cb95ffe8555028481eb9112e44664334819d40d120d6f06bd822d90c32864244f781530277423f90cd00cf7069f82459160c266a433b215c819ac0d4769cb04006132241a0887a444922259114908140595888f040042a4b05648860881703b4910f9f2dc1cc81d3f10c21cfe0ebb886105496221a1cc114af10ee0a92c159221821da47c448a570e9d0e8f076744308254910cd68be8675433c219a419bc0d5f29614159221721da5f11505640952040042a4a17250b2a434c61f7a1030095804ae078781e441e4c0404040790fed0f18876d452b91035169c3bb41b93815c88220058043bf22b182cc2889703452f81119ac067008730b762205217e50e0416b8880886ac466b01a282cc30d360b908b771812219a419be043979b3373042b602b5decac3c590b2c1e320b0088ff42a4a1729677898ed0c7aa15d00aea055286eb439f21f510a2c165e42fa860d054945a710a3087b843de21f00f96d14ae0eef42cb0eee87f7216587f341729860e325a879af7020802854958748133011ce054402712140112ee06f5441721b28115e06d2086505f902fd017f018fe106b46afa1ac10d628d664334833580cd80cde033a81a581a8c0d6f067f033e80d40066e058310ae90802854942e52325914ae43a81ec1a30fc0c400fee42b90fed8776842960b0104004200a1fd50ae43fb61dda016010ad83da0105d040142a4a1729185e0aba03f201f981f7e859603ef30dd9169c077442b90dc9c14ae32d05e368eed0822018ed0c7aafed8156c055502c021b691b6c856c056b836380d90082e45dd21c380e4c071e072b0239816de061065bf427a438306da46db236dd0db8b32145dd236380d9006ca06cb82338097c0daf06dd81b901b9e0dfa0386038581bae101b48a52227811ce113c0929372778e505a54366871082a4a295c0a9285b002b50eed00b04908252e1ae7fc1c4c8956266b41100efd040042e4a2cbc8638840c0256012b4095c0f0f03c883c98173e078c619990ce10bf2076d42a4a295c0b610cba865aa1ba2080a148081e21db60a928b4e03b6adc9c14ae3bb461190549478b30c90864a8b4e03b6adc9c14aef932230107420a928520029201db50f02be4c4467909f92e1d0b5485140549617d10c19169c428c218681de81dee3e224290014a429e89cbc0ee3054942e52325914ae42a01f1121825b91c10010b92864a58baac5283e4c9419083aa2a580a980a461a4805c882fc817e80bf8106b46afa1ac10d628d664334833580cd80cde0339019d40d12069606a78355c1ade067406b7033e80d84066e216c0172161088520214610b651dee8fe65f260fee912ebe22863f8ed1177264d6a8514428b45a710a307b8085f902fd017f020d68c7f06afa1ac10d628d664334833580cd80cde034b035181ade0cfe067d01a800cdc0b06215c02dd885626eee0a928a5721500f6150fea85721dda05818200223f90a92877a077b8f8890a5214f443b8a1500153ebe154537024590b8234e7180a840d8200a1729192c8c3f031003fb9776805721fdb02bfd0ad82df144172363811cc06da02d2a63d51c3c968a2dfb371b0eeb427d43830549455d01f900fcc0fbf43ba2295c0b603bb418462970d73fe09566859427a0835a4509e68c1001157407e403f301014081109be0d5cb0420336903f80d74186a0bf2cffe19ee8cfa467da19a40cd80cde06b7835ec0d620d877cb3054943ca81fa01f6e07fc03a601fa40ffc0fff20c43e5b847f2192919ee06c0036205024122cbb150ca5424f0597c237a0633f8d82e4a19290ba005d1061b818700c3a061e0328019440e92076807e703fec0b9c064c032703ff90fdc859402ff016a44d80ba000c81410e20ab9057882b2419420e5908bc0f2b065a843c854e08fba33dd19f48cfb4334819b019bc0d6f06bd81ac41b0e422042ca0c3683c483ee9f2cd07cc0f1207ed07ef03eec1f74342f02ca8192962eab14a083aa7c9923de1382083b8435c434c07764275019a40a400a9602a6029180b90c0b31fdb0345c0d7806c0208c030d91ece86b8435ca33580cd8068a06bb835f868ee8c97436f059408c0107bc3804fe360800854942e4a1030095804ad0257025781e1e0b9f20ea214800a520a4e1a2b81e051e0cc0be20eda29be0e6d0404817896bb5a0c829f82ac840fe0c3541d260e7876d8e159040481b502f20a9840f150dd0425e05e417e45f6241c643c4a17f83cac1525192cb72246afa1ac50cd2066c034b0355c1ade0cfa0361047dc832cbf8d03f683f781f76059502e4217006108a1a603bb21480148c05241fdb104601f1c8f7b47b3ac3a411ce08cf09e0a23e90ab40ab602a901b6944400d8e030caf5f50c22065917459c9f87efa1652062c2d380b2a415a42fc8bec40a92c18703ca81fa40ffc0fff1f8da295c3be423f90a9285c942d4818f80bf405fc063f81e240fda0fde07dd81dd9174c8a571fdb0357d0d6086b1608c104400cd20cd6033603d9d0f5486960362833e80d8411f720b3214e5f17c19290ca4923c02a103319153e85c1029c103d83c701f841faebf8d0ff9415843e739fe8254c15582002205a065d05300f2a07e807efa1df10fd207fe07ff8e189f60c15250b52078903f683f781f760fba03bb2295c7f6c410c208801ea923de1077086b880497a5407ea47eb304601ece8c364942035bd0d708669066b0339c0d143be64523014901f1c8f7b58748239c119e13c1447d215680db48db646c701b2080008d9e041782b7812f4143b444704259dd9063d52dfa8dbb46df236380d9406e97c6f05494284be70820021026067504180f2a07e803f481ff81ffefc6e0b52078903f683f781f77031e81fa40fe10df861aa061864a847f219296096304202e422ddc37f230b8048b219490c34854181bf0549432522a580a980a4602920425c1e0c878143bf2142412ec40de5821042310b908c27032925519b9043bfd099804e242d630e98e158c179089408fe42400c3fc618c21e4585fa1a2560840669380f040a03a12fe343a641001102e0ebf5fc68ed787dd40bb8e010fba83f40f9ac7efd02fd0cc0065e089f85c88aa4864a82a0018c4871cc9e03bf4bae4809c07aa42ca847bc21ae1077100981001080288fe42a4a80497a5407ea47eb2fed880dc8aa602ad05bf512ac0dbb436f236380d9006ce036d038d80da2408704172feec65c8042607b3a23e9081a9284061b2233c08900d6f435c23ded7fe20669066b01490122c8ce703453b8c8200220bc119c0ade0206a23e9109c08e707c72291880e00f67603ba2238116cba260ceb05ca461781095660c04de0607217c90f1429f82fd6ccfa080088fe447fa63d50db48db646c701b201b76400046cf01b880e180e3f04178233815bc040d4427101580928893e048b2112a000c3259113c05be08a08cc18093c8b3e465b8c5e82a4a14240b2a3faf1fdb0ffb91fac854942e5230bc80368aa602ab05bf512ac0dbb436f236fd1b1c06c806cb81b380db40ddf071b01b441bbc402019720feec11f484e9046783ded0a481f266010a1614804684de02fa013c1178e303a5f461cbc1f1d3dc00fd53fbe03f5241dc23de3d434383040042e5230bc31ea86da46db21b711b1c06c806cb836781bae071c083b847bc8000882f04bb82338081a84e24427017d0181cb306444704a1045b410010802882e421302bbc11cc040d420c0ffc1092a103d5ff883d9d099a08af60731284608705ca5fedb2f68200a17291facbf9b03f52ff6831ea86da46db236380d900d9e03710fef85626082e59720cbd915de0ba76633040142a4a15582dfa895606dda1b791b7e8d8e03640365c0d9c0ddf0368837787f7c082e59720feec15de04e9094208fb908b888a60447010c909bc277e12ee089f056f11178200a20b965c80aef0266b2e3836321b251b1c06ca036d036f82dfa63d610cc09bf0b10a10f00d8c8d8f4364a36380d9006ca03708377c0dca0dbe037705bf41facbf9a558981fa93e2cf85611fe8494597201525170e3e72027484a1047dc845c4453022386828cc0a0b28e73e11febf1b44330fc750b283e6b45a70c2407ed20ed703be25885087806c646c7a1b251b1c06c80365012a440241f8c037081b941b7c0f5f47f7a3f9d2dfa3ecc158981ee50928b2e405c3be728254823fd0a92bf414b3ba1380137e09be07132389d0e28871546c701b200d9406cd06ef837fc0e5406f40396836f80ddc0e4f0366042dc2c42074e100907e301dbe8eef47772ca887e3ebecc024a21dc1151c04583f7339d002e521d382eec20120fc603b7d1dde8eee5f6601dc17e5087264727236380d900716038c8fca417749f5c057701858099c17e209787ada192c90b71f90019617e3e8628072b253e0324c30b9957415256e7a325a1fbeb86d0eed04a902ca8fc041fbebf0f0eed16fd5149a36f9215659de31da16770a8bb3618200a23fd778016a019b4259dd1c4c871446c701b280db40dbe0b7e8614d2dacf9ad169c3ec15f7da1d396010f2620a92bebd0fc60d94c7d840edf477723bbd0a1233784b3ba38991c4e871446c701b200d940dff039501cb41b7c0e4f085b8fb307dbc877045530155870d8ca1211fe85495f6601dc120ee0c3646b7a35d90cd20cde067b819e07d22893e024a229e80ab88a8f65091284083b8100111fcb98357fe2115008aa040d444791f098043368876b81df17d78b65342bd238082a4a3d7d0a123e7042fc83fbd3f180fe75f4825bf512ac06de46df21b200d9406d10364830d91ade86b846bb219a419ac0cde0334033dc19cc067817fe2e60d114c3e9b422abe7e8200a23f90f72be91424001135105e082e597202bbdb9acf9fc47f423fd31ea86da46db236380d900dbb037201b8856260494449f011c4170e3e7203dca41d9f3f4bfe448b4100111fc8668067b82459186c8d76466f019e05ff8b983422a13bb82a4a2a38e54456402dfa360d4c768e18c36d4e5dd17ec0bfa0bc8a357d0d608d6643348335819bc067506a78355c1ade0d560337398b82bc81655f11419296038906b0643af9480ca4865e0c3105c9462302e990bd818620ad40b56390505b0776b3351105d040142a4a172917748bee0272a13910a1208470985040148a5220b95ce41ba20a9286e603748139509c88509098507142efd0e064382a36380d9a06c6071301bb17ffc2a7d0a8256fe0b948c96471301c600e4c0bba432c22b980c2a099f063b05f89d45812a4792e85851e90a2d387b0a3dff443305c852c841f161f02a100111fc8c364835a357d0d628d664334819b019bc0675067d019b847dc96f205bb91448a8b877c822e219d50cec8669066b3d5e9eecac0087544054942e523259185e05c61d4da5dd86810b022455b015540a12072247232391d1b1c06c8036501c980e3c0e56070b02cb90ae425265b2ea2b5c0ad81f5c05dd2184061c08615032c218a1811cf7150e9c077c42002225c7a54906b46afa1ac526b4866903360337c0cea0d460350022d9160c084e1a74043982a4a3b7d0a12074e1edf041dc23def50e75f83db70b3101df17afc1dc2133c099f2a7506e946c701b180800840143be23bbd20d6857206afa1ac51acc85804334819b019bc056c033a835180d40066e041722c18084c34e8081b05ca4374a375d1b1c0d97071301c901774862a531904014b312568d0dd284ce030b036382c6e86c6038301c28105c8b070457816490b42c0e6087c3c9005978f5497af23d445d96a2dd820d685fc06afa48f0875c1001112e3d684835a357d0d62866903360337c0cea0d460350022d908b88b0604270c05421cc3fbd0b54bbb402b901a950d4c8580433483358158c0d3f06a390c78200a17297aaa04e64272a12f0219a42aa0dd295e046c73c71883b847bc7a963d4342a4a1d510a12f4d6112e3d2a597123b19158c05721dda05808a7bbc4d861b235bd0d708d7643348335819bc067e069f81b001a8e067805830d3a1e9a4eca07634100111fc9f164206a213c109c08b6444b0245966808f9e748a804a0d8086c14334833580cea0d6f06ab08f6845b4f2e179840b7603252f4011aae86ae4334819b41abe06c0035d041ac0ca4bbc07a1d07260392019610c50a6327a0e843e19b40f1b431eabbb2181d07b982a4a1df148a015171d4da142060741dc20a9285c845b782ddc60488669066f819d41a8c3cd11cbd8f37d79ce0eef43be215c848a015171d4dab8350a100ac6022481dc12a5c2c3a0a92843e19b40f1b46778b4e84284054b83dcc100179ac843e1d96a225c287a08fe580d8bf1448b43bbd0ef885721e6621099e62441ad0bf805fa0358a4019a184100548a01517108c05dd84a4cbaa216f5882e8827a10e57e2c59080e9c85b01e48a41ad0bf805fa06afa19a41adee5e616ee0b761e5a2f235a17c10010a92b27a4403820382c84074e5e4c8f1b41dae9f26461b229180a4806b946bb21d611d5c866c066f0c0350ce206780284810e40ea8889708b9164219b4074e9e4621d852c843c8d03a72eed1e4743b5d45263c4a0a9320191d8d05b00e9d3bbe78b106e946eba36381b2e0e2603921cd88200a15d40ae810aa0a9d213990c1a06e94375236380d9006c60383036781c1e0e2e0417216102b4c17a278dacef20d8c0e261953240989f5410050a9285ca42ad05bf51b7686de46df2bcd465828d8e036401b280dd206e8036481c502efc04e5421882fbc26b4f0f462ea8b4e1e23a10f8776805495e26a14241eaca2aa1eaf3b2807aba5641da2cbff531da0ab667a50549477723bbd1dbe85091e1f25c850d8c8d8e68273afc76012012486b847bc20ee08661de0a2cbc16ac04004200a23f911febc0d07772ec011c0c8e074382a36380d9006cd036301b401b760e2606cf01bb02efc0770461b235bd0d708d7643348335819bc0ce70345019e077cc8524052301dc50ee4ba354447011280890e832080088fe42a4aef7d186c8d6f435c235d90cd20cd6066f0339c0d1406781df321490148c3b835de781554612618f5436d236380d8c06d018112efa1746a888e022501120122c840d449f0109816deed8a0f9085961f1f3b8c667d0e064382a36380d9a06c607133bc29dea25bf51b768dbe46c701b280dd20e06036481c502efceaae0a92b0931d55a14206e5cceee0a92855a0b7ea25581b768dbe46c701b280dd20e06036481c505ffec4ca0dd85dfa777eb6075daf3bb876053b11421f02cbc76acbbab1d970cda01fce8fef500ca38193936c24e0db486dc46c70365c0d8c0e2606eb977e8835a17e81abe86b04358a35990cd20cd60336033780cea0689034b0353c1ade067406b7033e80cdc2eb9772d04a1153f135a5dbe8ee0c11fc864a5dc60245916f48c97029cb4d18200223f90900053802250c2fd153e88b6427b3a06829202918765007c847bf2c3a5778410010a92855a02aa8edc90a70044a045b22138081a841a13bd0400447f21929122c893e05b782de9192e0619430a21154116c888e022401035084c0401447fa63d50db48db646c701b200d8c0dbb0371020b92ac212527670906b42fe017e81abe86b04358a19a419ac066c0339019d40d2c0d4f06b7033e80d84ed122dfacef27684ecfa48c018660b7815b74e88231fcf90423f9122cb53c1941a87cd18fe761a765c054959b403fbd1ebe8fe7428485640403296fd612705b25d75054959b403fbd1ebe850902b932d0820021ae11aec8cd6066f033980cf40d1f033c0c2e9763208a71d8bac2ec206c10016164231a0a24b0b9144d0a8643db0400441b0107422e42cbc761097214363236381c0c0eee4777a2d5917ac2d5875fe8d6f43348357c20d6077c5d510ea9c7774ebbd0a98054a75ef0e064382a36380d9a06c665610eee5d7981df17544ea9e20d686b143360de84e3dceabd20d685fc06afa1ac50cd2066c033a81a240d2c0cfa077723bbd40328e064703a1c151b1c06c8036681b181b760e26037101bb02efc07705d582eb1c654c04e64272a3b7d12cc2603181521dc50c3289ee02920a9f847f223fd0a92855a02aa814241dbe86195d5902459127c045502a081251116c8a9f42df022380a48049e4235077182250c111232c48f030cc1df10a92baa3455b3aa983daa80643da43bb9754c20191ddf070446cb81c91a04cc009d4dc38190e088d8e06cb81c980e4810b76813040142e52cdb82eec3a944272a15b180ec10050b94b36e0bbb0139909caae0d42ba010c4a7ec17e40c0c06050603042095f4a0e26438a21c551b1c06ca036681b380dd20ddf037c838180e3a0dbe037701b307402077c425481d3816ac3a695d02a23f923de1075433481b00668054fa747eba47076fae81520ee10760200233dc186c8d764f8b233780cf03a57045b2cc91109c0836081b04004200a23f911fe888e024c01060122c840d449f010980928882e4855015b0858c71e047f48049740a8400481ba225c65c48d6f441b3a2682a4ae8ed0a123a371dbf3a255d1b82739665a41d64024ba2c740b04014a1da22d9105e08a60417215d411dc099e08650400481ba225c22608d6f420d019a4a1dce8381ddcba211cd00edf82a4a30bc186c86ba433681a60153e8524052301dc50ee48976053b013890998247e4274818b4183c13c20ad41c821ddf09164206a24f8084c049449e2082e9b9511458777a3bb90b2c056a37a12eb96e4f344f23ef04654b8708fe4325214b814bc0a5f0298839ec0eb4078403c301f341f5c07d803ec81654736439e142fc8e7a15f4a0ee642d7372783e82e73c72ee8fb745a703b992d7c5a22739c07d05ce783edd73b08b4e0a8b83b992c42cda272ee979146afa35990cd20cde033a819b9ccac2d78b33c16a5cd9c15257372855a0284014240f608f4e42548e67c153eaee007c3ae6f81f6e8ee6421f39b082d68545c318c1721184a0ee68773210f80b5c32d042b90fa7830b050082ff397782a4a295c773415250ab40508028481ec11e9cb99f054fa149068dc0f7647d3a233c6858859603e92225c86f41a591a5c86984334833580cda068a035d030d943d4431a0952257d177503b9916bc23ad0a8b8d16c452618ed66c304a902e42873872f22ff0047f2e6090902bfe24afa11720c948b7a464b823f90b848484025114d485ab816b03be42dd83e40186611fcb8a34290015340a9c054c1cb6a12246e8036030b910400447f2e3951174090e04878397c0ea00eb6075d81d901d9c07690403820380902074e5caaa14940a440a47076ba1d61684e3aba1d4cb933443305885186c86cc46b7a1ae10d728d764366819a419ac066c066f01c541a6e06bc069b01aa00d3c067802be22be908b8858602e4a17290ae285e905cb02ee971fc86044d6505c95c8ea30d90b700d6f435c21ae50cd20cd603360e3d016ec0d3706bb81a781afc0ed75c30814900c808c4e45cb376c82e4ae429172c0c3646b7a1ae10cd20cd6035e01aa071e8064a476ba2cbc148c0b7a464b819680c685ab2186c8d6f435c21ae50cd20cd6033601af01a6c06a8034f0e3d01dae8b2f02b482de95d642bda08a02b1344f3a371d1b2e1bca66d085b10b3ba5a801c4c871446c701b280db40dbe0b7e85ed44afc0eae429087589c5d041a06ca438d91c6f04e087156172211fc864a42430327c71a230da11fc864a500922418090c064d064f8e32d1ade86ba4334819b40d5406ae217905c9430d240dc717e05c846aba1ab50cd2066c06af81a7842c22e9a2fc28669034e0353c536c2dea11fc864a5b2904e0820d005c85c582e20d186c8531402308fe43252e2ad090c0c9f6f4110767149040142e522afc1d7c07ce02ec37b998123175847f219296e760b67047f2192970dc852e052f0297c0e780e7b03ad03adc0f0c07ce03ea83eb80fb20486064f83edd70fa8505025482a7d0d2c86994334833781abc17e10b9105c9461b2425d0d7285e20336247582a4a3d39141c0ee6429682d7870e4079a515901f49165e779a0a9285090bef05bf5c3242839c2c42d78b48430b8170c5e420dd28dd746c70365c1b7606dc6c1b16be638b106c669f22a00a93064a46b7a1ae90cd2066d036001ab80ca48cbe0b910400447f215250b92864a5be02317c6ffa8440022081108110c0e5e0733039e80e8a0e8f03a502018080c048203a62e03c704c37af1bf7018691ade86ba4334819b41a2e0d5f036001ab8174c865245ef032f82ab20c6602be217211cde8e764433025380a50073045af18f882e4a1929192e0b761c0e818690bd80ba65c0206b082e4a35bd0d7086b94334833580cd80d5f069b01a78174c8bde057b216e42b4c17250c948b961bff0de880c94b803030d219780ca486c1466b1792835c233580d500b7a42b2b7bf85639e048200223f96f9888ba045d822f81cbe0750075b03aec0ec80ece03b483b5d0952dfb20b92b7370c950c3642a4a19291ade86b8435d219a419ac066d03600347c0d3006ae1b9a01d390b90852d065f019496f420a9f4288016c41d5c88cf062b8586851aa047e4bda8219837723a9a6f880c3646b7a1ae90cd2066d0e158858889441929129e1543432f1c178597b7a486b7a1ae50cd2066c069b81a79b92410050b94856002b0815880e820fc703f283f3c6e181dd60b92864a434e21a790cd2066c06af81b000d720ba65717865283252de69192ede7e196c192a48cc30da0952256c4325232d86ad830da11fc864a461b235bd0d7086ba46bb219a419ac066d066f033dc0d200d5f036001b101a8e06a8034c01ab80cf00652465d8ddec6efa04a902e422de90904858a11fc848116f50400447f2dd3d1174045e045f0397c0ea00eb6075d81d901d9c0769076ba12a5bb5415c4158e2bda0a92864a464b217210e9c85c00331014b40b620ec6454fa14680a6a07584473818e432ba2e83446701194578c862a03140166465f4065856fb8b479ba12100111fc85c9422002218161c8ac705d32184868be8a9705c78cc688fb885882e441ab90cda0cef68bf0658453db2848507041a009521c773e4d065e02f61bbb826684328325217210cb40cbe0ca516624b20058082d7010f86e4e30e92c470400420d010604ebccc69210490b32dfb057115ed05d4626b179108358fdf8346035581adc219f04fb86148200a172915740abf02b0015840ac40e7f075d83c3c0fca0fcf02ec01654141c367503f4a16b0095205495b7c217e417fc05fe03ce23eed14ae0580470321c111b1c0d9706dd81b702dfad8366d9285851b740db892dfa8dbb46c7038180fc09c8107dda16a46ca6c5d6168e85a5433205c582a4a148014ae3188599c016a5b02cdb790b520fbb5b6b07e08f9322918270407c642e42239c0b80333111f708ff4e40a16581c0e87045995a1b201b2e0e0f036e011f92984049c162d054947df241dc6c18362b43f023eed135c0a571b430dad11b1c0dbb1b06a36d90d90070c1b5b21194e50c23fd3952d8fa11fc86da070b8d83511f6847e487001b7908d808cf03e321b201ef48a46070f01c8416ec361d465d815000c620c7a05a32170016de0b77059ba18880c828d7b46bf219a40cd80cf7033f01a040d2006c4069781ae4122c8a3657148d099605808a7099516fd46dda1b791b1c06c8070b8387816de059c459ba11e0119e062202d2a3de918be05242e0d0549429682d786ca2894e0b7ea36ed0dbc86e042ca836380d9006cd07030385c1c3c07291b2d8d9541f7c90771b15ad9701f7686060b01257d3e2f05f902c003eed470097914882257d864b2d8bc3f04804920ee95f60b2a364142fc81f81192cb61c46dda1b790dc08d8e036401b340e440e1e03948d844b13cd8b01f7cb63a0fc108ff46dd81c3866581252192cb61c46dda1b790dc08d8e036401b341c2e0e1e03948d8440cb08628681b36290fc1079c4a022ea6864b2d8711b7686e046c701b341c2e072905bb0d8751976360f0cb11a1e0c950c965b06a1b691b6c8d8e036401c380e4c070c1b0781961170c0636168d062805b78b37882a08ff82d4b42f82910291c0eb097bc1d5d21a35d7507945bc535b04292b5fa847f2121468be8675433c219a419bc06aa06bb25329afc24a11a2fc100111fc854942e4a1929681e88ba045d822f81cbe0750075b03aec0ec808070240812100ec28ebf43a7215a8186c8d6f435c21ae50d748d764aba219a419ac066c033683378192e0ce706af81af019cc0d1f069b0359c1afc0698033c02b3c0cb40cb60320a1440153e8eae42950233c377288661adb82e990c64075847632239c0ae40596158905bf4df7c1725172c0bc64ab8a12d414fc044d617f08ff42a4a1729192c8c2f03d001e841d4e0f46079b01e701df60736039a83a981dbc879d43cf215a86ade85200523014900f32879844738233c562416fd023e21b691b6c8db746c701b200d940dfa0387038980e4c06e2038601bd80e023573032c2151818ee3572451fa1710198e0494453b8ac4c0b7c055c459f214290c5c04d21775062d4ac30c7702d3215c879f419296a748c976acb0d6f435d219a40cda06aa034c0706054fc23f90b92864a461b235bd0d7086b9435d235d90cd20cd60336019b419bc0686034681af019cc06800345035f80d300678032d016f0196c14be4320a2a7d0a820a7f02508273c0c688a16185d222d9172c196e02762112025cc23f963a4245a11fc8c3646b7a35d939009574433483378090004990673819e0297c8542617f08fe432522ff82b7c85fc02fd031fc18fc0735079f83a981abe86b04358a1ac91acc8669066b019b00cda0cde033a819e419fe0689068f034980d2c0d4606a781ad41ade0674067f035b819f40d0f035001b080d1c066e1a6c01949171c34fb0e3da2de90a840a86636b08fe45bb82459160c3340054fa53b5247809cf1a77214d82cc2b4e809730400429d2d3a0081aafe75a738a16980a96f282368229c4a3c10010802b0930c7aa16010db48ac602b603638161c86c602248cb4441741929192e08fe4325216f0196c0916430ca6ef054fc2cbc694285f905ff056f90bf805fa02ff01e801d4e0f3603ce03bec0e6c0735079f83a981abe86b150f9a1e750cd2066c034b0355c19f406c21a180c2110f3c85200523014901e7c8ede50e181e650f3088e7117aa233c0e08ab1206cb85bf40db811f2080085c94325241a03e4c8a9602a6029180a4a0524039a83a98685e31754a0c8172120ea866903430345c0d7806c0061b21ae10d728cd6033601a000d140d7706bf0d1dd192e065a10db81901139e063442772425d172c041c097308fe42e4a19290ca4b05e465f012640c80b350189d040042fe041ad218c8d664334833780cea0cff0344819b85dd484ee42762106025cc100111fc8440022088b6847f219290a60053168830696434ca19a419bc0d5e380f054e08fba1909212433de0802847e4a1221b690db88ad606c70365c0d8c0704041722b9c2c0c873d0e84be403cd41495294416c06126047e4a12216050db48d8e036303898080285ca42b602b5c105c857617752faf0b910b2743830401485685ca82d80c24c08fcb08c484286da82d8a865847f22a7d14dc0a6f048b250244a3c192912ce340c0b5da273c0a80302a0ca50a7f2d77075003c403c9c0952d04a0aa0277e1c0c8bd60b2a143e5d4f05950a1f2ea682ca317485bd8b37853f0261c8af415b8aef4d000324c15250b948ab60557819210c928c6f2b03062e2b6b0628611b054943ba2cf1067868a0702ad02ad8095205ae047f2152531da33d203f422ff81e6e8508028481ec90f50b09319ef8172167c08669066f819d40872045c57e28c06cff1cc0918284355d0d5a86ae4334819b00cda06710677810e408b8a3ee422501154802c1729192cb094570521b691b74965242ba036380d9a0bba439301c94189e564a2cb615260952338d03f422ff81e6eb3af02d70bfd065a098f542ba815d00db486dc4b8f036381b2e0dcf06eb81358272c23f92dfa8dbb46df256405e6a0a0e06c701b280f5087c5437481b240e2804e64272a5df84c0607b243de229f82d7686964697a1a610cd2066c0336819c419de043911f72117108aa8f960a9285b219c122adc2dfa8dbb4370236380d9a07220394b32282e5288bc64b415250af20bff17d8a3cdd0a58336d19ba336799b702d5c2eec1517654d0a070282014140f6487a84b3122d5cb54428399b242d380ee8b36851ea162182d8b36299b202d5c2dc41dd210cc0b57612122933a1d040142e529848613a847e447da36ed0dbc95f84473036380d900ba7041721ba40dd00847229505e113bd040159532375d1b2e06dc66870401471321c551b1c06cd036d01b3008fc88fb44671794832522a18d0ac23f9122c8c3642a082a7d0a7255d20b50bb3a0ae4332b15ff0401436301c3827ae20ba0db495bc168f0a4702912c3c8334868682388b47847fa38190e088d8e06cb836ec0db851961a7e806a16ee856a4d9e325a080286da436e236381b2e06c60382159b998285498200a23fd0a9286c606dd81b900e1c0720041721251170e18dd42d3215200a8a31ea0a92852a053b878a823f4cc102e54295d350c17980bca109611fe8d8f4364a1b200d9406e506df04cd024a410050b948aef057710a68200a1b18613e0401447fa17290d8c06d006dd81c381c4c082e424a22ee9115c0b87021922fb82d342399847422bc219430d93c0895241adf05ca464b2cb59163c0b86088aa196117dc24b119750c9645a3a16990b30063a606d0426081b32c10b7e863b431ea86da46db21b711b1c06c806cb81b181b9c0dd703820ca9995bc36ed1b7c959006c701b280dcc06e9070301b240e2804e64272a16014c060ad702b604c282b93297871301bb195341525192c8ca6031b02e18151e06484a7c9c9f8200a172909caa52a09cd0549453d01140650889df5853218d8170c04e94553030b8333415255c24a52342ac815440aa80e064703a1c111b1c06c806cb838980e4c072c072b01c9065088b8664ff3281192d0672033ab0ba832c218a16be417290c6c0666432321854ac0cc2e061b494bc7434c9d91ccec5d60800854942e4ac975155e050918baa12b0095a0785078f01e441e4c0efa44db2ac850870052502910291c0eda878943caa3c19632c1e0663a2076d190822eec0b948ee703bc83bdc0ef40eee5908a26b864828866176c8c8b80eec972157d281b190d988d8e0366838180e2a0bba4777a2b99291cc8cd5d9cb14a05230c2c0080088fe43252c455090030c6187f816f00932c3d20a92877c429603bbd6446b0b0047f2c455090030c6187f816f0093230bf422e2c1952bec1525192c87764303016585dae308c47032381d2b668d8e0364032980c1c0a7b031401c981cacacee63083b7a641410754334819a01dbc940456430ee702e4a4e080b90b0b003bd030d91ade8d764334833780cd00686068b8357c604a867804e702e990a400a9603bc8100111fc88ff58dd2c4555fee0c2608508bc4513f48495024c83bdc1ddc8eef43bb21035130c04c80453011710b2c057205ab015a8105e0772443302bfd60240e06424a2363808ecc0e60944c2ea080085c958baa12b0095a04ae03c283c780f220f2618ca8c7118d0c5f798d2c23f9637e886609c10830d8bc4c69c0f2ab1b4427a0c2c011fcb11542400c31861fe0499617f0eff461b235bd0d74a09b0f92a19a40cda3115454b01b000d5c2463211917de0b7e82d7984ec23f9122c845561750efa5590a26d9148e0522029281e051e0c8795421c01e250b64a74a0a928520052b826d877d4377d0de08d8e0364038980dd4167709cd047e5470859c82a4a14800a5a2ece0fd32b214a02219a119ae866903360355c1ade06c2030d2827448c6c456622a8499187f845c8597b173883bb00e8200223f90b92b1154240024bc093205bc024d0c31861fe045c445b22138625e314958a5030d91ade86b8435d255910cd20cd603368c2fd0cd006810346885811a3e0d77034c01508081a8a9f420d01484132c8a1605cb161b82922ece9896ac519148cbb3a08008c3646b7a1ae10cd20cd6185fa19a042c08d6706bb8103509900626041b01068178ca0ee0b948c96430530e283df23df94b8680662808b065617f064a58828c4780c34a3e60a5f219490cd206c1434881a5819ac0526034a8bfa054fc1ae50d7495644336019b4617e8692034c015090f5c23f90c94b05e464b830d90d7086ba46bb2559119ac066d066f033980d5c067812f4b0ba847f21200093205bc18630c3d90cea8cef433c219a40cda0cde036001ab81aeca22a0800864a445b21171109c30d65875018690d7495644336832f889448f98e0bc1ba51bae8d8e06cb81b181b7606dc53910c16060bae0c8200a17290d8c0e26038c020b91774908202bb013402fc430d90b928d6f435c21ae50cd20cd603360c2fd0d020d7706bf085810c80899645cb0c4e8673a19d10cd20cd606ab835bc0d82a22a080088b6422e2213822b410690e24c2d02004148450b435bd0d7486690336a095845b2bfc445bc1064106e117220ea86690360016e4615286ba4336a09690d2861a836d2bfed30bc1525192c89df44f3a157109d2860e2aff0aef105d05a8612326a0130b823ed08fc8401447fa11c411cc151731bd1517444307044a10b08f8292aece82fca42e90f3047e8238adf6831515b38200a17290b04858142b602b5c15cc0ae7214d064a58178c0d4329410051c0c870446c70365c0d8c06dc047da11f910be43b2080285ca44af812c00f1a8f1744e3a590100cc4ffc58b419291aaeb0540d5d08ff464b214c814ce0f4f50ae0f778325219a119ae86690336035bc0d84c0ee60b20b7a42e421aa119ac1ab237bc50260a8205420a7886f78a5f419a40cda06c0035d152683ef280647dfc1ad41ade0600186d064a467ba33ed0cd20cde06b78361d81dc27bc45b4115445b419291aae86ae4334819b40d8006ba18160652861386198200a1b180da05e621974196211fc906b42fd017f05fc82fab43e708fe4325216f0e8dc1410184e186a0a0a5316080085c9455d8157857b470ad0b142dd8aa2c2df865d410050b02858242ba97718b2004e2856b90d988358c86850723e484d7014182298ba9a0ae4b84a0a0cc00208008418041b0b0e86df256410d94071421051c11600321dc17782bcd40dd2906c44271c262cef05415feb08fe4b25a501009446ef616be5bd20b280bff5d4f04e5530184e69149a61592bea3ee86c703898b3bc23f94afa6d924afa1f8a3edd045513f504014b820bf4487041060226c100111fc85c942050110008820ba64eb788b684fb0a878463012e0288c2858288c17250c948ba64358a19b00d8405bc127f865291f209168200233dd19f4866903360337c0d62106b42028102021cc239c0db88d9706eb8139509cc899e04cf8bddc4174112843c8914e08b908fe433a8355d1ecc23f91abe86b14334819b00cea0696067d08fb9153e84a1122d0400447f211000e92045c4eb7906b83f4217f87dd423f916ec0b770ddda170448b416540952163c575326f3c34b4420921485c860b948c2f06dda1b791b7c8d8e036401b280dd20e3606fd837bc0e2804e2450b842080bcc051d45f30c0e979a8bd140fa0859417ae22618133c099f026601ec10a082f7d077325bf409522f6507bb2bde45ee03ede080285ca43932540c727c42dc0b62bdc6080285ca425f0211c1774908f11ed11005de305a902ff014902c7886964697a19a40cd82f1146bf0311c643c100543b82ef04374a36380d8c082e4773211997a7413950dd28dd746c70365c0d8c06dc17a3012a4141c2f4d47732239c119e23da11ce23da1eec8ee652bf216c41f6e852402ff1c778b7e8ee6877325bf40b2a0a0e179d21b191b1c06e9177803dd90952bcae5e70a7141baf13c107bb212a5786c10050b948dbb46df236380d9406e9036481c5049d0139a0b94af0d436321b250d988d8e036501b340dd20722072781c542c4604e543d822618133e0bba45dd8bc450cd206960b1e214901f6e85b2222305c946af84318211a2e9a0b92aef207dba14902c788696469721a610cd20cd603368357c1a3e06ba0835818690b5c257e436e2365c1bae04e64b11825980f608a1f4613109182d9063192bf4172909cc84e549e0a25ec133e4296080085494284014240f608f4e422e28fb908900454081b0a46029083b991f6e8f76421f016c9153416b020d0bb5a43461df241882ebb483aa19a40d7806c0176602d590d3419293854baae0b92864a461b21ae10d7286ba466b019b00cda0d77034f035f80d5c0afa42be217215d70701e16ae1df20b603f7e0b5c869a0a482eb20329232f80c8085e0189d064a464b819680b9296ac452302f7831a4192938109075527b1c4384d7023f90c94ab2145a70ba450914052e073d83adc0f08078603ea83eb80fb2064d064f83b99538a852002928a6e87dbcac8c20d02dda171aa14943e2eb9c618ee196221ba37da0db48db646c701b201bdc06fa2c5f0549464b25edd08f88628036d236e9318c8d8e0366819141bdc0dfa039301c944ada64c6165eb9460d90363e4024b9ba1b1c06e1093d08fe572a8245919ee867c4334833580ce406750341035bc0ce8061a420028fb908b8844d42010107008ac84fa136f070d436686fc83d2aa3447afc2cbc5ca00c36572685aa82d5245fc6a7423b809a228fe080085c946b7a1ae10d728d764334833580cd80cde069b833981a0e069e033c08fb908b888a70226a107408380af744dba17c02b8c23f926b611ef048b2b89c165eb8ba0c24186a5c265e6e0d8c06d0041722398219418480c60331a0b928b8e1709892e5150c1a84170f018690c24b7d20b928d6f435ca6a390cd2066c030901b101a0e0cc645ef84dc9707864a928a252382a4a14b4b73c32d84f7e60a24a281602175c1d770fe305ca4c76840e82a2e2221436d21b711b74965246c70365c0d9a0726038201c94216e0580432422f38adb4546072741005202423fe174c9aa908e80d5f8200a1b180e1c082e447305a582d4077c82b6011a40b008b3e42ce218a0167e927a0c948c9734350efe459787994f11415250aac16fd428aa81f06ddc125456528520054b01494148e05225b8d0549455301558412885620a928aa60b7ea1b791b7c86c80365037ec1bde627e40242c3c16dd0b6205b3e1bf243b921f101f2e0e7703dd2315d5c0c100511fe8549420a01054117e0461024803b3c1dac081f020881db11d5e8755453b0315c0a2c86f9437d236380d900da706db039182c1ca98c10fd08ff464b2b6205b2c853205330299c0fb8a8c71dcf0401447fa17295b0e8abf03a081fa51ef48775462b8233c56cc8e17542a870c9595076e82a4ab4141dee077a039881df11dbe8771462b829d80c72b5ee0c1cacee080288ff42a4a172956682b2e16ada2adc0ab40c8e4391239191b1c06c80363036ec1c4c06fa024a212905a1a24704517a235816ee082e477721344134e04e905dd218342784100511fe854942e52b4945a768d8e037c81c88191c8c8f455382ad8199e10b752a78856c2cec0e4f424a25e090d9405f4036482ee912fe0bc70517a13c111ac04e94268882e8200a23fd0a9286c606dd838980e4c252b424a242dc0a8a04761686832391c8c86c8037d028bd11ac082e442f0a40d23a4100511fea9c7159c21c891c8c872446c701b201b2e0dbb071301be80e080494481d03bbd5a1a0a2f446b02ddc105c8eee4573a5238200a172912fe097e05dd220b908e809a748e1054942e52325959de8c3e061f818841d2e05d505d783ffd0f848f5e546a829d8119e0516562da1be91b1c06c806db2c4882a4ab2b959602cb307c323d7d0ffc062d053b0b2e00c5c08cf047fa1729192c88e7166b011f10db48d8e06dd81c381c4c072615e8abcb8200a15250b94855a0b7ea36ed0dbc8dbe46dfa36380d9006ca06cb81b681bbe0dfb036481c501bbc08fa45dd218f00a3c8a3f4513810b409a4082e4274820fc4efc23fd0a928c9642a281518bc7c315c0c5007c0574f074d462b873a8200ab2690e90081e020801d350e7488cf031c85868593a872446cb81b50543608e7043f08fa82a4a3239156e5ef211fe854942e52b2410c720f8647afa1ff814ec08cf58270549564181e950f800f864b0d0a3545890aba206c70ad850e440ab6191d08ff42a4a1729192cac5643050305c0ba80bae03ff21eb551aa08cf053b0b16d1b1c0dbb1624212511b6c8dba42a2811c00d9006cd123821be80e4a09860517a323912cc097e055b026dd5760068247b7219a40b7854d6185e06da071b01c8857ac6f460a92ac5107afa29d8119eaffa0a92a8d50b0d0b1211b1c0722064722ab811ceaf1a080288ff42a4a1b181b760dfa12bf212510a8a0470051fa6f355d8c100511fe854942e5232590b6805b6074701d980f200fc703fc83fdc1ff4877947bfa1f250f588c57053b0233c0b3a8e17438621c351b1c06c8036681b181bf40e26072301bf0145e897f04bf02ee9105c863802390269d4f14b020092896fd02380aead08f88d8e06db238980d9006fa580305ca46dda36f91b1c06ca037c81c50145e897f031e0bba8200a15250b94abe7455305bf51b7686de46df236380d9006ca037c837ec0d9207140517a25fc12fc0bba4417211c8134e28fe11ce040142e5211f10db48db646c701b200d8c0e26123821be8145e897f04bf02ee9134e20ba11fe847c423f211c020224e820b948c96471301c9817748c760cb12470424a22ee90cb08bef4aa1040142a4a586851aa08fb4de68aed11b1c0722064722a9c156c10b750ad8393d147e86ca0216980c8200a1b184a56842d105d040143630379c105c84d10a0106da037c811f1146e145a5740aba24b7ea36f937b8763e3a3097cc56d108ff42a4a18e411ce195d15c5812510a8a18a755c9a36381bdc0a1743370549436d038d80e441bcd12b00ae29155c19224a9e763e0802854952b00151449600648441722ad8085a5f0211fe854943d321ee914ec08cf15b8236380db406f9028b214311bde86ca06df012512dfa6f2a11fe8dbb06f7012512dfa050c023885e5c28b4742c2b886f1e080285ca42b103de9119e167a11fe85494b0d0a354569887224723a36380d940dbb06f7037e80e4c0701024a242dc0a8a047002ae2147914ec285e11fe85494647a32394a9e0aa70557042dd0928a15b0727a11c00d94047c428f237bc119e285e192c90b70abc865886472323d216ea197207506ed46ef236381b2e07220394161486efa1bc11b1c06c836b328630f2d0b2f061b223f9093405bc05bba50082002ac782e4c10010b92ab1b4256012b4230026de0c94aaff08340ac2d0c9a0c9f07dba14954e2c1140e62436ed1b7c8d8e036501b680d9213a011f508fe48f7830d90d748d764336833780d5c067802e426d90534e23fa0a92a9a2157c214800a5a1068077329b3951482d5c550aaaef45b303c7c0fac0fc603fd2a1e9574a14b80f0c07ce03ea81f654ea423fd0a9285ca464b2a6cd148e05221562a16d40b6c079007e381fe41fee0f7f43e4a18e411ce05a44387238790e208d8e036401b340db407220713837f827308ab7055303239446a8a3f462b192d8200a1729185e2aab420b012c009640f0e03c901e500bac05d903c123c1d550206390473828f91bf48dfb46c701b201c6c0722072701821133423fd0a928c96554c8a89914cc0a6707bba1f11518086390473837e91b1c06da039104e61156e58c20b948c9645db830f8187e0656074b82ebc0f848f9755408a35411ce1398436e236e91b2e06cd038e01c94debc1de41dce076e077baa26847fa1525192caa6d45b3016d40b6c0e8e03c801f540ff20ff714d9a14880f9286390473816910e1caa321c3d05ca464b2a9690bb80c3e061f818800c420656074b81f640ff428d514d9a291c0a4407c247cba239d46e410050b94aa444258012c80e680786078703c7c0f2429b34523814880f048f07431c8239c147c8dfb436401b782dfa5ef211fe8549464b2a8790a5c0a66053381cf80fac0faf14d9a14880f88863904738a3011bf48dfb46c701b200db4072206c78389c2740103a0a8f88fb875b81d94432ca6ce543c87ce07e301f9453668a4702910a1a03baca6d520d029d453c1057908c00100511fe854954fd870a5110e0445073ba1ce90c7208e71444a5ef118ae201202a3015580ab42902473721c891c8c8d8e0364037e80de00a3f44efa261812cc26de0a9285ca43a401750175c07ca43e02315c119e063904738a2ad51aa0a77023e25f290db48dba44b3036380d9a09b746fd01c94130c0c8e45538a3f847f230d91ade86ba46bb219a40cda0cde067b81ab80cf02739122d0e7b07d729c394e384e80454c903a471321c511b1c06ca036d036f82dfa95fa0d9896e444d1163c4e3b06968e1481f415374163c434b234bd0cd2066c033427378523814881eeca8651f0f250520e51068077329b1899e8a6982e444cf40b908c36447f235bd1aec8669066f033dc0cf02738122d064a4e15892e55060502611fc848004830241c092a283642900291c0a44219605ab8a24451fc077243b8a1db80ef40ee7077b81dd40ef2073153130e260393040e8864c100511fe854942e5218e418ae291d149a0a57452da8d8e06dd81b901b9e07020387094ad5282849442070151408ec290302d32129917de0578422c04d4847fa15250df2072206472323d154e0aae055b0953c42b60a2f424a225982f048986136f0401447fa152511ac294146c701c88191c8c8f455382ab8156c10b752a78856c1c9c8e4f424a21b200d9404760bc121b940d92082e442f012990b8095b2080288ff42a4a1b181b7606e41295a20b909288475042f015145206129a080288ff42a4a2adc0aac0c8e4391239191b1c06c80363036ec0e1c252b437d01251130c04760252826dd0b4c89660218a47b8200a23fd0a92a9024391239191b1c06c80363036ec0e1c0e261295a1be80928903a04c30151408ec09b744b30a40c0b4ca4bc42ba8155923dc2e1c777c1525191c8c8f46679795847fa325951de85b402da816d80f928f7f431c8239c0b488c57046781c39382c16760b948c965467a2edc0bb80c3e061f818800c420656074b81f091f2ea8d551bf0db64364070c945d0239c1fbc88cf023e21b69224c8d8e02ba81c382d2c1525156e16fd4aa20c8e8b738709d153423fd192ca863145f214c814cc0a6703e223ddd18ae08cf028b21be51b1c0dfa031c8239c28f4a2d051742889465d9c1782e4a16f0186c95645428a2e59424c17290bb4074802ea02eb80f9487c0462b8233c11fe85494617818e411ce195d023e21b690db88dba46c70365c0d9a0dbb06f7037e848e0871c039281251130c0c8f529a226dd0c108aae2f9706824683a19a40cd806c0035681ae448c6186a40240401447fa1525192ca8681435a221c088a0e77439d239b90c720c570bde229d8156e055a064721c891c8c8d8e036401c980de00658427921838186c9f161d0f1c2907bdaa1947c741d040f8c8f7a447386574bde4100511fe85ca44af812c80e680f0e0783a1e0918ae08cf051721be50df48d8e0364036ec1b6c9d6a11fca83b4309018691aec8cde024c819e022e410010b928c3646b7a1ae50cd2066c069b8341c0d3c0afa42be217882aee15c60b929f2005d32186921c2357e0c94933d02e4216f042c4a4b9433481980839c17250c9485d002e8830dc0c38061d030f019400ca20e9603b401da81e4e07da07e703fd81ff60b9702e7019300c9c26c044d709dcd287c28104b8383ff916bc3bda4fb8280a42900a02c2e0c3ffa18f6595e4fba0ffe53e90a01477b447c047f42cbc4fbe96fd46df21b280e28103a03f729f781f2ca7e40820a9fc10cd20cf6034801ad82f74854a0ddc829f8c64c10010cea068206b781171137484dc4c5981869083808960ce30614867ba33e90cd2066c066ba7828d0a192b831ca54f829299b9847f212004f8027d507ff214944ea2190618f6165713e7a14884f463bda0db411f21deca73c43360335c4e6e07ee481d21c510e2a86ca0366836f80d9816fd09d0192b93de8ef682a506ee461b49ec01ffc85250320a35ed1afc8d7f4334819b00cda0668067701a10e25415250a5a27a84d0a214884d868f96423c995d8e1381fb9169e27a1429109b0d338e3e5a0a92992b455b82a982dfa8dbb436f236f91b1c06c8036501c881bf60def13c009e090cd2067e034801ad8171c179b53c487c5830d4185132f4045504a3a635408d819311f2d067503411c4a8334219a90cd20cd6033a81a081ade0d6e11f7213710c3484fa0c291cd1378f271313a9a14800a4a0a47029103ff91dec87c147cb29d9910cc271c4de5275705af06318270405c853af041052fc019f211fe84950ec78233c2dfa04944238047c847f24e080b9084a24ad70ef6539627338200223f91af686be46bf235fd0cd20cd60336019b40cd006b60693834bc0d5a06b90342017210c3489ba4c3384dc847f233b80d5a05c8425123ee868381a781374a72d09b92563032003ff92cae0b5e0d0a26e08e0a8400843309c890b620ffe4320a35ed0cd206680e08816c03f746f390cd20d7b032003ff94db2743a4e32064005af0ffe86bda19a40cd01c1102d707ee8a1090e085a709bf50a40165742a4a19051dec8d7b46bf2293c0cd2066c07cb21a400d6c06b9030d29bfd14fe18d50c2917b0453f0614936589bc84dda8ef642a4a32594de80ffe536b98d48320a6f3c6bdc1494148e0ffe477b28a983e0c9b7d4dc00ffe4320a35ed1afc8669033601ad819dc06b911f728f5c30d49b6877b41525192c99b907ff29b6077b464ad3b1e5bf632568ab70b7ea36ed0dc08d8e036681c880e5206494324218d82a0c57e210cc0ef6536303ff90a4a68523b1e16fd0d0a2291c0a4417bd0f83054943d123bd914ae26b1421f058850fdc86cc436681c542d580ffe4b3b82d78a8bc98bd169c269f5352a5bf51b7c86ca038a059dc21040ffe42d487ee935003ff90b5207ee4c7690828c769677932289a703a1c3ffa11fe854942d4816a00fdc98f54c7681b691b6c86dc46c701b201b2e06c606dd81b881bae07040bbf03dbd4cbc855202aa814240f5ca66146b7a1ae51aec866903360337819ee0d7e033c01905148c052407cb21f0511ce08cf133504105092a044a024a222d9114c24e948e908ff449f01154092888b644470225c093c85be0fe5103703f9280643fb4100511fc84e64272a2598130c260303e0a14900c828d7b435f219a419ac0690033d0347c143e851142a5024b8118c8519041784ef47cb415250ab416fd5149836ed1b7c959007ff236380d9407ae437481b240e2804e64272a25984c0607c1429b01490213819060a92a5f8130c215682dfa8dbb46df256401b1c06ca03d721ba40d92071402732139512cc260303e0a14d84c3225f91ffd0524213b25634bf906da485126128c768545c444285ca436d21b711b74965246c70365c0d9a072606eb81c94216e04e64272a82783244100521b6172a454c192b43e0a148431623e5a0c800ffe45af1d0e85af2293847f297314bb825e84b7ea36f90d9407140b3b83ff90c808d7e4336033b80d5a8f66094417224bcc16aa1ffd1677471321c510e2a8d8e036501b340db40dbe0366259c92e9819001ffc9677438a21b281b7c16fd05af18ed86bda19a40cd0257d03f7242090b5c709a4b620ffe4320235ed1afc8669033601aa80d5a42f2080288ff4841216c01c4c8714438aa36380d9406cd036d036f80d9816fd024a223ed08fc88df21d905494303059dd0fdc8e264713a1c510e2a8d8e036401b280d9a06da0372836f80d9816fd12c3a15484b2e257d05af0884c4afc192b52bf87c18200a23fd0cd08cd74334819b01aae0cfa02e4241050b80049503fb2125131ba05b121db258545af221383e0a95f04afa0b5e0c95a95f80a423e5a367c10063e72100211fc8668466ba19a40cd80d1e067d041050934092f0289216c412cc047e4467103282a3065889c105c8894223ee86aba1ab50cd2066c069b81a780ae215f222fe35fa099a27fe16f62cfa0b948c964617817900c50060842fa02f9c2f048dfb46ff21b200d9a0e4e0388019610b88169a0a9285ca464b230bc1b7686de46df21b811b1c06c8036501b341c6c072206fd837bc0e5210b706472315c0bc80628050b818210cb085f402a3051d82a4a14a1296c918030d43a9d0c0c1db20e9a86060e6d0545023b1931927288ff825e025dc86cc2ff84db4309ca5f4545c2eec243d4a450596456b0401447fa80640b00978d056b815b009289f5c041722e1c08ea23ea4314249e92878c9682e523259187c0c3f191f0e064382236381b2e07260392042dc0c908649431b1585885924608200a23fd117e046242351bb9390108fe4325293d80b909c0843310126820d6914f153f064a46aba1ab50d5c86690336019b41abe0d7e035d041ac190c865e0c350b870fed04e544cf82678a7ec36ec1bf45e8a0c540ad70b3d054942e5218e42eca24d60647a19210c540ab605dd2267c272c100511fe854942e521c891c8c8d8e0364036ec1bdc0dfa037d0125108ec1782428f22678133e0a17441722ee918ae22a4446b013000aaa28be4928977044ff24748325219490d8086c24334819b01ade06b1266f05980b4b08ff42a4a1b191b1e86c946cb236380d9006ca06cb81c881bf60dbe037c0192109288a170553953d82e5218a83eb80bba42ba05bdd0b0086cd02cc01c405a3423fd0b9486390baf85dc11b1c07220647a19210c5410b74afc02ee91c9c849442ba01b2008ec0e1e0b4d07ec47fd218183d04100509bc099e0517a2358417417290bb40bb603a4246a834f0afa847fa36ec0dc804a6092908ff42a4a36ec1bf4049442a28a3f8767a25d82e4a18650bd430da2fc435be0894053809dd064a42e4216f09ec419290cc0170a0cd833ba080088fe48a62357d0cd2067502ca88fb908b88441024ca4518ada0c8f92268545c2e4213a01dbd08fe45fb845311abe86b04358a35990cd20cd60336033780cea0d6e067d019b8486e245a1c0c870446c70365c0e4c0724422505950325277b447dc95b7422a81851192e0b2f2aeb0401447fa1525095223d245ff86fd10fdc074203e803ee80fda078a07eb81f440f120ebf08a62357d0d628d664334819b019bc0672033a81a581a9e0cfa0361019b80eec852d11fc2291c0a440f7b47c7289a0318c059509ad077b408b89d8f046785bf408f8842c0238020b90928882f024a844d847f28fb4463ea3f2054fa12851f741929196c05950ef69a5682ca88b782dd02ddc0b2a7442191e85a64ade072285c7094786138456824c9005867ba19f10cd20cd6033a8355c1ade0d56045ba1721433e186641e817220c3284550c290a9f465b0b7a82a4a14b0b5048f200f3a87a203cd03cfc0e6a0ea6077d03cdc0b288e020a92a3bd479381f681ff60ef643f72295c2c4285fe0a8b8ffe8200223f90b2a23b4420481028088007424eb8179191d683b980ef0076d03ba01d3847001dda0a928a5711d1a1d401d6c0ece075fa58850bfc15171daf239b44ab81e140f2207894b10a17f82a2e1e5620d02383429701e180f9a0fae03e8258850bfc17914364a3edd1abe86ca1134043510cd20e4f07bb21a58216e163c4290858947c3c8dfd0f10078a45fb23418200258850d8c8d8e039108d1c1f7407ed03e888d612a2e0fdf4835a17f00bf40c7f02d40357d0d6086b146b3219a419ac066c066f019d40d2c0d4f06b701b080cdc08b7422e28d693b0c88a70b79040d8e8ba2258e8848d3846aa15171fbf064a4835a357d43e6956a433481980adbc23f92a2e0fdf4835a357d43e6866941eb05fe05fb08d051f3c07e40a8f07e88200223f90c9494d44bc8a357d0d6086b146b3219a419ac066c066f019d41a9e0d5706b7835b819f4066e022e28c81090004a20453811540b90840d45a785bc816f48619464b861489c508fe85fd82fdc17fe07ee03a101e241d7e745e0b948c9645db81770186e0c3e061f818840e940769076b03c980fb207e603fd08b3845e8a2fc07ef22ffc0bfc0f4647ffa323d0e448d8e03630588477bc15e41deea25f49d022ff80d8c96381fff0596456d04a902ca83bdd141c22e642bc84e8144be86c646c701c88191e0fff42929e2587ef28b701e8c96214363236380e440c8f07ffa16a4fa9c15253c4a8525052383ffd0f848c8f472321b200df4201207af229d8119e145a0a9285c9429008ad01ffe8595077ba14a814ae07c247a32141817fc12840f12247dd38900cf7467d219a40cd806820358855e04dd415c80ad42bfa0a92852d1def1e16186d0591430895b78b7ea213864b232bc1d1e07484551059602b905818767076143f8c15254506172a080285ca4391287ec392414b414ae3d1e080288ff42a4a221c088a0736439d239b90a120976053b15d382a4a1729156e055a0b7ea36ed1b7c8d8e036501ba40e4407140273213950c90a09e0c932278455b85bf51b768dbe4370236380d9406cd039101c5110348880216e220d110b817290db407221109a19251b7c86e0462b018a40d9406cd038a18808364a4409106c42dd11a41fb1087c1e821d0c843e0e6d0ea7421f076087a3210f87ef41729192c8609030503058182e0caf02ea02eb83af01fc6080285ca5102888e91e6ca24746c701b181c4c223543922365d0fc410050dd20722027321925446a897a028a01c5511f486cd047301b3041745bf52bf08dbb462b03638aea487f82e5432590c908649431b018a432c463b42a2e2221436d236e92ca48d8e036681c980e4a10b70324218d818de541e317410060e4c8e4f4394a36380d9406cd036d01b240dc0884e1b1c0dbb0713087d4080288ff447da11f908cc046427fb05ca436321b311b1c06cd039101c5442f619260b9486da46dd236380d9a0e260392819210c928c6f315d0d8e06cb838981bae04e6486d84e586dd21b350bec357d0d62866903360355c19f4552a0b9285ea29ab0526153f05c945df84ec83ea280647d34233808ca518a0a70044a13af06de46dfa1b201b2e06f406ef179a836d21b711b1c0d9703630375c9e0c3b790b643d1e0e6085b20e99074e42d90ed7822a894790e388fe86afa1ac50cd2066c06ab856dd0d848276127e04a00beb08b7820e045c82d80ede82d8073190dd030d91ade86ba4334819b416ee82560c948c970aa78c36847f217250c9486b9435d255910cd8066d032d035f80d5c064042e4218d109440c2605ef89fb82d6077689c1209d8de40de782d882d7c3bb42d780b5a1dda11fc864a4330012882e1432591bf407260886051e88558e4f8200a23fd08280415045f8118008c20462048f8124009220ecf076b0207c0822091709c10172116de05c010c0216b074f43a7942f220120eab05ca4b29218a418ac62020a92a171023e285b842b09d6d453b01490757c15250aac055a420d05ca436d236d91b1c06c80387038980e18059d42f202ee917cc16920d8070420bda15f20c9486c00a9aa1508329425d828ac55c02a4c19a419ee245a40240755508ea84cd42a2076c42d88e9e82a4a17290a4a0524052303a9d1d5e87594284825d80a2a86f9437d237d91b1c06c8036501bb41c4c06ea06d701bc4138c899f026602ee909d209df427821834229415251d3ca12842ad0142408f88ea74292814880ed898c60eb321060eb6a11f10a4a052406db23a9d1d5e86c804bb01be828ac83c041e6210e4207059c42b50762870ba1c311b1c06c8039303918216e06484324a18a8fae415251d3c9e484284883f0420c076042d49d6d82a4a2adc154c81720a929f5303b0283ed267a0ea742848790474f4152538100e9e4eb6a2adc0ab47a260cea04a2116f0b4e0fa982d583b0482d40ec0a0e245a70830d1aae86ae4334819b41abe06ba09ea03a790b641db2418885a803b623a793c90854942e521424087c160e4f9621b691b74965245e7836380d9a15ff071301c980e4a04e545dd242dc17dc19221d8e8596036e215c81b2e62be270408fe4325217210b7205ba0a04a19a40cea0d6f045ba1869094406600c5a891685a78829c0b9085b802dc816e8281286690339019d40d38045c457d21598226c355d0d5a86ae4334819b00cda0d5f034f01ae883a42f3cafd4192927b217221ade86ba4334819b40b7205ba0357141f903d81db10a4a0524052303a9d1d5e87595040058390db48db6436e236380d900d9706fd038980df4071c408f09be04df814713f1614561b1c1be63f360ea74523814881d5e875950340583940d4087e481d238991c4e8d8e036401be41bf6818a1b4ca0661b4f06da46db236380d900dfa037d014790c88145a10cc04380b0725f303b042cbc3fc407555009221982c1c86da46db21b711b1c06c806cb837e81c4c06fa06eb81c70405aa03a5023a7288fd3430bc0ed885250292029181d4e8eaf43aca42080a2a897b028e2267c6074172931121e8203b623a9d0a480a460f96213951d5e875944bd8267c5dd480600ed89419061b235bd0cd20668069f8701d280805a90753a1d8121041e7f4563015a80ec4889705831e0482b51bc9900483a9d400418890b0722198186c8400447f235bd1aec8669066f019a019ee4d7226b68866021c058390ec086da48511ca28b3ba38991c4e8d8e036401b680df20dfb0b0722198137c09bf028e014540eb28eaf429b030d911fc8d6f435d235d90cd2066d066f033dc0d300678054fa117114fe044a122d0c964f4481d813f089f8c03b127ee03e841e6503b623a9d2cee8e264713a1c511b1c06c8036501b681bbe06f403770393c2c1c886604df026fc186c8d76466f019e0116e845c4453022381d8e89e744efa183809d2865846170a068fd301db10a4a0524052303a9d1d5e875944bb014550df286fa46c701b201bf40db6028e226f8b0747e6c1d4e8a470757a315c0a2c86fa43640369c1b6c087e2c1d167747132389d1b1c06c8036d01be41bf6160e44df026fc0a38051503aca1484757c7e2861b4558837cc10011ade9f164334821b80868445a3e1a1f800753a10e0f12c17293e549f4203b627d842d50177604e327acd0d900e2e0f5b07d701774864845f781c892b781696080086b8435ca35d919ac066c066f034d80d3c0678057d21171083a15a609781f5a46c701c880c9085ca4bbb15b682e521c381c4c0bba46378169515dc3b1e08008c3646b7a1ae51aec86690336033780cd0069e033c02be90af888b7422e2107408541036080085a90f928186938108d574334819a03e70886e298d040046af8701d0d5a86ae4336019b40d3c0cef02be241fd085422de2c1c902609cd07624f8d01db10b520c3646b7a1ae90cd2066d03571c0782e4a1929174c9bbb46afa1980a9dc62242c1c8866061b2100111fc8d6f46bb219a419bc0668067b819e0efcc7a081d4e9ee10f7981db13112160e4f4c07ab11b1c06ed06fd038983d6686c8036b01bc00df40452028a8277d1d5e84e9429081d65099814720a480a460757a1d6512ec0515437ca37d91b1c06ca0376837e81b5c06f1028e21148099804e913bf05ca4f6501db10a480a460757a1d6512ec0515437ca37dd1b1c0d9706fd038981c5e051c428f22fb81774860d02b7018b82f4417293112160e4f4c07ab11b1c0dfa071307acd0d9006fa0717014541d5e852103aca14710a3c8bee05dd218340adc062a0bd105ca437503918138c8649432422fb8ac0c1729192c86e9037c81c88138c85150324a192117dc0eaf4314018a817748521038a21d650d940c6e0727865882e5225d8137604bc0757a14840eb2851c46fd237ed1b1c06c803910389c317619223cb2076242b5079b03cfe0ea74ef321494148e1e290ed905ca421f058390db48db6436e236380d900d97071301c301bae070402cf2139909ca858045e782fbc5dd479903cca0ea74841210f81c4c908e2c1d09ae3bcd1e3103b6240e90c0c0e264753a3638148e0e170757a315c2cf4790d3c989e3103b6240e90c0c0e264753a3638148e06f90757a315c28b4791c2c1c8866021f07894753c1b691b1c0e2608411e428f2087808753c1729087c160e436d21b711b1c0d970387038981bae04e64272a12f017748bee05f785a58292814901d4e8eaf421f025d82c1c96490a2b0eaf462b814592c3c192625081ca7186d084608a5078603c403c5d1e3e1e1848a621ac50cd81df7467d11f78f01247bc8fbc10010b928d6f435ca19a40cd8066806af8341c0d3c1c11026e27148174c898f02f8010350ac840da186c963e161d0c3646b7a19a4080088fe4334033dc28081284022e277a045bc45311abe86b146b3219a40cd80cde033a833e80cdc0400447f256742c96845c4b79022588a2410050a9285c942e5216140b581d0a42fc82ffc17fc0bfb05fb876143b84895f025881d480f100ba646afa35993aea8669066f025380aac055a0b7ea19d40cdc0dbb4a020363808b88ddf044709df8200a23f911fe854942e4a7681117e0460075b81d780eca076c4eb6a2e990a5a188904a70357d0d6086b1447d219a419ac066c0433019d40d2c0d4f06b7033e80d8408b74ec30744048b4764437e8856a0ebaa5bf51b768dbe47f7a36380d9406ce070301b240e2813a0391b1d8f0b7e9d7586dda36f90dc08d8e036501b340e44071403949d13822a9bed82e523259176c0609030503058182e0ecf07d701f900ff005d405d701fb5297285960feb1d6d3ac907e80adf2357d2b3a4afa08b88d5f433486758200a23fd0a928414045f811800ed8852d0c44847c82e4a192909521d300ea401f401f740fd705d32357d0d6086b14334833580cd8133d034b01a941a9e0d560361016a80b9095b74e8802de90cc01c18346108fe4e9981ff00fd015be47db85674267a0d5f4358a19a40cd80675034b01a9419f406c2045ba16a80b909d1037e10549429685b9cb71423f90b92864a43c301e201e3e0ba646afa1ac50cd2066c034b01a941a9e0d57067d01b080b5405c84e8802de9122c8cb604a30a9f8e859d0e82e4a3ee8207a940e174d054942e5214b4c46c56dd0b7871ce0a92852d31a9060e09e51cea0a9308ff42e4a41a038ea856a0ded872a90ebc078803f202e7809521ce3443304e810d8c8d8f4364a36380d9006ca037081b941b7c16fd094201171116e888e04530731039d212520a5a5bee0a92847107dfa6cdd170e0551094d1cc10e6825bf51b768dbe46c701b280d9c0e06036481c50e62c1729207405804324a19210c5405f617750465210d18ed0c7aa1b691b6c86dc46c701b201b2e06c606cf01c10391a3efe0a928a7a02329cac82a4a293c0a5407c543de21929186c8d6f435d219a40cda06c0034c072c5192e05403901064a4329229bc153e8a7f297d05be093d0bcf18bd04a939410b8709290458094d0d6f435ca19a40cd806683897103a31130b6f0b39107639350c96439301cb0aefc227c41744220b7ec19a019ee140409420592d08b88400447f21264122c88a70206a10708c0c10050b948596057fa160915cc0ae705dd220b90bcc089f222f057202cb0aff847f21ae92ae8866d034c179c847f234bc0d526f9e09342dea21ae58f20cd2689e38d49c6c287d064a4329223f90c948661054fa1268abac10e07dd42a3c333410010b929c63455d815781f749bfd206d1284061b235bd0d7286690336019a019ee0d0704dd2137136e2894f0254040f538841a8e46b7a1ae50cd2066c03340341c0d3c70ca1a0e09ba4db884dc82e4a47dd2a868cf742f71bd98d0e06528200217251ade86b94334819b00cd00cf7068381a78207a9613426e217c0131e1c12206d1613426e210010b92896f02f1045a8206c1929192e708a2df616e2481d21c5131da86ca06df16fd847f21929196c0c36435d255910cda06980357064b054fc474c47f4559061b4363870bc2be90af88857041f040d8bf50400847f219290ca49409433001988093410ba0c3510760360019290b909bf90dfe06528200217251576055e057b245fc34f4196822fc913d190f064a4330032f80c349152190d0bff05ff0fdf8291014943e64128848b463d528442bfe11fc864a4adba1851192e06610bce0b7a83252357d0d608669066b056dd1adc06600c290b7a43348d4f8855903a886b812a4b1e419a40d0413720b948c964617830f8187e05d503040c8f82b90aff8334819a0a024100511f6842008f9047108f905960b050d8e1bbf04014b7d8635120748e26438aa36380d9a06da036610ed8db2091682a0861482e4a48e0325410010b928d6f435c21ae50d748d764334833580cd8066d066f019a019ce0cf7034081a340d280d5f035e01b0019cc0680068381a781a9c0d7e0357019e0137484dc4834012b036ae1b3a0200223f90c949b6b4db806e29100e04810242019492c641b5b351d040042e4a19290ca4934b0a5f216f00cb405b902a0829fc142c196e0dbba2e580bc40997442b82bdcd85c1725174c97e802f802f7c15ee695e36dc100208008768022e222dd0838618e11fc85c844a3058c836c687680820a126422e4100111fc864a4a5f2201c09021a8e4329212d416ec68de0e4c0e462c29064a4327032fc0cc40a8602a1015000b908400447f2172536840ba644cba17880bc2040604070215c206c0641361b0400447f2263c36706cee11f690e90239082e822b08b78200223f908801172080088fe42e4a192935ec8a5f0d83830d91ade86b9435d26a390cd2066c0336817340cd00cf7034a01af01a0e069e06a7035f80d5c09ba426e241a012de05e202f081035098804c6042b840d836168cbf033102a180c8205c8448b216e82d54689d150e85b90d17994a820021020186c88fe46b7a1ae51aec866903360337819ce0d07033c01371116e84a1027c04568200217250c949a36464f0327c192e1a6d4d6d240dd1ade86b8435ca1ae90cd20cd60336019b41a8e0d07034c026e9153e84ac04eb04d2d15760abe161d040042e4a6aa915740abb02af017480e800f9e03f101f900fcc0405020401730230009ba426e230d91ade86b8435ca1ae91aec8669066b019b00cda0cde034081a000d3c0d7e034c019e009749036054fa3ee914dc050e0802a22dd2df6045503f42265d0c6219063508693e080088fe42e4a12b0174c8d5f435821ac51acc8b770334833580cd80cde0341034980d2c0cfe067d019b809b88a9f448b25af4081a8429042b09478200217251ade86b94334819b01abe0d0705d3212b04dd423f90b928c3646b7a1ae10d7286ba4334833580cd8066d069f8349c1a8e0d07034c02c1813748a9f42f1025b8161c84980a7508fe42e4a6930349e85cd061b235bd0d7086b9435d219a419ac066c033684d2c1a4e0d07034c026e9153e896e024d053a832085aa85978b7a836d236d91b1c06c806dd81b888ad410010b929a1b34470400447f21014186c86b8435ca1ae91aec8cd60336019b419bc0ce6068381a600cf009ba454fa1171093009d6089b044d08b91a2e4325230d90d74866d034c032d854fc55c42d54192934421a2943c201e38d0f441a020ec064a46af81b002f0a194a0b92909f20eb064a43e681f840ca49075433486c0825611818325241a0251c0c364bc2954e85bb065282e4a19290ba005d1061b818700c3a061e0328019441d2c07da07e703fd81ff60b9702e7019300c9c19a70cdc83ff92f3a97a142a50679119ac0d0e0345016e816ee08fe4b7d81fb9125e04990cf2a67b133aa119009b909ba44eba341d139e866c04f701ae430d4678c8c0c35b8cddc10010d000d1f028805fa009748c364201035bd0d7286690336034dc0d3c6036080084b404b381f0518ae08cf0ce3066ed19ac066a0206a13181f2c97b74473995d820021ad91adc8669066b01a680d38066a02b482bdd10ae10361a0c06b830b308fe4320a35ed1afc8d7f4334819b00cda0cf7035b034bc0d7206840820a186909b88614427c979c8200223f9127c04800cc683ff90c828d7b435f235f91afe8669066b019b00cda0668035b0349c1a5e06b9034201869137484dc430a21504c32c23f92dce07ee4cb5a2d3c2f36997a0c34a11e432ba0f964c3fa19a40d2006b60c7b263540c28093f30d5054a053f815041f2c88e70cae85ef00f82996e466b035b80d7063260800867a068f9856820022cbc32941950083aa19a41a6e0b7a4354233581a0c069d026e261b42be41525156e0aa60b7ea36ed0dbc8dbe46c701b200d94072206fd837bcc98c61a530fe8669033401a401a6e652211fc98623259040042a4a2adc154c16fd423c836ed0dbc8dbe46c701b200d94072206fd837bc32620f964b26010350ae216f242be24280677418e40a3c8c8e462b8a1782fa0bba84a305c88c4c05b890bf218ed0b3b81e89165e08ff4c7aa1b691b1c0dbb037201c9820ea8669067b033dc0d2006b603fb2642420828495024a211c431b60b870c53812991f2c84580bdd229f87b7c23f911fe893e02400125108ca18fd07cb229fc31aa06140aba061a82a4a3259314e97b742a3158582a4a1510c53c29fc28d4100511fe847e447da233808ca0471047310128200a23fd1c4c8714438aa36380d9406cd036d036f80d98047e447da11c411cc18b6092908df045704a682a4a14f8151c054507b7a3e59130e1466080288ff42e525bd03112047e447da233808ca082e446f9897830a061a8200a43ec47fc17290db48dba46c701b341c4c07260392842dc0c909111031c0bba823f223ed11cc18ad4463882e867ba430033e4261c17fe137211ce0639221707040b030c5617750401447fa11c411cc04944c4f082e8473818e42f7808fb436d236381bdc0dfa050b851e86dda1b812bf08d8e0366815b4b2445e4cc3bc12511b768dbe4370236380d9406cd039101c500e5210b70324a18a80c5062020b9486da46dd259491b1c06cd0315018a01c4c16f717750400433a835bc2de408b7422a8229c2fcc186616ee17e9447f224f830d285410250861b10cd20675116f08570ae306b6030a0531030d4602c308c1eba128c0614454fa1310bd1c10a4206c355d0d5a86ae4334819b00cda06b6068381ae809b8861a427c8614850fa1441083c231a0b948465023f21b691b74966d46c701b340c540628071302ee92cee5bde080288ff42a4a172916de182903d125a800a1217de0b108125114f404650ab0211f9089c06da436e259b5105c8d8e06cb818a81c4c0dd705dd259dc09a01396304e10d7153f10760200219a00d6c18160206a229c2c968cee433c219b019bc0d0706bb013710c3484c40c29180e466b0349c2d7a09ba4683a19b019dc5bca0cec5bca0ae22bde0d9220ba206e8d6f435c21ae50d748669066b019b00cda0d3f06a38341c0d300b06054fa14d40a6c07c145b785ed418ae08cf03d1226e912cc09d60517a2c390df88ac6036681c3459f414e054fc10d4b07c2ddcbcec1001107c12ea0c28840d46b723358335419a40d54170a19ac0d560b850dbe436501b240e2816210b3b959082002106825c410011aae86ae4334819b40cfc0cef04a3a22d9109e5036211e40ea12cc08cf062b828bd0df286fa46c701b200d8c0db609d0047e82a4a28fd2ade5c921f2c88cf062b97b7828ca1469098c11ba11ce06392d1708cf062b85a802cda162108fd05494b2ba14a80c8287c146bda35f90cd2066c067b834bc20828a6e153f16bd081b1782092908fe486b82a7d093411ef2083049a153f1574186d04e80a01089608b90432105d06fa49ea847c8b3b103a8473082e82fc96e286bd0c678acf85c9831b0666824a2574032c436ed2bf08d8e056b838181c2e0711039115e98b1e2453086bc1b2837ac15250c720545023b0a3f8200a15250b948508027321395099c04cd29fb05494713256691b1c0ccf2bab056c105d08ff46dd8373c1bf4070e024a211d8147e85a642ba015d426a423fd0a928aa702a3015142b9c1252080288ff42a4a1729192c97314391239191b1c06c806dd837b81bf40e26039301cb00df40494485b8199808ec0658451fa14790c5004d202688285d1774882e429e0130011ac28be2e7894f92c6f05ca4647a19210c50062a085ba56681c9c8bba4364015d0b92c1729191e86484314018a8216e959a072722ee90d900574026901c642fc437b81bf40a170a3b0401443d821dc417410050db486dc4b04a36381b2e0ad703630375c0e0805804273215d4097c20ba0dd28dd746c70365c1b7606dc0b7e84ef024a42ff80a4a0c3648a90641836321b251b1c06ca036d036f821c088ff49f6054989d021b312dc85bd20b541722192c8725039495a982a4a5bc42e54112422e41b190d98962e486a236380d9a0cce031a81c880e2a560a274086cc4a8ba1b340e2a40ea0a9285ca4b68a12a808e2167f447da18a80c5006da46dd256681b1c06cd05dd21c980e4a570211fe854942e525b0d0c5406280afc0566809288bba44ab0119418de110a08fd08ff42a4a59fd156e09562ca916a02c4304b4025b053a8290814d854fc152511ce063902a201330147e8dfa46fda36380d9006e90713859dcb11c16a40bfc0c3648a906408374a375d2bfe8d8e06cb818a80e4c0724219305ca436321b250d988d8e036501b340e440e4f038a842dc2cee06484b17219250c6a56062c4286cc4a8ba1b340e2a59de2c3411f20d901b7a0a742a7e11fe85494b3ba41990e2884aa04ab01b281b7c12522ca410902ccb05ca437481c8809cc8c8f425e15b6881a05ca864b238990e288d8e036501c881c9e10b70b33065882e521b692ca48d8e030201808a7dc545cb10c18d8647410052a2e165221db106d2a45089709db054942968295c0f2a8bfe1df5052d052b81fa117fc3cde0a928ef642968ffe8324a551024a41b691b748d8e036681c980e4a4326098c592a280822de14fe146627aa1bea1c0c0722039481601216e05a20c91074e421f0ea68382a1b343764451835c41b7047d423f90c948a5e052f8a9f8a7c8c8f82e5238980e300bba42ba05f884c701314543c315c6474143028b432590d8c86c946c701b280e440e4f032c242dcae8c18e088045874375415250a1058020802843c021d082e872321b2037d440d82d54189428941b691b748d8e036681c980e4a10b7191d040044dd226d90850086f081b0401447fa22fc08c008fa1d3d05ca436d21b711b1c0d9707130375c177484ce09cb04cc09cb05ca4374a57191b1c0c6f29f70bee1775044c09db05ca46dda36f90dc08d8e036501b340e440714039495c182e4a2e990c008d5f433486b582c0215250b8c062a0324a323d199e05a005bf95de8aee85ca8333065883150b378374a1bb11b1c06cd071301c1417748ad70b01062803910649827324f4c4efc18a0324c1ca50d9a1b82192c8dbb4370236380d9a072203948561432341ba52afa375e08e423ee1fce8bfe0f3d0bba485b958082de09168835845307a3c363838741834097804e649e984f086b7861986378bba82ba0bba8a82870482e5232591c0c870446c70365c1c4c0726039202ee90cb090b7031a8648844f810950b3416320b948bba4a9d2561071342fe817ec2e9a229891042809141a0b010c96471321c511b1c06ca03910393c216e0658431b064882e5236ed1b7c955746c701b280dd207140273213950978420e0c5019621b1c04cd2133064943150bba863786488547865885df0ba686c70365c0e4c0724219d0b7b1975096e174d0857136f04bc09cd0d4f16f506b8466b01aa05bd418d0320c37e91bf68d8e0364037fc1c9c42ee0c9486b14336033e80d8411d1207b0d6f433494be86c70dfa8234849e82a4a14b408ca047e424f236d90d901b8a184e054213f5040146dda36f91b1c06ca037481b24a82425dc417419291ade866905bb01b00329447dc2e4418510ca48d6e466b06c185bb94098a7c8dbb854f047dd2a78186a11fc8cf705bb8916823b051e88708cf7886e05c882e5242a8177484e6484c0e26832521a181a2e06c004e701949184e13f20c948b06469fa1a850cd2066d06b7836180c328c270ca50b0643348d3f827321395099c42aa156e19220d9286cc436501b34a884363d168c86c81c3d06c64364a1b311b1c06ca036681c881c9e071502e52325921a890b70637818d80c928bba4627865886cb87248984882e86c701b280dd206c9038a01399105c84be17750e261775109809cd0d8e0e4506c81c8d05494284014243d24152514ae0a4e0ee508fe432522dd816ee504e0b928ba6430021ac10c7c0cd603628cc68200a537809e4882e46efa13341b1c0de70a03054943632363d1b1c06c806ef81bd009e485500a050bd6198d040042e4a2fd817f40ba646afa35990cd20cde033a819b8116c88b7420c010d0206c14e4276435d9281422de11fe854944ab024dc23f423f90c948cf703600474448b415252774140f4a4221480155e055102aa052bc3bd435d89ea410050a928a570527814a80a5a07a143e521f010ffc8bfe0254815a80b60148746c701b181b9e0de70a49210380aea0aff4703a1b201b9c06f00a17a130427841005105c84d5044f814000f5a8f6e429b029f8130e1169153f0c2f0703038d89ed41de9080288ff42a4a16b828c807ad444f8114028e284aa024a236ed1b7c8d8e0365038180d92146f105d14620a37215d4a31c100511fe882e436321b251b1c06ca036d036f821c823ee09d451620ad42bfe080288ff470321c111b1c0d970363036ec0db81087105d08ff42a4a513c286c8936025501145092890880dab0401447fa152515ac0422044f0510d0954049446dda36381c0c50fe08fc86dc46cb81c1022a02bfe20ee50120872884e116d0400433401035186c884e2819056a02d8050bd0d900db60703850b857fc507847fc100511fe88fb423f210c0126e082e4228a1b191b1c1b560b04847e43822365c36e41b34382c50242e441b581c1e0451424e858a82ba882e86aba1ab90cd2066d06af81ae89ea424590ca48cfb466f0d8789f313fc880306b1820c040d845b235d919bc19e211fc864a467b81b0026ce245a08008867021b040d858ba16091c1e86c81c0f1086105d056a058ba38391c1e8d8e036401b181b760db6070381de911fe854942d802bfd27d484aa04ab04948200a23ed08fc843021d905494617815a8162e8e0f43640381c1c6e077a452b814b40b600c0f0b0505b9033006528473015d45a3c1b206db441ac61b41bc10d901baa0e44323e0b0293cd0b230d8e0e1511270e150675433c219a419bc0d5f06bb133782b502d7c2c142b5812f40468084b040142732139512f4099e105d046508fd088f081b04014433012a426f007ad49cea19a40cea08b7422e22298111c1333470721c251b1c06cd036301c281bcc13a14210820b9085c05910feb13100a930401443d021d8417433dc1abe138103d0a45309cbc233c23e423f9250808b7422e2223826668e0e4384a36380d9a0dbb06f304e240932245a11fe8549449f0115409288f6e4507912a886b06ae8200a21dc10f6082e4363236381c1c056a05b7858a8200a13a826b4136603d0a21dc10f6082e4363236380daa0e0e0999a23fd08a2849d02b5058a82e086528200223f9229810754334819a019ee0c3646bb233780cf04d3e20ec4d2e080088fe46afa1ac51acc86690336033780cea0cfa0337022dd08b88448022511448200217250cd00d5f061b21ae50cd80d0704dd21371096804b50206a263c5d34355d0d5c866903368357c0d74114c186d0ddf2255108e08fd0b87094d056a162f0401447da1b691b6c86dc46dd236380d900d97036681b181b9e0de706fd036780de00e0f06eb81c100e4a082e441784c3826288b260593816500fe287ed456b058284671312855b064988ad84c203f6c27990aaa13c6140e0505028301eb50f42897709cd0549495722ad80aa40555096901eb525ec12e542a704be00f428522029281f2921d41ffa080092e00a93040042a4a172517fe0bf605fd01e85174c850806afa35991edc8669066f012a40cea066e25af04a902002152525aa07a1428403db9186c8d6f46bb219a419bc0668033c0103508a8485e230c84b5083b11ab820021525141e050907b7213500f4284a9021c02ffc256612bc026e226e9098809660206a27990cd0888e0334819d422e410010d048d074334819b00cd00cee0206a115045bc14880a4a07ca43ff218e451fc48590a9c0a9602a604a780f5a92a444bb825f8253e1e860a9284e6080721e8514ec0a470f811234093a2259809cc07a142910291c0a4a09af025a813600f9487c043ff24a05251a90761abf054942e4a2e99184c0f6e42a201409114c08b7433c233781aec30da080085c9430d235bd0cd2066806af81ad0081a8ba642b8017c518be44ca08008c3646b7a1ae10d728669066b019b00cd00d1703468357c0d80067a03450347c1a0e040d492501e8509ca84e649210261812f40f6e426b21f010a300a16090da17250c948c26061382e990ca4862404ef21449089405b9118d05494291010d40f9489b744c30131021903dba09ca84e64266025e80f9485210f8105c9432523098184e0ba6432921ac50cd81b0a080085c945ff82fd817f407a145d32139509cc8d5f46b32259812f40669066f01f010cea068906b7819b80a42040d43e52133024343dba08a827ee09d8861944f7810d045bc10050b9291ce44b302118084811d203d0a25e812ee07c043d6a14d823e88bf605fd02e991abe86b14334819b00d12069606b7833e81a1e11f7054fa13b10c3289ee139f08fe44a7812a048b423f923dc894f02540245920ec33de23ae8669067b81a180d1a0c36435c21ae919ac066d03450347c0d300a9f447f2425d13bc89cf453f01504142c0916424b0a1e86b7840dc0fe28b6f0b1909460b850bff230d05bc0ca50669034109ba827301e8517fe118b4447012a40a9291b103d6a403914ec07c0421c011710cea86764677219e10cd20cd60336033781abe06800683835d81374861a44b7104a88cba12d423568669033a810e022e410010b92866806af81035174c843504c7815c009b88d064683a1a1519ac066c066f034d80d720d3e081b90448200246350cd206680206a10d413748d074336033b822e41a08087026ea084a84f1056301eb522fa10760200219a0081a843504dd2341d0cd806b9186d040042e4a12d422da866903340357c081a8ba6421a8263c0ae004dc481b21a1519bc34fa1ade1037056f07f1842b903682e4a1a590d3091594334819b4096a0d5f035d02e99184c186a0a6c096708ac8a9f82b61151824f0494834b234bd0cd2066c06af8341c229826da227a1ae60b0085720feb109e0d2d068a466b067682e4a2fdc8774152509cc84e4428404d6866b0d478427040d848b2229c206c43706afc152514ee127a0d5a8c8643360d7e86178171822580b2e42c401671167e05a00253244c451fc315c647c13f822cc40dd112e06b8485789de82c7016342534152514f413ca0d5c17221b1c381a08028549436d236d91b748d8e036401b340d8c06fa0392820b9191c846605570516846704258334040d847da10c90db48d8e0da10c96485b819250c908c4f06370658847da1b691b748d8e036681c980e4a433a1acc8cde0cdd06ca072790b782e521b3121f206cd038a8bba823201198809432590d8c86c9486a236380d940c6e03910393c0cb08c4f0c930bfb174d047e4467082e88708619831c8648847fa23ed08fc84700463849482388494828ca424c643419a46b7c239c0b5c23ee216040de0d941bc60cd2355e12f6097a05dd2134041741a61186c866d0d7506c64364a36380d9407220727842dc32442ee910be0e26484708fb885b864982a2050085830b0e82e4a345c1abe0ba642f502f5c27e419a419ac0d5706ab017082e4442dc2ae41ae9153e866d0d310549464b2333c199c1962201e1c52215c355a08d21096212a13ba19ac1a2a19ac1ac212f4097b214d06ca0e29040142e5225dc0978082e45dd21b310d9a1c561b1c389a099242360cd81a7a174c86691abf0c87450fa1af919ac347e0dd213961b1c1ba609d88c3643452335835c41a410cd235ee188e2e9a11cc23ee1c4c8d8e0db50c26030d213f11ade86691a2f0d8e1b7708fb446f849486c703898841413405dd417290c0a0c061775040042e4a2be90af8907702f681035159c2e9a0cd0866906b78c368839061a86b7861a82e4a2be90af8856502f68ba6826684e586c706c682e4a17e80bf82e9a11fc8b670c9508ff42e5214b81d6e078603e701f540fb20fb743010181017748e26438a236380d9406da06df023ed08fc84710232849482830c368200223f91dcc077403bc100982e4a2e990bdc09b7426e2291c25d440d90af88b4f0ad308fe4325219400ca2245a11fc8fd703e8091682e52301c0c022eea164e30da0b280bff15ef060403010bba8200a1b680dd208fb4273213890c04085f0812082e847f239ec0e8c245a0db88d971baf05ca436321b311b1c06cd037481c5409cc8604177505ca436d236d91b1c06c807130367817748adf084b082e424a21b250d9436fa0b948c9643048305c09e01eb6081a8916466ba19b067d4100111fc8668067b810350fc2245a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19206 23301 == neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19206 23301 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107
