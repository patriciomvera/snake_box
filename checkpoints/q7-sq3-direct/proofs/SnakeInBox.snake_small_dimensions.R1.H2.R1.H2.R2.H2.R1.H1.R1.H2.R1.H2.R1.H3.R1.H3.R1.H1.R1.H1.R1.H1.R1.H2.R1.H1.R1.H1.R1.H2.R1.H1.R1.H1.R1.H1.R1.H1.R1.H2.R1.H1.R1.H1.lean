import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 9329238147)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))))) (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 113811198697607) (.fork (leaf 79724190736521) (leaf 97316511015049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 118208171548823) (leaf 118207768879239)))) (.fork (.fork (leaf 118208171532423) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 18143619751945) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119307280507017)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))))) (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 1351717)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766673)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 100344827939109294114947140))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 121509793849541) (leaf 121509793849485))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 130306960629901)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 52232238784583) (leaf 52232238784527))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 114912858267791) (leaf 122609573945487)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843418185) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122610110881943)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142662397308512430458568856))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 141302345474265) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 136905775440087)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 68727732084845) (leaf 68727732019261))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926621089857) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4276503))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4325663)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))) (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4276551) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4227409)))))) (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4407775) (.fork (leaf 4522463) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4555261) (leaf 4407807))) (.fork (leaf 4522497) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 123157382692916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x8008bd647ff977cd103409870262026381d6e0eeb079f81e801e8c07a803d523d5c0f5c507003d2370c913ee04fc053f014f01e6ed5566aca01118b600098605bb817100f1cd63a47a7366b8f8fc12591ffe5de94465812701d5e0eea078721e240f1972be092c8cdb47ff9768d0a400a4603b001d880ef807a107cd81f381f540fab47d703ebc0fb40fb62eea941c03e842b6cab28079244c303478bb9c2498bb7506da46db2349c1a5406bc06bf826180a3853a10280165f8088c0fa76ede228e8ac7407b168d80f8787bba237d5cdd76cd16ee5515444701e4916fc4d271f4f488445cb017100f248fa7428e176951474050002cf01118ac7407b16ed20f87a3ed8f778e75d1b0ae8722ddcbb388eb607a383d7813f570ea1ffe5d7644478251c0ec8076c43b703b780ee255e56e4922e580b88075943b4a34780a380c46124c21b691b6c8db7436e349dd1a4e0d2a034b034b80d780d5b06bf81a981aee11bc04fd163ec0a025d521d7f0fff2ea823ab81dfc0f0f43c503c68baa28b9602e203b9d0f088d1e028e026ec13f45b6a524c21b691b6c8db7436e349dd1a4e0d2a034b034b80d780d5b06bf81a981aee11bc2c7d814041decd47a080150700f035d4d43fc827eae1bc3ffcba908fc747e583f3ee57c3ffcba3c5d434324172bc7fd43ffcba5a0ff707fd83f181ffe5c6607eb374e40a0174ce1ffe0a2f028f03cbd1a3c09fab4290d1e04fd03ffcb4600f2f6b9cd7fdae5b974a90ee172beba5087dcb95f5d232838027e8b864db681e6d0b96283803f5c1fb609fab7570bd747ff82fec0c540edb03f203ff80ff8dd1345cb17442b0fc1e6513f45c4bb6d50b96031107ec85ebb72a8b9f885fe05ff018a81dbc0f1603f203ff8b99c0799683801fb1088a051e0280027eac0fc3ffcb9e88ed603c301ea40fc207e22e458fef87ff973890eb8077603d103d1c1eac8f5e2e1d3733813ee04fc078f21e71130c051e0222134a686fc1005b9b2882a077f03c68b99c507003c0b5ccea8ac3ffcb99a0ffa07e303f1cb99c0f2f6e3303ffcaa7284451fad0488b8c1040144c31730d104e076403b897311a0e055940ecd5ca50eb3040145eba1400b9728a9a02a8015441f3e0fcf28385334ae4d972d90fcd72beb968d0700fa35cac4517815080a3c5cae04fd5c3283241726879b541c00ccd716e1d6c0ec703b503b6cb937433a1ffe5c6043b203bf81e8e07e107e321f900fcc09fab7c30adbaaad040147ff97245104e094703b623b780ee5570ea0e01d9a1ffe09bb2e44a1f881fde87f907fb14b0ae2fc100517ae8fff2e3ea15400aa20f9f07e3a3f2c1f9e50b4456dd334ae33b71d10fb007d903ee16f55a0e004fc293287d1ae32a18a81f2e8d1e283801fb1088c059e2e3401ee109f85204b5f909e7a3b95c5e456dd0e2a838155581fae0fdb04fd5bc684fd5c58a83807ea87ff954e5088c3f5a1fb609862837d0d2ae1d17144b8a4862a03b701e2adeb57142db541fe6e1bc1005b898882a078b5c39ae24234780a3852041f2f0fff2e2101db01a3c5070028e59e38200a3478a0e0051c0623165f10ecc8827aaad07aca2e350702aab078187ff83b580f0c0fef47fb170a90f0a07a803f081f880ff007fa28385b698200370811034077407a303d6ca0e007a46aca16da03c742f5919b6dbea42fa019240c940c97076f83c5c1f9c05f02e09941c07ed42b6c1a3c5bee45bb82e580b88079a43fb214700cd08dc743732349c0d300d260352035f81a8e351148de010d05c8e0986028016fc4b7ea861e265781ee5a3601f320f9888ff28d8083a23dbc28e80f98ae420f85551544dd82238a6981e6a0800dbe14204820581d8e50700765a3478b4616ba217acdbd545f301e200fb00fca2deb01e61098450702ba18fd7a8385b68ade323bdc1f3c0f9f2db536f2909105070068f031180a3964b21e4cd07003e8a2e5aa9a56f0515b650cc28382188adb5c1001092cdbab420601198119c077e0403820380f00db6a6dd903b99172c4e0daa2b09bb2dd72349c0db492620d3406a02b9b5951add422a681a3d6902b6e2861e2dc683ee8a70adb9e4244026ec1a3c051cb26f0f2a4261092611a3c051e06db234a80d6c0444028013375200c8bcb074fa73300dd219890f695b8b2db45a39adbe2346c0a920a96080321d45188c06ec2d1ca375c0910051c19291543116ef6636b6de8b7705cb0cc290a380d1e0623163a9130c0500051d5915adb536db47dd55455130d1db61a3c5b49b4734cebb6cf5b66b6c90d1eb65f0d1eb4610d1eb54b0947075bd685868f03ffcb6ac88cb03bf01e141e1c8789283801e010b3c55942d7e21470773410051ffe5b484415012881d5c0eeb0787a3c58a0e007816aca03b9d0a396a9617ae866e47ff96ccd17f605fe033d03d5c0ff88986283801fb10b3c5afc451781470146c07996bb101f050a015ffab65c87a803f1141c0b46168ca1ffe5b0c2d7e228bcb6468f4603d5341c00f48d594028e078ead8aa2618b6328ec72d8d83b2dab28051c0eb10adb218d3ebfad8b941c2b98c2b6cb46168e61ffe0ffb07e39438915b65a300797a11180a015ff61ffe0594260396c00b60850e2459d155647efc1678167650702ade87e887ff81ea9a0e0059e0f490fff2d7896b9d0ee80f4603d523d5ca0e007a46aca168c03c7410011ffe0409076383b5d1db650702d1814339ab281d62b5ca877eb54b0400424b23ffcb5608b7723961210cb548daa54467011a01dee0f0e43c481e30101c597e04c302e581e0e8ee653d40b4ac3ddcda891c4f2371d08680d270363036ac1b9c5abd457b0161817ac8fff174922cb84a8c2b2e0f04d7cd17492d610157e0acb465d018e40d108eee42ed027f811774d761ffe5aa5477b83c390f12078c283816a91aa2a84452ad38ee683335aa28333143301ffe5a88454d03bf81f3c07e107e321f900fcc09862d47a2b6c166e504045bb817085c208f275002d04287dd356500b3c597e0793b34707dfc6ea436842f5d0cdc8fff283816900b4b6862e062f019e819ec0f1603fe21fb1b4ec044603cca14780a0160c6088c098602cf01400b4cc0feb42e208a2c159c0bba058fb38b91cb6bac2037481bd27dbc2df89f0a3cbb2421935483ddcb51146e3a349c0d72510c1f2f0fff2d2b01e041fac87eab4750fff2d2983c3ed20d6905b47284a202231545516ee05c41e5d9210c0f08cd520f772d4459f0a0dc7469381ae4a2183bdab46168e21ffe0eff07e3a3f2c1f76da30aeb35a30a0770446af2f0fff022315e5c1e5e851e0280581f87fb15f403f543ffc0910051c2d0a21da80f5007e207f7a1fe01fec07ea69cc22ddc0b880fe76d0b0f2ec3ddcc84327c293548a1c68dc7469381ae4a2181f260c3c522e0f930bd6466da3ffcb3c68be7062b031681db407d807e501ff817b40bdf07fba3f5db3de8c4629ad22ddc0b880fea6cfb246f10d48d9f54693828e81b8e07c0571a8f96acf9026180a000446b0b70a3a03e02b9007cb461bd91d80dbf4370a349c0d2c0d26035201a886892535a42e22d02820022f591ffe59a8426201314131c075a03d003d180f5487ae03d236741b3a28b7702e2166b87a754a72a8ac3ce9147459c9261f22ddc0b8859c31e9d04ba283381400088c059e2b1d0f37824b21e7911fe0cbf13de235f91afe86c14693834a80d3006a006e381a941b5c048c43342236c0b44093b45db85b1aba2a32981af48d2a0372032e833443ffcb2fe0ffb076b81f581f8e0fd644dd96601493086da46dba36e91a4e0696034c01a800d4c0d2f08de166310868551545bb81400b31a8a3ab1df587db1f35988683422ddc088d54e61ffe0f7f451d01400088c55156c3e82ddec6241706b9ac26eecbe4171098855456080084966c9ba112008940761076381dc0100c04060765a26180b3c0500022314ebd16ee05c403b43654114ee595c2ca321b691a4e0d5706b38371c3ddcae3843100281d39bc82f1b2708ebe446f8372d0dcc88ff069701a600d380d47043b2ed7aca3a82f1b2708ebe446f81b9911fe069806a3848cac9f092605c968dcb469701a7010ec18412b1d0eba836d2349c0d3406a0043b0ef1048dc28e971c42f5d0cdcd92c45ff819e41fb6898602cf0111898088b77b10f09862c8a16495a6788b772b9ab48103e354e1516ee57356c65b48100db486dc4693834b80d780d7710fc9645c0a01645ab0fc83821f1c8446b1f30f9f03e8b54d10b880b7703ea35cd5b19686da46db236dd0db88d27069501a581a5c06bc06bf81a981aee11bc2c7d814040f888cbf9a49587e6918a1f9ac6c163a8ae6ad8cb436d21b711a4e0d2e035e035dec76c3dfda4621f2aa40821f92c3f0f76820022f5915360a9f0202810201ef488df0653016990da88daa4693834a80d480d360350846f187f43ffc140e58c448de21a950d4c8d2a034b01b581b6e58cb47e321712c6549262b9ac100117ac854e054f83efd987a1f1608008bd647ff962dd0a9c0a9f07e3217100b3c563a07dfa1f15aeaa3d9aae6a861e124c21b691b6c8db7436e236e91a4e0d2a034b034b80d3006a0036101b501b7e06b606bf81a981aee0da7069781404b11e85c428eb81678a40807b043e4266250dd206e82c2083e3d18ce4c7843210299abaf43ffc0f94d6d107b73471814be0b3e28df054083b801e301f6c07e6079b234780a38573569020f9a846f9bac87ff812e8b0f289861ff70fff2c3b226187f7c3ffcaa2a8b772c38a26183eb43ffcb0dc89861e1d0fff2c35a26187d5c3ffc130c0ed707e303cbd1a3c07ca428c161701efed73568eb2297c8832d28f1edd539f8833583d5681218781f2c840145eba1678ac740f6f452f9612d0dd206e8073f08a10a340272a0de80e1b0465211911394844e04570132413b4993d2b7d040145ebb3de10dd9468e59f887c0430f0237c194c059a11420272909920a4f125a3435050bc3ffc091058232c15218a80ff0575f1fef0fff2c0fa3b181df60f9b07e321f92bcbc3ffc0ff40ffe2baf8ffa85eba19b91ffe57ef2bfea18b818bc067a067b03b6c0f120faf03fe21308172c5744468f0166815ec4e34033315ff80f828a362a8f160001fd68bba0567140252b9e2c7eaade8b7aac5f0a07afd10fff2be81545516ee0b9602e602e381f5607d603fa23478af5c8a072b9f57dd833723ffc19de077003c603ed8af2e3fee0cdc8fff2beea19e819ec07fc45cb016689c684f8b65600dfa87ff94e7cafa0551545bb82e58171c0f0e07d581f580fe88d1e2254d7cc83b501e141f555cf21655240a1ffe57b5430f092611b6c86dc4695034b80d6c0d7f06bb81404af508fff03e5232fc14be051444d3813911c3c86ec06f5d55587ff87bb91b8e8d2706e715b44ac703dba1ffe0f7f451b03298098257a72b688f6e87ff81f29197e066846e3a37291a4e0696036d037380da006e1124c0c0019a3a4ce0ac45579145cb15d64aec2551543f0d756879b03cb81e4c0794079381d641dce57342a8aa347816ee05c4269135de9140e0a3604c301678ac6ea498436d2349c1b8eb8ce0f208a3a2b9c095140b3c05002b1bb58e80c3c2498478fa36d90db8914003c8a297c1a540d2e06bf835dc0a02051444d388a10272422383ccc251c0eb28b96aa2b049642a0214a812768bb7a07f0eca077f83f3eba043fdab9e4297c11fe4c3d46d5a1b591b5c8d27069501a600d4006c2035d01b040918854057d1d1b086532faaa61b501d85cb15455ab3eb9f6a6788b960f29054a29cfcc1f87ff81e18aae63fbe1fff43ce0a94539f20d30b77aaad051cae555732ab03088e1dcf05caa6790fff07eb23eec0fd807ea03c083f6eb03419981a3c507024218f2ecadf2d72207edd61f85ebb5c4d17fe04462a8aa17101fdccf8526a907bb99aae8dc7469381ae4a2183e6aae0ed33c42e201f819f0a4d520f773355d1b8e8d27035c944303e354e150b88098602cf15a110fa8cf8526a907bb99aae8dc7469381ae4a2181f121ffe0ffb03eb03f1ca1c4d6ee436d2349c1b8e0669465d87ca828001118aa72d69e2b7121b850d2c0dca0335219a517ac86513eef05a126a9046f09aaed6da07ff95a9cada41fd2092c8fff051d01f291efe88df2b0bb437424655b41995d4a3608028bd747ff83db920b2c79902ca03dfda73e56c043760375c1c3c07400f81b1eaa8d04100517ac8deb023233fed0dd086ee4374837781c36072503a091ea809c889ca442f813248a228c1f02b4817d915d68651031902a98aed42d6c3ddc8b9b46e3a39b91a4e06ec06b593faab49c3ffc0a904419438034e7c0dd80f7f43a008bd08f5444241edd0fff06f581c0092080f6e482ca16509ff686e8437721ba41bbc074123d51989876f55e5868f0147090863cbb26a9046f09aae8434028012258ac908a07051d158e8acca9eee46e3a37291a4e0696035c837380da0510c03d82cea5acce0f8f4595358487ff82bda81743dadac9e07c8452f9597c47d019a608008dc74372237291a4e0d2a034b01b4834a28daa06c382cf811bc483b020d087d8a704319cac92066a46e521a580dc358ee0ca31d72ac860f7e5245232986b0c19aa3ddc8dc7469381ae4a218563c12450f769ac320e086339183a62791eaa8ebd3381ac241400088c09fa2b1703c7d4a8a1eee42c335848503b5fba62791ea8995e8a2f051d07bb90f208dca434b01b400b0c33a947ff82cb915ecd7ee882007ec03e881fa81d960986244222cdeb00c237c194c066a46e3a1b910dcc8d27069501a600d720d7a06a381429142e848c50fca11fa3d9d4e15ac028594059d956703f442ddcabfa8fae220807d084fd11cb00f000fbb03e883d281fae0ecb2af3a1220130c0d1e028e1210c0a004d521dc2af2ec23784d574803210d11164665c1a3d411608028fff04130209c111e0eaf03b101db10edc07712adfa2ddcabae8adb8821076642e202e580ed28759468f014703ddc9ef8261e13e141b8e86e6469381a600d720d472871a27e8a2183afe166e507003b32111aa7fd41c0aaac1d9aab688eca077f83f2c1f9e0fbb699e22e58aa7e1e52ab3888cb075783bdc0f0a078903c601e01ab528b962a9f8ee6aa8ab54fead141678130c4c42244222df8783c3b990984486346eba1bb00ea34a5a1a3c34d52ac9212881e2c07816a9f83b9d172c0445aa2b066e6abdb561d0cf40cf6076f01fb10b9409862a8d01402a9f55611128e555a0ecd558047fb01fa90b954e62aae0553429ae354ed088c3f6eaaf007ea2a9fd045aa9f95580aae287f907fb03cb9172d4e62aade8b77aa8b0bd74337354d0aac68bfb05fb033b80f3284c2022281668aa3554c2a6b8d51542228f3684a383b780ee4075945cb01116a864172aaab43ffc1eac0fc7aaa50446aa2b0b3627fda40c8cc4c3478a1c4b4d5280f03ffc1e5ed54a0222d53d87ff82ddc171c07f44dc487caaa9f95500a08a8b9612a2b3c999161997828e4bcc8348d17aa87122b6ea9cd4e61aa2a3f6e1ffe07fc07fd83fbcaa183f5a1ffe07d643ec81f729d6c1e659c68050003331547887d0b60d0376037e80e600e6b074b93e2c167e066403e0acda0146d24060c3c04015142140424f7c28bcaa2e051e0f330f9769024bcc833723ffcaa18867903b903c6c1ff6859e04c34c0487ff82cd8aa0a852003b101df0a9f23eae1ffe54ff43b883c681f6e54f91ff50fff2a7ba1db80f1407d807fbacc2098a34ec21a3c050004fd010051ffe54bd444b811301134094603b622078082254c842a4015240a8454e4613f88c6846321bd11bd48deb437b21ba41bac06ec06ed8385c1cfc0e9f0391038781c9c0e7b02f4b1ea815de8aee45ebb0fd00b1c0acf055f2d36013740c1e138d54c46a1a21bb01bd6231a118c86f446f5a1ba40dd80e7e29e3d40c87ff94ea8a8be0f0e078781ea80fac0fc604dd94ec10dd80deb0380151c41ffe54ab0797b307e878c3ffc0a384419046521191a1d654762879292610db48db646dba1b711b748d27069501a581a5c0698035001af00da80dc706ad835fc0d4c0d7706d3834bc0b825480059f01f29a462050107ff822ec9ff6988847b72129814be51be5f71040047ff9438d9f06050103e5223fc197e51c617d827bc88de21a990d2c0db7124c50f287ff828bc0a900a3a028f03dfd0f948f2f6a31292611b6e86960353046f00b8348c61ffe4fea27ed87f48200b4ed11196046902350235809420eeb077f0207c127c54310783350d9145e054802a4815080a8a37f72709292610db48db7451d014781a4e069603bca3bd91dce86a006e381a9811be0ca602e0846f009188668428951d684c30cd841c3c0e4e03a04f91857b026180ccc542342a4840191d3e8751437481bb00de406f40465334c022b55059145e0a36028e01de51dcecc744c4ba1bf11bac0de6038c8a0e822b54fa0a7968b2a29f694f20a7f285c12a05a1bb00e8047aaa7b3066e46f3837ac0e240714039c842e1649c88ca68358b3ac0d0004564777a273809e0a2f404cd07798773b31d130e08dfa45dd01bb00f08b57806f587bb9a0d635841ddf051e051d03b9d0ef285c16bf7061e124c21b691b6e8d27034b01b080d4c53d8428f028e81dce8779477b246f10b5d4f505ebc2f5da79053cf4376039181c9c1f034577a307855f4379c1bd608ca44e784569a6a94ef867c83b9ea1ec0bd7470f039380e8047aa057722bbd09c8855a8f57092746fba37e920c886e9037603a7c1cf443f405dd355ea9d694ae898428549a3210dd7a747103d6698d185877b81e801f3d4e621ffe0eae03b083b5da14e52ba198448df872701d029c643ffc0b3c3eae0e00870143760376c0e801f0363d52e30a9c2a1fa9a70c059a2934a39dd1cf486e9037601ba01cfc0e4e23d51461d15de8a8f242622add77e4167a95dc19b9a6b88a470293024fc0fa289bb29ba01ec909fc53750793338300984051e02cd524f828e535aa99983c999c1804c2028f14db01f4c859c9ee30af60200a16780a00325443760379c1bd60714046521191a1d6092b441f94be822b4dffa835c3478166f4d6209105333a559534b424414d340a38098629a8b48107c75221191dca0050f94d0b584dd94cce956d4d1d0a9004c229588f2aa99f83ca90a3c50f84222014009c68194069f9533d42a4d17ca959d2b98200a2f5d1ffe055002a883e7c0fc40fc744c347e4a95794b08a652528a5b1901678a45e8af629698347a99441f6294554bb0a63a532442cd52b182cd14c85659ec94a660e4c52430f1462641ec10050cdc8a47029281498127e363204c3016780a0032544376014701bce0deb038a01191119488b7297d011590840083f03e22297ca58807bc4c5c228691bac0718438701c980dd20e7e8f630bd75271a1ba10ddc86e906ef0386c0e4a0741282211ea80c0284e4461d0aee825d029dc14f411bc44bb81a915f700d2706df8cce14930059427c2946296c6407d442800c951159c0bba037601ca81cbc057a1c230b1f8517815201474518a43ec01ef10f888d1e052f94b1114ee097717dc092600b82d89a0b8251d68f33066e45cf02e7c130c059e290a34a045e7538b2934c1522958d20f50dd832d8072701d0064a5462e200cd0f4660f054a242c526687db81fea94541470a5448f9f03f1120d4088c50af4834a37f90dd2072590e1529347db81fe80f7284fe294a2c9491bae86ec038001d4420d2100602cd32d8a948d18aa932949d2944c152020d2870043760375c0e8047aa88470986a315066e693f22e78173e5275293f92401a4288e7753dfc7aa82cd33bfa472215200a941069438021bb00b3cc9526fb888db33bf04fe0f6d325243742375d0dd206ec073b81d440b34526629348401a41ec19b9173c0b9f9c5d0a9769cf066e4523814940a4c07d8049f833ac0f6484fe1b19026180b3c0d1e03e2227e8a45e8af62927148c06c4c07bc451d13ee6835c9261a496a47e1b6f2498431001b691b6e8d27034b0355c1ace0d6604e5948c0a46207bc451d0c9510dd80de706f581c500e8c08ca58d00113808acc86c441704cc8298d1d6a836c8d1a7a90fa6833722e78173e07e203fc83fd80fd48c46124c21b691b6c8db7436e236e91a4e0d2a034b034b80d3006a006bf81a981aee0d2f08de14844088c059e0280520a85bb817101fce88ff065f94355a35d30b29c5c8e77473d21ba40dd806e8a30f05c1020021259493086da46dba1b711b748d27034b034b80d3006a0036101b500d4c0da70697846f0a3ca847e047f823e810368b3e049da11b06fb8841a0298851602a041001092c891b4246210601036884f28ec214c08a7c2f5d0cdc862e062fc01da8eb1a0682234caf824b292610db48db646dba349c1a540696035001b081b8e0d7f0353015010a5024971277249846db21b711a540d2e06bf835dc0a0346c2080084966835346d1109c048a047d0206d1276841a28b10400424629ead11bc682611fe0cbf213308df28ce812310d408d2706ad035f80cc20531242e8690524cc38780e801f03427222678133e92da11be048c43502349c1afc0cbb05eb2297ca0388516642e814a00c20a8ee65b0483d4376039380e8047aa9069044691c932d8037650b18200b45fc5ebc100517ae8446081ea1bb01bae0e1e072701d023e041400088d1f660802862802cf01118207686ec06eb838781c9d27be08028bd747ff820ac131e04c803ae01dd80f4407a907ab23d681ebe041002fd1449d0c3c51282838092611e9486da46dba349c0d2c06a00353144bd16ee0b9605c7817101e3c8f4f5a88a10d00b3c09860280027191c36870e470f21c410dd20dd60376037781bfc0e9f0391037ac1cf407280803011911194d1320575a2af90b0008a7085705e8858f022e8206617a290b851024547815206c5227fc484f09c6828c8f3ea88f941c01e94d12244c34e1b878f214780b3d440a16ee5104068f141c07976484307a522e580b880f1e47a7b3e143df01eee6864a371d1a4e06b9079f2100111fe485b446f0237c103685010427c7b7a1b8b41c2691d43f5152c0690068f941c2439543e8130c0500a1a50986028050dc83c08140287041bb06c1c42e265921d46111c3cbe2bad4066119484646875824ad1254c95939190df746fda1ba41bb606e8073f0393c8f5524be237943261ffe50701fad0666a1a50f1e422250a6847d1f208855343581e94c832430f01702442418a24194d951bee435a90d2c35eea18ad0c70223142d23cc41001102d421e0800840c2838078085bf0d95024743d1ca0e0d8a6a1848f472838509ba859142d08f2a066e459b8cac55eec258745df82ef80cf885d603412f77a47cc884854d141c07ddc2b6e856c39380e8120d20802d0aa17af040145ebb30890aa0055117d79967857b4f7385eb3426117cc07ac07e501ff80ccc3119683801878a1343f5e90b921be884886ec98470400684822068130e0f4603d70ca34a0e01e92a0ea5086454d03d1c8d26328d03ef23ee90b2cca7aa0e03b2ea1088b376c01507f28400ca34a0e11e4ea0e130ae15ec50784200a2f5d0aa00551283847e4a436a1878166f324a17ae8bff030001dc00fcd30d215b74196200cb760912d06ec06f5822ee83341460a08edf720a34c5a60a725fbe166e119208008bd647ff819981a3c062225f92261c098804c50263026380eb40eb703ba03bac1e7e07a007a301ea00f548f5703d70203c130c504803c7214700b847d063809341e123688de3427503ca07704ce167384f0980194086479c140268dc36d91a540dcf24250b7f88210ecb079521fb00f020f4a07dd83f6c0fa2076603e80130813f40500a05b4ce0165d5027480321d450dd80dd71801c896828f13378a0468b7762cb4884668eccdf8803323d160281d460a38cf929e001fc611fe0a5f08c0848ca80b33e5891c93f6e9fec5013662348e487ff81fd19fd5402a0e4a8e4e437481bb01bfc0deb9ff74f96a00104014232223299ff688b706ff210590dd2083f6c4f0500192a21bb01bd607000200a1191119488ba045b98ba837421bb90dd20dde070d81c940e824f9607ff923900fe8cfe347ff8147814740f2f43e523dfd16fcd89a17aec7aa057722bbd159e0601460f014004e543ffc9f8c0f2f428013f34159c4fb7437a237ad0dd206ec06ff037e80a3cfe960dd086ee4374837780e4a074105674fbb824402b389f70050027dd21ba10ddc86e906ef01c940e8247aa15dd4fb7592a8deb8547cfae8200a1191119488ba045b862f5082c86e9021098588200a3ffc147407ca47bfad89991a286ec06f581c0008c888ca445d022dc094a98bd422801ba4082c8725037722bb91bbc07418f55054802a50c9510dd8070088330bd763d502bbd15dc84e442ac47ab8495224ad08e808e624ac89382483c46f116fc7be21ffe0ca605bd019a1149e0cbf10fc8142911ae08df04958f2f86f581c000802846459feacdda7b813c391f3d3dbe0f413c3a9ea44f0e4252024fc1e4c84c20333034789c56861e028f0ced81256892a42800100517aecc1c26d722bbd15dc86e90557810c81c36253b427222729187514460cdc8488028e13c3909480a470292014940fb00fb7049f833ac9e5a8d1b02a482a58152e06912715a187867ec86ec06f589fec08c8acdd4229136f50dd20709070d81c9413948aef4557815609b66269a9e3a0d1e2715a92610db48d2706e3826180a004d9d42e0828e80f8887bc4653032ec334418a0147c4914278c21529fcbd3c250e4a8e4f439421ba41bb60dde073f01d380e20a5829e18854a678f4f0a199933b9854b33c78200b36b915de8aee4374815641c360416443304e485eba19b91ffe062a062d818b818bc0c5f033d033d81db6078907ab83ebc0fc80ffe05f7819d00ff889fa04c3139880f32cea02759034780a3805000200afdc80b4205c1242193548797611bc26abb3b150dd80dd70398039ac167e4ecf020b2156408a40b074a52acdd820021094103684180246223dc9d8e856a62fd0feb447f8f9786f581c008d0c2cdd423221ee1089c08a70252a257812de107167172236c0a5405d102552299865c0353a0c3c4ea1454b092611b6cb3f6469501bb00d6c0deb23430b37508c887b84453811483314e7e20a00d06a145e0a8f02a4815080a8a4e632740218780802903b5fb901bb00bd48dd7070b038781c8c0e4e05d59399415de8aee420b328610b00086606f5237581c4e04f2051d026984e3410052076bf720376017a90bd28dd707230393817564e65020b328610de886e906ff038a873f004a5427d017780f708feb45bd834788f320a3a0f8324fe02292cdd85d34c0d8333034780a3c4c15271a01400680c092a4495a72311bd686ec19fb23e5d0c3c0519028f014007ee44e341a030cee11256b3a00e462235c1fd686f446f52d5e03df01eee4374837580dc88dfe039c0ce9d1a54284a024f035e80d8a0daa03e0a329a4b4c1ba14f6e092a4495b2459152d2566179c8a970bcd4df11cef4e1a429001d800ef807a103e7134cd9a6a0792670da2a5c69ce86ec06eb839380e8121860b8322129c248eff07cf811189856c83a454b86595a73d3825145e051c028c828da705c22387734223879343cf80f8931be9bfe8edf078d03d781f6e4d3366201221165a005c10f35066e66c82291c0a4a0761077b83be80f4407d8049f8128019d6098604fd4def837481ba19294d8c80a0033b626d62152464a886ec06f5839e859ba84644229136f50dd20dee070d81c600e4a0e8f26eba2e98155e0bce458f0aeaa6e383c991256892a447b27231863843b70377219641bbc2a3e450da1d048a22c7aa3411048802e09210c79764d5208de1355d9b3607bc61dbcdb38200a1ba01cfc4dae420b31ea80e50885f06ef01c40272437b80e300e8f023c0196428741ba01cfccb8e9b3a851e051d03c990f8887bc42e0884c4194c08df2116935480cd491bc26cd95ba98bda42f592a41001194c08df033521231149e06e44427034a810368d7a983b09fa26c423ad80eec09862442217046c003c7a0802866e42231352511960469023503ab80f14098626ba03b9d124e8df746fd21ba40dd80e9f085c22ea8f86417040a004d5208de0cd810dd80e4e03a011ea817ae8aef4577215600c028569061d01e119ab804e4470f21bb01bd610b842c008ca851d03bd90ef288ff046fc85b8200212596fc6048e4994891b85eb21a910d4c8d27034b0371c1b6e066a4328c83fa699b301d130c48cc238b2cbd0669486ec072701cc01cce074007ff81618912c32ec0597322480da09ba90ed104c2197a2e7da629215299de466a23d542f5d1c9c07400f81b1ea8099c186115dd0d1f0348333682cd0801464a5236611febdc2172c3d2a9a3e8b9602e307e98795217103cb41651aabccb443e2c100117ac8fff056d93415130e04c4026281318131c075a03ba03d180f5007aa47ab8203c9a0e078e428e1f248dd681478f75c100117ac8fff239622a681536054e076303d1c0fc20fc643f2133b10b28059603ef333a81e4e851c2672210d00ae486ca46970372d0e6cb8390a321f1699cec30d5b22b00382cb01f7985cb0c3682de3f72244b0ee14f76431ea654d0c35f8f414647c7418780c444ca745cb0171866140780076583f681fae07d003f4a27e8493086da46db236dd1a4e0d2a034b0359c1b7e0dcf0353132c90b280c860321011109960ccbd218687e8824b232e814cc0688514202edc1394893b4264814a8113c13ba08884cac03da310910dd80deb92090b372186931e43f4432e814cd308208884c9242ca132851f3607da990f2a5f020022f59990e8a9b02a702a78153e0ec6077d8101408100fba597f027ea638c100590acc8860376037e81c340e1e22120cee11256cc1609c94c77261f03f5c0f6889fa124c21b691a4e0dbf263c81fa116763f9352852dc68633818f0323510910dd80b3790ad04014234824ac773ccb2965861f7a98d807590773cc3e8261022381d7e0401639a211a411ac081f049f01de512569abe46fba1bf11bf686e906eb0376c1cfc0de6038c8393c8f54283a0577b2c68c4bd237244241bb069cf20f61cfc874043a0a1ba40dd80dde037a01c000ddc729a152e054802a50c955a73c2618400ac9fe152e32c969cf09868eb308ff35a90d264697a349c0d300dc706dd2e4b83f6216703f8d30149808859e07f3216501fb6862205bfb22c8280af708200a2f5d0aa0055103f103f2c1f7cc86e1f77059a90ad059a1983c85985db068884bd025f8252c11c641f410050e50b35b46ef010880e20272a209aff4e17ae866e462d8317819ec2470472b2c92c39642f5d0cdc8c5b062f01fb10b38dfe21db40edf622d0b3b05eba19b90c90064c064d0326c0c9c077003c601eb81f6c07e603ff017e019ce4bf107eda188816ff1cb215b6499d079b32c6d11ee4b6325eaa1c951c9c86e9037601be41bfc073406f5839e897ba4ad84252a2a58d67c1005093c4b7a442f10c7108c48a9604ad05eaa5cf12f05093c4bcb0280040ed0dd80df60735cb7a82e0c84d8200a10380a00103b527801bb01bae0e4607339268e51e52ee912d6096e02f4a39ed1bb606f6315904014252a37f91bfe87004374837580dd806f2037a039bc1cee06fa06eb817a50bd4cba24207010c810bc431c45752118913ff2c6a08028485420b22dae4d14346c152c051c25bea1ba40de807210399039dc08c888ca618e025ac971604a546ffa37580df40e6a96f5040144ad01140114e095605e721059934606ea455f0375815d486fa05b58485837c81cd096f12de666d0121666d0121a0800849644af025b896c88425024203fb91f348b7e0dc4a84c41b8e8d27069301a90103691bc049da11b02464b198487410050c3c4b47454701524152c4b56424f025ac95b00464654c12bb5baad2d4d0e4ac9321c9d0401654c12bb4082c86e864ac86a640dd20709070d81c6095de272a0802cb31424f12cc815dc8432259da1ba40de80e7702f52256a599c1be4317a048545b5817a51cf68ddb037b014004655247072752cbd0a012b6208028aef4577210c8964486e9073b817a512dc0b6b0252a12152b1a37fe080286e806ff01059094aa4fe0210910882804b1982c00456a57da1ba11bae86e9037601bd00e300721039281cc8207688ca468d82a380a920f9a52a28622112b4045004538255816ae050e04fd02af81f0c85c10577a1879b134100594d88d1b02a202a380a92051c256112b6095dc0416528298b2828709a68a254ae88200a187815de84210423a4b092828100508c888ca4210820fc15d4cade42d627f7439944f9945160b1e037482f391cde1766080287254393239390dd20dd60376037f81ccc073806f5839e8094a846444652e7e112de04210229020fc179c85ac0bb34abf472721bb21f44100595220416654c070590de88dea4374837580de2073406f78381c0e320722073303e699542c9a3446b823bc1f0c856802dd03fb916fc08ff10988d8990a7c1232946088a705d5812b908f48a1b42b402bb909c1144a0802861e0577210c010cc04644ac104e48200a20b808a008ca437a237a91bd686e906eb01bb00e680e07038c838781f3485c1253ea187815de8847139521310200329b8095c850e05e383e190b72422d046f8d8991fdc881b429f023f8246411d88f423e1a08008496481da657c0dd80e1e038d039181c9c0e670735927a487200d1e028e127c40b824a2f4253093c093464a3c441701140119486f646ed839ec0bd285ea42ed0256c0a98850e052f03e19845a0ca6040da19a91b8eb631469382138084c06a406a7846f12a5c1005082cca35023222329086008a750ed06f646ed839ec0bd48bab055f15e48200a125994084a0f020b328610de886f643748376c1bfc0e7b0252a17a512bc05de07f727be01f3491bc049da84c411fe65e20802846444652e7e1086006e90575239dc68e22afa49fc0401446521148107e042007f32287813f4484d5afd8f868200acbe06c2004644465327f5156d273a080284165cfc2217c08b408b6037481385094a9ab143790277822b410050c3c0aef457721391139488660423841685178150893988dfe437481bd01cde0e770232223290bd4c92f44ad018781a3c0a3a07cd23e198f42840164e6a2df81fdc85ba42b5015d0082c883f0b593f420bb3499f437484f99094c49b8024b228e81f348f86468f01704426208df0653019a91b8e8d270352046f0409224ee0c3c0aef4553028e81a3c249842e083e691f0c86da436e2237c194c0d27069701b501b8e0da702d3219a1197e2cfa0ba894fe30b80aea42ac85d9837a039dc81c414781ffe492b468d82a580d224935649f024ad11ae49590e46325450de88dea46f5a1bd963ca06e906eb01bb01bb60dfe039101ce01c9c0e7b19768a0441f348f8647f721464194c0b7a065f819a11b8e86e446e52349c1a5406960352035e80d8a0daa0368125a508e42d06457b237b824b22f59094ac90744af025b8105c093b45e7214a00ba205d9450ba2d3915ec0c0e155d06e846eba1ba40dd806f403800119190f6232a391886f44374837f865da281107cd23e191fdc8519065302de8197e066846e3a349c0db4249804fd490186fba37e90dd206ec06f5811911194c31c04b598bd8495237dd1bf486e9037601ba21f44100515de8aee4210b3e5a494814012ad52458923a092b648d024ad0a001c8c527801bd9094a8ddb04b721ca86fd21bb00a0040ee1bfc86e9037a01400e4641ba1211ace8a17ae86e843772a0110dd20dde039281d045c980aef457721560186e1806080286e806ff2ea2845d85758232432e97c741685aaf419b91ffe0b9e05cf83fbd0fd4859e179d48f5647a02dfc0b823caa0a0123be9126b35a91de8a8f059b89ef566b49eb166b4170816fc1fa617ac8d5e46afa349c0d2c06da0370861bc2fb4c17c90bc059a239a22a3c4ff886ec06ebc89582cd123650a3d1cd291a286ec0380039e80ea2100602f4acc0171d4375c1c9c074023d50d1dd71d4cd7165e806ec07271069c68aa040145ebacd716694b2f4173781bb00de006f8072701cc01cd647c3459f81518151e476c171d322900c029ace4617030bc0ab205ba420b2121010bc432302f522ea817560580086a04628200a2f5d0c12060803050305815d4856a020b2114865ec842445d58be4823cc2a5980ac393849411f4e0a92be6617ae8bba02f4a39dd1cf486e903760397c0e680e7e072702cfe4334375d645521ae90628549054b040191a3e069003a8a1bb01baf21ea12ac93ce08028bd7643a215400aa2472c8fc9487163960d8a599b47ca57bb4166a41d494b242b416719a0cc57988cc319c4ed41ba1359295f84374825b95fe4cda168ee8c2e4f91077e173e878083d081f4165c61f4a0b38cee65bae10020b343d2a0a3848430919485643760375e427438f81cf410b842f4a19b9649890e343461eac99293254868f45a98200a375c1c3c0e4e03a00c154082cc7aa1c0089c786a3a1a600dcc21e50cd511b90bed04ca142f0700073d2ffc829511aa8200a2f5d0aa0055105750fbb827f0f678577b1ed45774693027151cb0900a8eea03d081eb01ebc0f4a42cf1209986e284886c0109bb02002d8a40a000d1e13fe21bb01c3c19af428f028e81e3c8f3e479da87656c4c853e029c0d9258f66884f042711e7c9018066a4fa7066986e3a1b991a4e069806bf0351c8f409eae092cc7ea424e01df81e2e078042cf11fe81dcc8445180bb4fd834711fdd145f1cd20a000446239a29ff10dd80dd7070f039380e8021d963d5013248f762bba08028bd763aa11f810aa0055117d783eed0a00044632cf4797451782a3c8f50859e8fb508df5173476d13fe292800dd80dd7072711f0c0802866e5958a961d177e0bbe033e21758094a8dfe437481bc80de808ca42322938da3d410057f26c7616f3f0aef457731eed108e0c1e65b3040163d88271910cc105a37128cbf5c83040163d48bd7820021064d1642f5d8f540aef457722719156e0c3a0c03288b17af0acf5cc307d0068f0147814740f2a47c723ded13f4d89a0a0c12320db48db64693834a840520d7f4f5704fc45e9375f648f475b04fd4794859bc765a3aac79083da21fa113fd1a4e8eb207d0068f01400166e475663ba8928032be476503da28bd01ef6866e53d60961d0fd285da05df07bb90cf88dc742960349c0a988dce052f1213821a07ca56fcc8dd743760c93121c68a6a3d65323264ff32f41bfb0cd710dd806f806fd03939ab2422ec4912b2b15251046485d58160008a4113519f30aea89931898a3aa91d610b3d1cd20a38050018b28f2a859bb80e85eb2336d0c92064a064b019c41f9c0fda42cf11cc5145e0a8f239ca10d00a3c079a468f033391b8e8d2706d581f314f58258743fb2176811fe16c61a3c0cce6357ad8c414741f0a0a000446192a903d99190c9fc648e86ec0280325485eb2336d1ffe0adb233ba19200c92064a064b019c41dbe0771078b83c681ebc0fb707e701fe81ffc0ffa44c30140238ac2ced9ae51b0d145e0a7b2374a10d08dfc470c028e11b503cd51c280a381e6a0b8c07f646672371d0dc88dcb4693834a81a5c0d2606d501b2a352c1005151c1006636922f2c1d3e8751475321ba40dd80dde028e028d80de80df706eb81c080f3487c258e58c73020b51b650a38079a42e302e5c0b920cce428c828d81b968444069701b288d4c07f2459d993fa36911b590a301f320f34b233167511a3d710c40191d3e8751475321ba40dd80dde028e028d81bee0dd7038101e690f84844465db09fa18c791a381a3c066a46e3a1b911b968d270695034b81a4c0daa036511ab88d38c6b149cb46af991911a500a3c1e6a7714079a42e301fd98d4a46a603f922cee186c165989e41001166e3e3603f921658154e05a642b821060ce051a6108681396188c879a991911a500f34b00362331f298d230b3b197a34b393d60ee603fb42cde1f9c28f88cea079a6344a10d234451a14166e3c095f770b3b46cf1f2943742375d0ddc86e90376037787730074c03a881d040fec905d02e2aff8866da337e33942e5c0888442f63830fff220801ff01ff60ed703b603c381e1e0f5607d581f581f8e0fef04fd0140008028fff2210819981a3c4452231f22a1c098244194797a37f91bfe87004380a14700dd20dd603760376c797606f407158375c1c4c1194191a061041fbe8f6e42cc822ec118c8452022a0105909cc7c2a0cdc8fff22c7a2938151c0541230e03cbd0a383cbb08ca0c8d030820fdf47b72166482de3725437a21ba40e22462207bfa14b014ac067c4273031f9a6c4d8c4878a866a48de2e3cc237249aa1ffe45b207bfa28d86c8845ea07efa166482de3725437a237a91bd686e906eb01bb00dd006f106ff038381c2e071107150391c1cb60e7e0755838d81bf40e1e0200a2f5d1ffe07ca62f58129512bc08ba22f28138509c88c160300a1858185e0b2644b70249910cebeba14b717a20b2c34d559b9066e42cc905bcf86412591ffe09a722dea296809cc0531065d87d710cd2a02306e3a1b911b94906f4693834a80d2c069e0359035ac1afc06d9036d01ad01b0e06e1028b2d6cc0a8088f707b721164129c04b9427d240b10bb4063804cb29038200a2f5d0cdc867c42972178449869b44425ca1860081c63721ffe052c052b81f290a320fff22d403f7d0b2c34d56793066e42cc8e80482de37254c44019f10de88dea5a0301ba41bac0dfe1435a377c094a88ba02f08424436888b9a44cf0114808e80aba084944d742a21136508028bd747ff9144c1fbe85991b92a1bd11bd48deb437b21ba41bac06ec06ed81ba00de20dfe070b81c441c540e2e072d81ce81cfc0def070381c281c4e0719072b837e81c3c0756227781f29140c0f6e44e7114908a7ec5541e40827290c02bfd544dd2180859ce060a0207010c489fe42b843fa22e1e2814100517ae8fff02700930c8a8e840e04db826990c040c1a227f914343fa42f5d0cdc864004dd28918186c0c3a0826c5318200a2f5d0cdc86400270a1391182c225a430b030bc89fc09a642110108012568926629402c9912d604a54257219f81a0e1a4a0cdc868904b702d9c2f14100517ae866e58e610edc082c860144db822dc0ad804e44433a1858120e0482059321a242f143ffe268422dc433c100517ae899f04cf334b8200a2f5d182c04d0060f01391082cbfd5421882e1c857088f64453812b02c2d05c8dc4c100517ae866e43200c65008a824c3420b213c90c2c0c2f045b831ac164c86890d250bd7445d9108d89d00601431f018604fb42f5d0cdc86400304030580c1432380270a139809b434d85123031f80b0a867e0d250fff226b0f2fa26aa1471cbf43ffc1e5e8fff226683f7d0b2c34d52254b3c982cc8e80482de3725437a237a91bd686f64374837580dd80ddb037401bc41bfc0e170388838b81cb6073a073f03a381bde0e0703850389c0e320e5703a401d501bf40e1e071f815318862c4a8893d05190f9544414f7f093bd170e04a54453910800bb04469591f258985eba19b90c8009ce22301121108a408a71b918891949d884a542410339809701ad64503045dc18fe060142c9218d0876e0aff047b216a06834100517ae866e43201118519cc44690252a22e8096c04b80d6b2281888d80c7f0300a2c99709cc3b705d702e6911ec8ad702111ac08200a454922eebeba17aec42002ec01805095c91524473011c84d347c303374100517ae866e422a0930d63284230027928969082c8c6b0617822dc53f419f21ffe0a2f02a40f2ec8898051e1e5f0fff08ca1105d14740a7708de23dfd0d4cb631034b036ddbe6c100517ae88bb0f7f093bd14d404a54453910800bb005e20300a12b9123c047208bb841684952b3a9bf44100554b22f7d14b48b3a8125484a54241025ac082c845262cf0dd7070f01d02209410d220fc1761c2743ffc08880f2f5beb23ffc0a301f2a12fe097b094b0fff028f028e81e5ec3f81eff04e458d109ca84c302cdc877a43bf1f5f8e2341f7c0fe603c101e981f4c07f107ef01f481d9e43ea45178347887ee853e028f028e8789887be6116c3c59e5d90f180a3c3cae45cc19ba172e2cea12ad26505207aae2c4376012d81baeb86e0a00066687cd0deb03802223868f10f8d086900ea879c43dc4503828d85eec100604fd43c483df227e8602a43d4428e03cad49582221879f3cbb21e303cad7e3424ac21e19941828c8bdd8200c09fa1e5d90f181e56bf1a623311946e4511946c9335fb506d047404730d91c1d9efaf61d5c388d1e0d0af62185a28bc877085191ded2774876d40c117af0bd7433730e790bfc0bfe062d818b818bc0c5f033d03b7817de0bf621d0019980a380a36028c81e650a00438442a2402f828e011103ccc2f5d0cdcc38245ff818000cf007720673819d88718869121c703cd90a303e6a4a54a4f820770b971fd2252a828e028d80a320f3642220140082de43831110bf4282a24160a1b7a347c0d2026e00200a19b986e0067c43a8a1bb01bae4374444b81131c0250b9508881f29428e0f1e828c87c9833730d89173c0b9f076b01ea40fc405e8473ba1ba40dd03f1f028e0f2e8200a951586808827044b811301136081e020881400088808c7437a237a90dec86e906eb0376c1c8e0e5b074f81c881cae0e7b0f76219b90b8c05c91f4da2ea8178c067c611902b698d1c100517ae8666051b014640f8c0444219a213200bf40bfa02803d549752288856006891f024881ba11bae86e90376038181cee07511eec22a18117e04601ee418af873ba39ed0dd20ddb06ff01bd86fa812960802885e21dd088f075703ad80ec20ec703b503b6c0ee0051c03ac30c3908890b960a003e36197a3f43824b30b8d111e093a075703ad80ec20ec703b503b6c0ee009fa217410bc40eb0c2f5197a0c00c85ca3f4242a302a3dfcec34780a0004442172bed4824410bad78128d1b054b0dc36172ccbd07fa49f2985cb043421728fea9fd5c2a58822a401a0802c28f211721050105408cb0234811a8094204a203be03c581e3642c7468d81524200c8e9f4374837dc13f43cbb2164a10d0232809261dcf36a5215c0ee7a14e03478857842c1215f8da94773d0af81dcec2908571119444fd3cbba15d227e9fd54140013f50ada0a3c0444124d3cbb1e0603b9d0b8c07844f772371d0dc88dcb4693834a81a5c0dbb0365014780888092646fd237ed0dd80ddb06f58387c08c888bb20e20eef84fd10a61172e3c0c1dcf0500051f0c5801dceb36043760a8610868df5a66c237ea0802882604138225c0898089b04a30251c1d5e0762076f01dc8103c04111c020140213cc1bd10dec86e906ed83a7c1cf67bb2118e86f446f5237ad0dec86e906eb01bb01bb60e47072d839f81d3e0722072b838781d360e7b04fd1091c1d76c25f421a011100eb2868e30834250212d83478308309320cdc8a3e150c2c4c40b8a3e9b45d502f180cf8859061190ada8333034787976119403aca7bb10a3c05c620ba07698337234787976423e48ca01d653dd8a3d902e4b7d18337234783dd8a3d9033e22ea80bd0be9b45dd017240ed2b6530eb30bbe063d8592863501338278c27ea113c34991a5e8d27034c0371c1b74924a0cdcc1a945cf02e7c0ba00cf703c281ea41f5407e203fc83fd819d4421402f4239dd0dd206e80f94bcb7868d81510151c0549054b01a44797641ac208d82f3983b891940797217181fcead2b0f772371d1a4e41e7437a237a91bd686e906eb01bb00dd00e2a07238396c1cfc0e27070f107a1117631a342c9218e00c7c0644456d218c009b4323870a541dd0f6d4092423221ba10ddc88bb0374837780f6c8e1b03a0902bde0ccda941e5c85c607f3a7bb91b8e86e446e5a349c1a540d2e06dd81b28837488b7045d81ed9838686ec06f5902490dd086e9070d8fc99e0cc100108028dd7070f010597832882e05550623840dc119163468dea46f5a2afc1bac06ec02b92395c0e8a0e1e05530160959cf03d6086836a502220f2e866da19c20d2c2a5882de401a0cdcbfcf468d81510151c0549054b01a441a3e06902094a10d082d08525029303bdc0f440f9f03ec81f70127e04a01e5d846501e4cc07703d9302750dd086ea46ed21bb90dd20dd606ed837780de80dee06fb8386c0e300e6a039881d041194845220b8a17180fa8c0af0f77244f1e0cc24ad0b43031e1d3e8ea64c2521ba41bbc06f403813797a08a9043c82563cbb08ca104b982c08f5a666d0bd7433728a106e4a86f446f5237ad0dd20dd6037601ba01cb60e8e072b81d141bf40e8720a42316c0c5c0c5e062f82fbc17ed00be08028bd74320040190bf00bf703148be851394c13c0495afca0495410050c800bca02f2104cc082c88b7026d02199991c10050c80045204cd8211de87c19b91e6c07990cf9078903c610068337303c91dd40ef703bf01e240f18067c474fa1d450dd206ec037a0375dbe9439dd1cf686e906ed81ba00ded024a1d3e8ea64374837780de807022b17040145eba19b90aa0055102a903e7c1f960fcf02fc819f11d3e8750475321ba41bac0dde072b01d100e5c0702207aa2eac178e04a5445d0590832002c196f78160a0cdcc04c4292814980f440f9f03ec81f70127e04a01e5d903950888fdb27ed8c07703d9302750dd086ea46ed21bb90dd20dd606ed837780de80dee06fb8386c0e300e6a039881d04119484522054824ad818e8ba618efa2ee80fa8c0813ddd0bd7459f823d9815e40bf0300a267c3e12272a17ac8bd7460f817d90db48db64693834a81b8e06b60f77019a5331287d4465b830bcccf42f5d0c040aaa0328818c8812818060b8c07d44f772371d0dc88dcb4693834a81a5c3c1946dd81b29f93502491bd6c0914376017181c3c07d44f772b4ade63cf2050992576a79561006080286f446f5a1ba40dd80e1706fd038781254892b603e01059120e07c443ea26e251b8e8dca469381a5844b8f0660802840e021101385790226ea08028bd7445d8d36108c8863e037a237a91bd686e906eb01bb00dd006f907150397c0e680e7e03a50377c1cae0dfa070f027bd0c02b1a2026d0b39c1394841643320182808a404244583a161511d40b1a02c602f28167e092a45b7890f8337300f91f960fcf033e23a7d1d4c86e906ef01bd00e04403f4222158b9b528794a01da3d688074ccda807284446e1b0bd743373007118b6062e062f0317c17de0bf6200fadc9569b006f446f5a1ba40dd806e8070b8391c1cb60dfa17d0aff550bc805c61be9b87083cca610469b01ee217ae86401e5d8bdd8200c85f805fb88a106e4a86f446f5237ad0dd20dd6037601ba01bfc0e1707238396c1d1c0722072b81d141bf40e8717d0a18a4134e09ca42648ffec6d4a3cda0802864018c88ffb909b40416512301088133608470495a31b81794161608008640063f8ff55179405e402e303fb93ddc8dc743722372d1a4e0d2a069701b681b7c0dbb03650f985157e0ac705932206d6e46f97e0802892a421889ba997a014003e52fd0a7f1684341fd50ff091dee07a207cf814001a3c3cbb08ca03c990a3cfd9e08028bd75fd482f5d7f788bfe7f57040145ebafead131e04c807af817e817f4335c4376038781d0e06400280066bd138c8a3e0c5305007e853c0c7b77055102a903f2c1f9efe466006a0a20e988e9b437481bb00dd00e7a1801b319997a0d5882260b00304538be30252c1400147c054c4f95b7f7846526141bcfcdf9c6ac4331f0252a22e8177e164208028bd74333034787ed63f6d1fbd0fddd0aa2055203bf03f2c1f9e041203ca2655913fcdf567818079902803ea59fba23ba86d4a3c7a0a00370d7e850e77473da1ba41bb606f673f90ef71b528f2682440fd7d0f440f9f7ec7317b471da38f963b438fe08028500022201479e6fc100517ae866e5fa6217f817fc0c5b03170317817de0bf61fa7217240b8c0500022201479ec4414000888fd0a0a003ed41f9e23f3c6fce11350f7b012950888439e600632b15b92a961d175606f445df90e59f938111008028bd74320040ed0dd80dd706fd038781d0e27aa42fc02fdc0c52051e19dc213911394892b4218afae87afb600820021944155406320607a15c9132e67026006f2de7e1e3f1a43f52fc347ef4fc4c1e5487d103f60665c0b9205c67e193dbb1bde8c8d00fe2fb5e0f028f065eddb2349f6b83b2c0f000fdb07a503eec0fd287e8468f0b4ac3ddc8dc743722349c1a5406da06dd814000888228b11420bdd80a3c3eed4301018c40aac158442648f20444b4272a7dd288bb03da241e4f8cc100508c8b814037a237a90af406e906eb037f81c8e0e5b03aa0f6fc0b24bada431c0103848f8faf67b760500068f0fa947d4c3ebf191a0f1311f7c0fe603c102e5c0b8c07ee4f772371d1a4e0444028f08a2c45082f761e1d2f26de0ccc4590b2c3b3a0802866e43200934931100ce6020b222dc08c886f4437481bc41bfc0729072d83a38094a857a05df812080b2491771d769b44991a07a68200a2f5d7d3284c802fd02fe81e3c8b97022201479eaa42f5d6ff42c1a0800840145eb22f5d0cdc86401f2b22ffc0ee0078c02fc02fdc19ce0f3645cb817180888051e07f72dc9545083cbb0f772b4ac0de88dea46f5a371d1b9686e906eb01bb01a4e0d2e03740391c1cb60e5703a283a1c5f4286da06df01b280c5209a704e52f985158c0ac702fb2206d105c0416512d813683dd415c91554f48617ac882e0555815780ae485854563018c02b0817da08028bd75efaa2e5c0b8c3e3642a8015440aa405f902fe01f810888051e0f772f3b11b8e88bb045d0349c1ece8d6b1f1e82329731265ea0c8008a70252a37f90dd20e86031499898200a2f5d0cdcbdd81b92a8a2c5eec06f446f521bd90dd20dd606ed81ba00de20dfe0388838dc1c8e0e5b073f03aac1bbe0e070713838d81cae0754071f8ef3c7c0e05e85e6202ef8177e0601433e2129514b608a71ee4224780924047202a6210593ad814da17ae866e45e302ea817563beb033e21295139c0a6b09f3245f836888490048f0180508a43dc10a990401433721e50723a3dd91d008dc9545162f76114201bd11bd486e906eb01ba01bfc0e17072d83aac1c0e0e571de78f7690b8a0bba0f9cadd85e2bcf0202e74efb5b814c00d0922091f03742375d0dd206ec037a038181cee070003a88f719117408be0252a2eac704e12ba0cdc88c744538129549bc62be22a818a70a5d066e45df02efc700019f2080084341ed6a2018080c075842e301da11a3c1eee46e5a34b80d3809bb08753da045cb817200b8a079903ca03cd81e5c0f1e077383c987898850078113c14068f0100517ae866e5ebb8f5890bfc0bfe062d818b818bc067a067b03c5817de0bf603cca17240b8c05001b23814780fe2b725437a237a91bd686e906eb01bb00dd00e47072d81c885f42b8704207022dc10cc055e79d90400424b22f5908cc08ce023403b990b8c0f074f772371d0dc88d270695036ac0db40daa17478ba490bec856e30d7040145ebaf54d0990077603d101ea40bf40bfa078f214006c8e051e03d3256317d0c2f5d0cdc86401e8722ffc0cf00679078d817e017ee0ce7079b217181fdc9eee46e3a1b910a003647028f0349c1a54277f514203f990db40dbe06dd82b7815be3725437a237a91bd686e906eb01bb00dd00e47072d8395c0e8a0e8717d0a18a4134e09ca42648f4850c64561208028bd64320017d90cbc0c2b431c041e40f7488bb026d0891815b4041645932266c108e0bc6063705858200a2f5917aebce742a8015440aa40eff07cf81f880f2885c603f02b4ac3ddc8dc742800d91c0a3c0d2713bfa3ef90db40dbe056f0f3b111760f67512d817d920f2065e0615a26ac3e3411916346b85b437a22efd2c0c100579b88efa0793214006c8e051e07d32c5ed1c76bcaf1c7f04015e5e211a408d40ee742e301e115a560500028f024991bf48dfb43760376c1bd60e1f0232222ec1dde9eee46e3a349c44b6f0660cdc85e845df02efc0cf884a544538e09dc274f2e1e5d4f239e544e2341fbcf2a679528401433722e78173e05e84280039dd1cf686e906ed81ba00dec04644f7f88ca82803ca585eb234bd272e67624516228417bb0f1c90b923c4b43010f2687936388d7875065145410bd75b92a1bd11bd486e906eb037f81cfc0e0703a401d507910180617ac8d2646938371c0cd48c0625850aaa0328819a90dc88d2a06dd8f2000a3c454a0cdc84c90ac2218c01a0e067c45d5017a1177e04a5445388f5d3156850c0cb53c4c5d008dc950de88dea4374837580dd00dfe070b8391c1cb60eab07038395c779e3c5e078fadd8577d6e73a0802866e44f38e4740b9c8bba02f422ea81756067c5d0621295081c0a6b1c5f245f8147410173581388d1e5705c902e30f0e478308dc75e202349c2c7c859603f721479e0cc371d1a4e0d260d438f0e90b2cc89e0a3cd69678443c3546938371de0c4100117ac8d2606ad01b681b7c1a8702fb2a22546603c25456f019700a620c2b442789ae833728cc07836a40e0cdcbc1846e3a349c0db410791abca17681a0e937244fe2f5a0cd2866a4653032ecc9fc1e49645285c60693834781f4e86da11312e4b866da12200ce03c06780b0a3e1c47b88c868f1f41866da337c0800bb9d4204820581d5c0eb603b083b1c0ed40edb076f81dc0622c8ecb42cb03b390a000d1e1df4a10d077d818411d750a3e711f08bb702f066e45e3373b91458bdd874023725437a237a91bd686e906eb01bb01bfc071107150391c1cb60e7e07558381c0e440e5703aa03a6c2798bbd042e43bc39cebb7618200a22e8116e37230252a105917563827025722118242c17a211fe3afa0cdc88bb1ddc22f1817540bab033e2129514d6117e08ad144a8200a2f5d0cdc85e845df02efc0cf884a5452d8229c095cb84e0300a18f8774e05854423055e85eba19b919fc0c6b02730e14109f48618030e0150866b42f59770a85f4078b8ee287ed410016e563b8f040da23f8158e05b246d5ae12836b42378155605a657d3a56b436a41001092c8d1e15cfa4e59b4e4199873100fba03c001f440fd407ec07ed83d280f020fbb068f01400746007e85d8ea10d06fcc88bb1da2810f00802866e5daba127876bc86e9037401ca41cb60e9f0c5e810590af423d9033e2231d107c0a5b2a450e7702f422ee80fd28c67095f223fc7c741005769e86e9037901bd0118e841e1d91845686ff0391c0e520e5b0252a15e8177e053402c82e549d6d410050cdc8bc61d98a1ba41bfc0e4703948396c1d3e300842bd08f640c7c0590433e210b815b485d605b537638200a1bc80de808c7420f0256808acbb23442d07ca51baeb18d437601508c57c1005082cb18d451d03e396c4c3dee0802a28b11420bdd8757c8bc61d610eb5c082cbb03437481bd0119484644e0b01080117408bb0252a1ed11bfea2f406eb03ded0e180a3a75c90bd74337219001bfc0e17072381ca41cb60e8e02bd0eb89170c3aea1804216410c340b6a1d7609349094a93e64673014d063fc19b90bac7c32117607b4517a03ded1474099e0270a45484dd4eb69117404a542ea070590b9c8deb43760e6e85ebac0216e1c16420802866e445b811910de88deb437481bb00e520e5b1804239b80af40590456b810c80b9c8ba702ea019f11a2e4f9a0dd0988843748256890ac19b90bd08bba05df02efc0cf8ba9d1d5901ed145e80f7b451d3a6c8200a2f5d11760464437a237a90dd20dd60374037f80e520e5b073f01d50082c84a542bd093c8094c0601430123e68200a1038105c3a8c445d811910de88dea46f5a1ba41bac06ec06ff062f41c0e0e6e11dd84a582002df990f689aca117a0206d1ef684260427828e8133c066e42c308a2c45082f7602f42272922a40bba05df02efc44b487e9433e218080a58063c0ce628b8814bc223a0cd33a5c1d310232908c8a28b045b822e80bd098bd45dd375e86f5a1bd90dd80ddb0737039ed2c4419b90c800b8603f4a8a2c45082f7602f421768177c0bbf033e219600a583a3f023221bd11bd486e906eb01c441cfc0e2703a281d50139c31cf06832b39c637c1005115c08b7020b267310dd098884d4c8669d14bc06e902530b39c0e880ea732ed391d0200a2f5d0cdcb9f7421a0e8040b9c8bba1b92a8a2c45082f76037a217a10dd20baa05d5837f81c2e0e5b073f03aac7418867c4252add84081c08ba0535845f80c0289ba02680e2f9147413860802866e4374037f81c1c0e9f1cfc01059094a867c42421083839b239b90dd206ec06f58119111948452045389314200cdf99080288bb1ba7a1148114e04541cf30e7946f6205ce420b22ee815ae05e8457f87ca58d1cde49145c10050e6c8e6e437481bb00dd00dfe0388838a846ce84164252a139810b6de52174c37c71cd7222ec739c08c742290de4c6f2417a208028bd7433721bd11bd486f64374837581bb60dfe073f03a7c1c0e0e5703aa039ec0bd08bbf05df012950cf88a5b0453862ad709c08ee02d401805082c9138031f01371c284100517ae866e5b92a8a2c5eec06f446f5217a10dd20dd605df82ef81bfc07110715039f81c0e0e5703aa019f1094a8a5b0453862ad4ae0b84e047702d3c18d60601420b2568109cc063e045b8137027cc69a037a4e6047306397f47a383e79cbdc3ba81deee5ee0f1207e4068f0da9523289aca71f3066e5c94a10d010d6086f1ca20e54515340efe03f081f981a3c05001943216580fbca28b17bb0dc950de88deb437481bb01bfc0e5b0755839b8723a376102e725681177405e845d502eac15fc067c4252a22e814d631a345b513e682002206d1a4c8d2f469381a601b8e0dba034702f59359413971be4066a8200210301196077e03c281e300d1c05001b2381e09725e0f0751458bdd86e4a86f44374837f81cb60eab1b9a13cc85ad8dc951bd686ec07370e4702e74c8d071e2b89e1beb22a681dfc07e103f30347830821a071c77a2e18174c040145eba19b96f8e1f2911458bdd86e4a85e8437a237a9177e0bbe0374837580cf886f1037c837f81cfc0e07072b81d50094a8a5b0453862ad709c08ee0300a10590ad809b7045ba307869324e5c1a4e126a46e3819a917ac85ec25ab07de03c137d682002125917ac8cdb5beb22a6c0a9c0572468f0ca191b1e86c9436522cac0b2c1857069381a581a5c07de4352035ac1b0e0d4606e5846f00cd2866a42472246d193c08db049da341c14ce068404af087d1096206444527018c009d414c2027b012950a000f664453b74f8200a2f5d0cdca28b17bb0dc95177406f446f5217a10dd20dd605d502eac0dd00dfe072d839f81d5613e646ef837bc0cf884a5423c8121012d6117e1123010590c0284d0314d0400424b22f5908180466046701a385dae86a046a3a46fc1a4e0698036d01b988b7c10f07072e1160b2cc8b20802a28411458bdd86e4a86f446f5237ad0decb81d0374837580dd80ddb037401be41bfc0e37072d839f81d1c074a070383a6c1c7e3837020b222ddc35c1005082c8ada0db1a2f1858fce19d6e3488a7057f95ce8200a2f5d70b8905d1286226dc086208660300ae0a553f4e132147ca0ce118e86f446f521ba41bac0e5b072b81641178c2c1a0e220e2a6c51071107152c0e88b9818d02c2c332c0c1c335a1a4e0d2a035001a95a88c18e0f8cc2f5d3e52844003742375d0ddc86e90376037780de80721072b3825873ba7ca913ec1005081c045204870e0a50a82382c0252a93b1177e0baa0bd1049e05d58665429b4153127cc8bab04ab98ab838001d0420ba2fe65bae042b56eb4860c0abd08bb1c0b88d9d450806ec06ebb7538f94a11006f24dec60e52872a437481bb00de80dd743eb0500051f0bef520ba874043a0a1bb01bbc103d43771f29854b040196320231e10cc2bba094a84a647cd31a3437a215e90dd21ca60abc860c0b0937e548e10a3e542b0ba602f5239dd0e788e7a4374837580dd806e8072f839f81ccc0e4e193fb2ee825b04a5845390c78c2087b4872ba41f02f5423782b7437dc05eb219a90ca215ab0bed06da46dba349c0d2c06a0035315a9834736a5845db7bb84538462845b85928f94b725833e22ea80b08b7a0160d0bd64335219a5305c065c096a85f683742375d0dd206ec037a038181cac0e77038001d45b20cc8d07d3411506374decd66b8b31f1bb5a1bb00b208df605df99aa82f527bd9990419b90dd08dd7437481bb00de80700038901d44118eb0ff045381398094aaf9e45df831f926e418d02af417a92b368e77473da1ba41bb60dfe037b011911194845a2429053413df08a76f1b0401473baddad0dd2085a20f5040145df82ef86f0e84a5442d944085eba19b908a808a70252a37f91bfe87004380a1c090dd20dd603760376c1bbc0e56071581d001c4c0ea60273019f109f28b1a031f018050ab806340b050e77473da1ba41bb60dfe037b0231d114e04a5429a13e69b9a05ce83a8a1bb18aa41ba40e6c173a114e05812b9d08a705d5865dd118e8b1b0bd10416481906f483a00943120ba31a209c9066e445d8231d0de88deb437b21ba40dd80ddb06ff0391c1cb60e9f0755839b81cf61eec42e722ee80bd08bab05d5012950cf8853408bf045689f3419b911760bba02f422eac175404a5433e214d1204434991a568d27034b01a800d4cd44611948464445ba2469b8e2165862fab22c453f814f972fc1fc00d1cdaca08028640051f041744a1884e458d1026dc10cc31a342c8a2ef863fc186856d419986c7205a11b8121da80f0a07a803f081fe00ff436fa1e5d36f9431503b6c0f120f5703f203ff80f32851c6d4b36561b7b07d05b67c1001092c8bd6433722a6c0a9c0ec6077d83d1c0fcc0f2742b927ca51b1e86ca43742375d1a4e0d2e037481bb00d480d46073b81c000ea211bc02472246d200c08db049da257811f60d070252a3efd0cf885d63e7304005b5ea3b7c1e2e2b9f43cd2371d0dcc95ba469381a6011bc08db069301a901a8e10665b48081b85eb2336d6cf0b6af1b592315c1db4078803f8216585f5ac5f66c8e0782076736a59b5187ca51bae86ec03a88da990ee0078c03ff36a58803368782002da7824b41001092c8eb6077501eb06d1e066a46e3a1b992b748d27034c0237811b60d2603520351c1036893b48de199d8200212590ca2126a49cb856ad2372125926f1066e437421ba91baeb2f44374837580dd80736073b8383c0e5c070003a88d9882e7419b91e6c0f1e03cc07ca56c8e06e843752375d1e5686e906eb01bb066b88736073b8383c0e5c070003a881739200c1f3945e302eac175404a5433e229ac215a88ba057f812e516d416420a38051930f9315b12371eee46e3a1b992b748d27034c034980d480d4718ad93769b188cc4cfbdc1658622cc8b26454375e16562e0e12a228f382f422efc094a88a70463a62ad16360b4f32ef0b7702e1092b90f320f36079703c797f3c11183e8c371d0dcc9f08469381a6012ec0d2606a3a47b82230f4a827309ef86fb892b8f9d212591b8e8dca43732349c0d2c0698035201ae41afc0d8706a3846f00a620cbb02a0214a0127688fa02462be8c51541bd120a6d7fa174ec93a0a3c31e5046521191117408b70c5ea1ba41bee33b84495a723112ac62220802b58717af32b152c3a17508364100117ac8fff0653019a91b8e86e446e521b991a4e0d2a034b01a601a4c06a4036c81b681b540d8703708351c6ba28a9a054d82a7c0ec80efe07a383e780fc20fc643f201f980fbc85a644c3016580a0008df07dd23c9d088cd6161ffe05001ac181e081e0c07a6076783f7d1f7c0fe6076703f781f4c07f104c30d6f5086804440795a237cadd4d6290a3c358503f422cac445822841145840186b4a849645eb23ffc14cc063c03222293c0c64054042fb2a40d0cb804b0112c05dc8200a2f5d1ed488bb1244a11910de88dea4374837580dd00dfe03948396c1cfc075411ee815e80bd08bbf0252a129847cc86020300a93c8354a105a49148f2b42a4b586826418899abf840085cb34d6831e22e28633819114660855630c711bc046f8876548f6848c420c9a2d8533290387ff8b35916f42e3a47a781f800f08076903fa23fac1fce0fee03ea013086ad02e7d69fb0dd7437601d44200ccb62152c0546688f07024f7b237781d4c401a1ffe31161aa92d55d59ac8b7a02cd07f499e4ad354166e0fff02cc8fdf87ff8d53c67521fd20800849645eb2d439086809861a99a233808d0080e164d0b4e91e0e8dc746e5a95105a560cba0693834b8191c86c606d581b680d9405b24ce981848565cd44067929f1b06e3a37291b9686e65a6a8349c0d2c0d2e034c01b680dc206ca06a383239191ea54a1a8a211140f02076607dd83d280fd087d103f501fb01fb632f46007044603f4a3ca92378b95659ac84455c75350b1a852cea43c24cea43b4cd3dd2c7c33c9566b22de85c748f4f03f003fac1fce0fee03ea013080a00d35a0a9210064ca0a24a949c03a7e69eab3a90fc134f359d48f4f9a742d3bd16f404fe1ed733c946e3a37291a4e0696036d01b8598bc2619a70c19b90e000e7a0834a2e78173e179a0cdcb4d74292014980fa887b25695832390c7008bb36cd33aa699b051e66cf0bd646e3a37291a4e0696036d01b84624e323a699434c959d48feb99d48fe7881ea1bb01bae0e4e1a528b35867928dc746e52372d1a4e06960697034980db406e103650323d5eec100613d50c65da57cd13148ec1f1359d424d783f421e081ed487ee4cdba7330232810060795a14798334d27c694010061a398cea43f74c03da4942bd8602a34980647a18c45112b4915c7506e1569581a581b9433e41a48879699d48f6b9945a9280207a8a3b037601be01bf4040143372cac54b0e8bbf05df019f10bac04a546ff21ba40de406f412820119111948b1e022b210845754100517ae8aef57408aee857b0d1a1a38416002f54d0e90a00066e4523814901e4c851e086bb25399990d1790dd0b2f4437481bd067c8963e03d9213f8cb04d0e967c8963e03d92cb8d09fc0e7e437481bd0f89c2e980bd48e77439e21ba41bac0e5f073f0399997747c4d438ea4f0226b11bc02e0b2468200a24a912569130445381148082c88f642190a1ad15d486e902c0246e84fd01400678e8ffe1a1a214647cbc140017ae866e59e3a18a818b6062e062f0317c0cf40f5703f2026186836851e051d01e650f828f97468f0cf91194c0dca434b01b859b343479a0cc9f419fb4cfb80f32b3fb03dc258f8681486e846eba1ba40dd806f406fb81c001194b1cb448d340619d003fad16f4cf2608028df746fd21ba40dd80dfe06f58232908c888a70229100891b3a1bb01bae0dfa19cf339a8200a375c1c3c0e4e027222bb915de886651e133e846eba1bb067c8963e11b387b899f1a58f99f2411910860105a0b82cf260f70a3674f89a91d80dd806f446f5238bc0dd20dd606ff038a81cae05c119e7817a50bd48bab0252a14d19c44ce1d0dc2869607cba3728197695020cd486515113066e59de22e78173e33bf199922f390a92cd76152e054819ae85e699dca1520667441a6675e2f5e0984051e12550df746fda1ba41bb606e8073f0393d971ccd71669486ec03128313cc3243fb95a56cdd6175617aa1bfe0e570252a2eac12ac16120bd2896e3593092a59b7892b8495224ad66de2d2b1fd7337946fba1bf11bf486e906eb01bb01bfc0e2a07170395c1cf4338702f5217a5175604a5425c025bc27d410050a880a8e027d213e110be0416450303e5d0ab20b074c5c01f05194ccd9a1254892b59b783fad16f40cba0334a371d1a4e06da662f040144838a045082c8dfe42ac820fd802c2ee96334cc1d80b4336d191c8c8f43190343d5d4c1bb01cf4075108031eec992a8e7a83a8b33b8200a2f5d0e4a8e4f439421ba41bb60dde0374039f81bf60710020b224a90862288b09c92f98082d32fe597a040191d3e8751437481bb00e4a074065bf0aea4392a39390dd206ec074f84019963c37f966061c020d4cb32120eb066e43d101ea41ebea11a0cdc8b9e05cf81ea40ff20ff607ef22f3d0b380e77473d21ba40dd806e8073f3322863f8b26872732e388c12498883585e9872da1cb90dd20dd6073b81d40f76417a9175694a217ac8c8e4647a18e4cf041b691b6e8dba469381a580d3006a00353034bd8b4c3c9d0c44c9460a920a96080323a7d0ea286e9037601c95929c2eec0bbcbfe60b382e6f1963acbd00dd80e4e65bf0ba605578b5682f5242502c2c375d2bf086ec038001d445d5042e265d8cb7e1476be3617ae8ba6055782ba9359c0ace0300a16800c122d5a17aeb2521445b2df88a085408200a2f5d15de8aee42ac015645d4018061bae95f8437602efc0e00324e541e04a5847facf6973ea375d2bf086ec05df02efd926ccabc3ef41bb01baec94a0e000e7a03a88c02485c4cae5086832ba48de21a911a4e0d8f0223069087dd41110793c1400656091bc43522349c0d982ff442e882cdd30d4ca78793c140065140f2744dd81110653c8b7705cb02e5c0b8c05c907dd234780c442271170721465915c1005651a0fba59472bfbd62682a1417be81bb01254892b46f581ce41cf4280f1411aa688311328b82cf0be896a2cc0598334ca101f748d1e02e0014700c44b83a15b6059e068f014700b82c9fa5cae1006088c228b193c817a51774c9e20b880fbf46338c959188c3270469381a6810ecc982092c8cdb4352036ac19740b5f42ed02edc1a1c05e8449da19190ba2089e046d814a970cc336d0d4006cc06df8371c091caff4432322d180d0819a23754323e0dd80e4e182a9f039928040185cb0fba843f0221c20b4665033741c017fccbe90871c1ba40dd80dfe06fd31918380317f9723826f9137e8400448da123910ac083710370bd744cd04548139486014304af928200a2f5d639c31d4082d09fa3357300343742375d0dd206ec073b81c017fec26ed913c2cdcc9fc666480341aa80d8488020800849658f3a232c08cc08ce0467811a01d5e0eea077b81df80f0a078903c60201c101c092f18fe21a38130c09fa05eb2c4bc4f4c85ec031881550191e857046dfa1b851a4e0696036301b681b94051c0334a32e8492405665064313b8773213080a3c0bd642220bdbd0b8c0d1e18e183c1d154e0ae742b8210e9158c069a469b2349c1a5406da06d531c498c921a398dd41bd11bd686e90376037f81bf4c0620b920bce473ba39e91cf686e903760376c0dd00dfa037b1c8e826d022d85f2c84e4430b09f6852b1f1184cd811444f3426788134100511948464422d02178094a8956124d186b0bed312f429e314f834882e5c5fdeaa1417be8a96462f0c54a154e09fa06338c4cc625e0c8f42b8236fd0dc086e14693834a80d2c0d97036901b640db40dce06cd036a80db00dbb06e525a78ae805908200abea45ebc2f5d0c80099a0278218d9632c8c170387241ed424418c5444c190059ce18da1336045113bf09fa62b105c9603117f00de9100658ab0751837421ba91bae86e906eb01bb00de8072e038001ca8118e857a045308f657c8439e97fec2ee82dc42a9c629c2b9e0cdc8a470292054c833722e78173e0ed603d481f880ff20ff605e7a39dd1cf486e9037601ba03e52a8621236b164091d04614864aa188222311982002125911b4046e2651044414b4849497f7aa9645efac54e08008496447f12e383470c4bd89e41bb05eec8dd73e532a14037601ce41cf4c50a624a2f5a0800849646c7a1b291a4e0d2e069301a901a8c091b424726754994c10053daa31341675024a9501eba8a154e2b9e62700ee6428e2e7a82220bdbd0b8c31181e0f0b9752d32a69431ca58582e4041757fb42f591b1e86c952ba2349c0d2c06da03708323d0c62951e1b1e86c943652349c0d2c0d2e036d01b841b960669432e0bdb82fb4b3a9710c2a9c0ac015c20800849647ff81024081408160447811200892044a044b024e81d5c0eb603b083b1c0ed40ed7476d81dc0100c040604fd30fd822a301d843b048e84dd82618605c0d1e05eb2c1b060e88b77186c83b2d172c05c403ac21da10a381baa065d019a5191c8dc746e5a1b991a4e0d2e034c035681afc069c06a38416410ec0ebe447f869b112349b9e416d3082180a8a0d90b8a076857bb02cdc4508228b1850236fd0dc086e14693834a80d2c06da035601ad01b3406c9185b8c2e9212a0ece44ed28be809920eba5286266a11b3c276d13b48a4f09990bd64318018c80bec8ac612c2015c11d9c8aa6185608be875d419b9117630984232231f81bd4867c46eb02ea81cae05e8458d05828647a32390c600638184c03ae90c6419d620f30bd7445d811910de88dea541601ba41bac07110715039f80ea80c67027303b3909f484f942a0826d849de8601465394b985eb228bc0a92051e105e21d6143b2a8f40335237290d2c06e10647a1811444cc18115b6306e428f01d610b84c0e260ca306a0eb104fe17b90eba8280019985eec100616752e1282800c05460c205c24ee705005f7530541d970549054b040191d3e8751437481bb00e4a1f0342cd0c11c5ebc2f5d6064304442a482a58200c8e9f43a8a1ba40dd807250f81a574c5df88c4f060f0aef82800574c4ff886ec181b0c0e060329f03577e212200a38099f60350a2f147d20bc9819a14780b821d620b82c0660d220a3e02800574d809410d060461f2943742375d0dd206ec073b81c000ea210065ffb0b77022201d611a3c301c5766301b845d88c7828e288982230ecb9245075e980b075897ba892b851fae8d96752d3897bb100683760375d801cb96434ba2e782077040143a8a73310dd80441043d1586975405e983948396c0af4164a0dd20e56160f0401443b821fc20b4323d191c863220f30b3702f4a2ef8177e2fa4094b066c57f98cda83362bfb466d4319c57dc2f5d0cdc8cc60663ae4486eb87b5550c42f5d0cdc8cab032a018050cc419f2400a7ca60cdc9f29421e01ba10dd48dd74d0da1ba41bac06ec02e281bd01cac0e77039201cb80e00075117e401295215a8bbf045d017a15f868baa057f819f10b208c7b15b50bab0453817a10b088b1b118f05e845d581295215a88ba057f85928d0d87ca4207ca862543086ec207f0496436d236dd1a4e0696036101a9823785a4a109e69060b3c3eee0844105a0a7c11bc4cd48c8e846f8a16826d026d9718c1699091c9eed1b551ec90cdd05040a0324f032830640070f03a1ccbe41c000e2c04a5429a0117027d4b00080341bb9327c180617ae8e1e03a008bd4270c38bc0e3440723e508534094b0c7754bd284a12570bbf045d061c120c804820495a1005166e05e94afc039ed082c8ddb041f81bd8231437f90e0086e903760386c0e98bdce35621296166e88b24a4c08e7094b074052c110594adda2fa82988a2a84fd2f6885eb2336d0cd2866a460301a10643c2f5917ae8cdb579883b990d1c2f3242a202a58200ca7a6474fa1d410ea2875242f6018080a3806e906eb01bb01bb615a8066f0386c1c56074007130180513760bd748a9213244192077844cd0b8c109cc06160312818600c6404f803c02323d2b9095da4777236fd295e063c06938356809b087ca5e249e9a17ac8bd7578a2346c152c100653d323a7d0ea2ac0002f6018080dd206ec0783a37dc1c360dd703a009e7412568601465d056a0209a0669427229e480c4a1e025e240d1e4f4d0602176582cdc5ddc2f0843760bbf00f008d1e13cea7968380039e80ea210b842f4a17445d5007824318815581694999c1b55040145eba375c1c3c0e4e03a001805359c8625057722b5818740416442389c7821a0bb980f00888e0773234780a3815a85cf52eda4f6aa375d2bf086ec038001d442170aea8055501e091a3c572a1dccaed743472ed5848ba29e848d41a810d448d46469381a581a5c06da037081b294874147174fc16505d640ee65760a11180f00859603c127bd85d2c7ca65d7a0780468f0147175d416580f0485004f550bd75754a1bb01c9c07400300a6b39154cb9ea5d4e07804447034785d5286ec072709e745ceab9ea0a009ff25cca19ba5d3a059603c12140059d4b71a094a8482082d0ad6082d15a812bd95c88200a16580f04887f043b87bd8082c8dd7487b01bb0311e129619b685b2434285b0832f02b182d94699c34ba2e774495a24a90dd80700073d042e10bd284ac04b704a582b4815a80c028ab7082d0401421f0221820b419445cc419aa0dd80740074dae5485eba2a980aac1ace03c1218050cdc8e7e43a021ba40dd80e77038001d44217085e945d582ea821721296227a61ae0c028ab74f7d0cdb433903b680f10186f4cd491bc8200a68d410f40441082d119533c70bd7572609fe919b48aee4577a30dc1836180633ca2f5e17ac86694335219788e3c100110d4086e103706014653867c846fa481889da7bc86530237c11fe0cbf03342619824642de80b821e5a0ed0875e475f23298197e19a22280248d0f2128380c030bd744cf0267c546018064a5010e343760375c1bf4092b529b8b8755c449bc74a2d289c094b2d381709216505a86438e0a989ae53e3904a552700dfe824b236fd0dc08d27069501a901a9c653a1a3c05a15c070fba42df0fbf820022f5919b68a9b02a703ee90ae0a5744365234b81b964a0e08008bd6466dab5545bc885f405f5019240c940c96076f83f69572c0cce46e3a1b911b968d270695034b81a4c0daa03650b7180fe48aa702d3215c115ce8428020c081b820022f595af82dd8426201314098c098e03ad03cfc101e1c043dd709fa5bab084e04278516820022f595b162dbe166b0b71d1536054e07dd23efd0ae086ca46970372cf774b705167610e352ad26505226aa0d64ee60fd71457a88993dea100108028bd656c521ba41bee0e3b0495a24a911ae09060483812950e0086ec06eb8105908e82da5454d82a7c1f748f7a45bfa8bc96caaae5016fe0f7b47c7232980b300bba03f42b3e00a988a5e15d4a293c18ce09965499283607bda3f5c51e68dca434b01b840b300c8e5459a33095caad8786ff038385adc1296166e10e352ad265050dd808d706eb837e851729c8c4a75a86b829e028d80a321bad07c381f145abe86ec038001c2021c684a556b70b35941ec2f5d120c05de04952a1a11bee86e9072f81cd00e940b3f02dc230dc162c10840cc9040146eb837e81256892a54452b359120e0416423a0f76820021259102e040c02330233808d00788078b820380f008b7f16a3214f04f389e9a13f49e5a0b3c27fc4ca0a95690dd80dd706fd0723149b606f44d7290e58783ab268f774166821c686ec06eb837e81c8c0e4e03a003a5c1256892a56950b48168442de8dd54100511d42526020b2129508640dfe457521ba40b5291ba0802a7bd0f7b0129512dc04b6024106b950bd28416473ba1cf1107e0846089b81ba41bac1ad30575233281cae0b0748a70163101641005506e040145eba10590864b2c21fd4986f47cb2b26c0dc28cbf3287186f43e02b26c194c515a1cde0e7759d9040045eb21538153e0fbf43e2a2de8197e1b894c2d05b285e7aa01433741278094c0d1e59c90bd74304030684e5419b959b68957052d824ad1bee86e93e1b0b3a11950a3651e72a6455b00b25c5932acd3166a02dfc3f4c16f8d65cb3290958092b46fba37e90dd206ec074f838f9661c166850f805ea42a6239dd0dd20e9f5985054c4200ab2701256892a423902398095808e7151f210c810bc0bd7565681668217086ec07230393815dc8aea43050abe82ce042e10bd486ec073ba1cf11c8c0e4e03a001d240dd20dd60388838a81c6e0e5b03aa28ab82cd288485bd0fea85bd0f0787ff82de83fa43ffc56522c001629a241c58d6054c56468b1fc58caadb2590884720495a37e90dd80e7a1631819b9585eb18a0cdcab8f15eda19f10bacaf7e0cdc84720495a37dd1bf486e90376038dc1cbe073406f58b1b40a6c8d1603460b1890b420b3f58cd0450045d8461871f2ae350dd8047206fd092b85670b6f95c78afed5edc1668ee44b171571e84720495aa43c1ffeadb20cdc8fff033e2af6d08e4092b46fd21bb01cf4af320cdc892a46fba1bf11bf48dfb4374837580dd80ddb0388838a81c6e0e5f039a01d281bbe0e070713839980ea80e3e073d0387c1c9e054c5616ab0c0585c866e467301a30506485b942ea0b3f833723458549a19f21ffe2b6c561382b380b7485a1167f066e468b019f157f68472160302cfc581204ae434002b3808028bd742dc2b0340c028c2e030c818700a6c857645772211c162e09e6027304f985eba2adc08488c160aed040142100454833242f5d175e2bcb055b018050ad2af721d3ea7f743748241c1bee24aa0802abeb0495237dd0dd206e80378838dc0e94041642b5014d917ae845e033221870433c1005120e0416437421ba90dd20dd6070d81c701d2c053655d506648200a241c0b6ca972185c15da0802866e55e3824a91bee8dfa437481bb00dd00e9f073d010590cf88fff15e48a9355b6445cc195c2d6a0ad405a15669040145eba19b91ffe0907020b29fdc0dd086ea433e21ba41bac0df7070d839dc1d4e071c0495a14d90958199f05bf83f59575406014627827291834060e1a0d09b6208d0cdb465d8333d1b8e8dca469381a58572686e106870c8e85eb2336d0c92064a199f0496466da1484148c22d11eef0b7f1fb50b7f0fa10b7f1faf0bd6436d017d90c72a40e0cdc8d1657150401471da411471f410050cdcab7c0495237dd1bf486e9037601ba00e680e3e020b215310d18571208028fff0483810590dd0a7da03748adad1bee0e7705b5824ad09580bcf05bf82b387eb42dfc7eb410050cdcab344374837dc1c76092a42a62241c0d182b49082d040145eba19b954c42a6315350ac8156522b3b15a123398198c066c466ba18240c02a85f0617815310d182b49020b2241d3dd41ba91bb4a7da06eb0376c1cd4073133410bd75532aacb40cd88cd743048a098300c10050e988e9e4374837780dd006fe2083040143740397c0e680416459f8241c2dd42f5d198e29af15680601873f21d010e8286e90376037781bee0700037728288200a2f5d1ffe07f4555a8a99555b88bee1581a1d311d34874e474f21ba41bac0ddb06ef01ba00e440e4f037f010591256892a42190239c0b780fd64623a9c385eba3ffc54baaa6102de03f59188e066c430c830dc0c382af1437e237ed1bac0ddb03910393d4e1c10051254aa3e442f0ab7452c0aa30470da1c411bb606e906ef039d80e520e5b03940178815dc8b2f02bd0b278cc60e7e85eba3ffc559c2ad00300a39fd1bac0e960665816f00cd886281fad0ca715158cd78200a2f5d1ffe074c474d21d39535e06e906eb0376c503e2818073f01d501c9e092a420b2180522e604320653834190b78060802bb0fd68200a2f5d0cdc8fff06730aa590e988e9b43a723a790dd206ec06ed837780dd00e7e071f0387c0dfc041642a6224a908620432068b0345c0b780fd654d3018050c4c139254de040145eba19b91ffe2a740495a24a911cc08e702de03f5954fc86260336233691a2c0c1b02a62a8f91c7c84320376039382bb42f5d0cdc8601473f21ba41c760e8f02a6232d81a2c335e0cdc8dfa540fa1bb01a2c435a1ffe066203362311c0b783f5a0958a5aa347a2f5a0802841653f42a0f9525aa53950b29588239296a859baa1f832a01959529c16687ed42ed9437442c45ebc1059179e908d0dd106e8437721ba41bbc0e1b03a62a0a83372a6850cf888e7074fa9edc495c1758ccfc1559450419b911cc092b46fba1bf10dd20dd6071703a7c0e320a06033e232a828741005082c958e121f0496435201b181b560dce049da14c0176e068845b3231dc565c10051bb40e1f020b226dc2724a6bc21140d064cd383a9d0ea886e906eb037f80e9406fc14d8892b943e015315108092b4256042e10dd80e1e03a029c49504815311c768e3e437481bb01cfca7160dd086ee4374837781c36074152c1040154b5211c811cc04ac04738255853ee8e7e43a0a1ba41bbc06f406fb81bb94f9419b90d180d17164d066e54d3a33985380a9e053e10416488e8461882e819b10e98874e474f21ba41bb60dde037401be41bfc0e1f037f024a95022287009c9040145eba331c0c3229d4020b21ba10dd486e906eb037dc0df4a222538a86ec038901c581c7429c90495237ed0dfc8ddb06ef29628200a2178510e89cf09cd0e1e074da9608577215d9165e2afa17ae860146538a609535e108a06832669c1d4e87544374837581bfc074a037e024a95022332e0802874c474f21ba41bbc06e803a501bf94b64a65d4d0c311c0cd88c3b43a621ba43a142f5d0cdc867c54bca3a7d0ea28bee037481bb01d1e6b9a08028bd743372345853048bee143aa1bb01bd6046154c2824a910bc0416437421ba41d1e074c494706fe54ad2377874f410054f9ca81f140c01bb01254841646f582178230c10050cdc867c474fa1d410ea286e906eb01bb01bee0e9606eb89f391254a7cf1997092b46fba37ed0dfc86e906ed837781cfc0e1f074f02f5d20ba27b00336213910c3818060cdc8d1621010fff1476024ad1bee86fc46fd21ba41bac06ec0374038b81d3e0e07038c81d501bd60e3e02a62a50d0a321c160f95040045eb23ffc526c84c4026281318131c075a03ba03cfc0f54880f3dd70fff148783fdc1ff40fc604fd0a4b90b28a3be0cdc8fff147f83dfd1a0e067c5444a56a05238a91402ec033fc1edc8fdf450fa19440c6204c931370fff025727ce1089c0d2706cb8a434114e3f7e0cdc8a6a033e2281819fe143a166ea2124be4323e0800849643188a419112c057952a2116e8647a15f92b8a1b8217ac86da06e704d5c2fb43ffc1fee0ffa07e3027e851e68dca434b01b84191e8632511306525113066a4334a19494224156420b4232908c888b7317b049645eb23ffc11ae08e6145083fdc1ff40ed7078701ea81f560fc607bfa28d8194c066a46e3a1b911b948d27069501a580d4806b906bf01b681b9c0d7a06c3824ed517c05f644fd0293c092c8bd64285287d00a048530065f015010a2c84b00613068885278265850bc32980cd4913d0b4d0496466da1484148c0f77465322d487bda1fa10ca406312b4b277f03f4a1fa1375443a217ae866e457522bb95124860a055f21399139c8a6a4b150b3749e10c0f450ba1b791a5c1afa0cdc8dfe438121ba41bbc0e770753017a50bd48bbe21b10bd7457522bb90c140601484601859443c313cc17c146541ec95793bb4243c49541005086204f90a6d066e46fba37e920c886e9037601a301d3e7b221c7c87204376037781bf4073e4a170abe15d50dfa03a483a6c1256a84b19af04014218890f864721a21332036fe0dd00dfe0de384a58495237dd0dd20dfe072f81cd0094a8b3f02ef05b98200a38ed0e3c8e3e4374837580dd806e806ff01d201bf40e9b0495a24a919aea825020b21208094a88e604738cb68de382398252c266814ac286e0cf8a48c1d3f0bd6466da19700bec86da4693836fcf8949dfc7c7417580b3442e214ac099a143504d0082d04223e070adb4eff06ec06eb9c8c882e84e48337238f81cf4075102a6242f85e7c1bd1498686e9073f105d8495aa04449541890336423a808e832da10bc04820252a2558230c2f5d1bee86fe4374837781cfc0e9e4f970bd7437421bb90dd20dde03a601d053e5c1005120e9fae0cdc892b4495223a808e404a5425b025b80a988bcf434105d985eba1ba10ddc86e906ef01d300e8219e50cd9059e207b0b3a38930e9b13e72311c336410051d3e8751475321ba40dd80dde06fb8375c0e04092b449521059120c0472094b040143a621d391d3c86e906ed837780dd00e7e070f81bf8082ca50c4211092b83742375d0dd206ec06fb81c001256892a447382418252c1bb081dc241c20b42f5d0e800e9b0300a19b10c12335e17ae8ace05dd02ba915dc85e94305039dd0c0286e91cfd0568082d0bba4f6d0a2e45378a2b85bb224a90e6886e91bef206905dd061c1120e09060ee404a585eba943120ba060e19b50bba4b0f0518144f24a011459eec8537814e524749e914f3a957a17ac85f6436d2349c1b7e0c8e5198214643bd418c8191e86e04695036a8155461ae4f0227764ad4045b919b68dc746e52372d4a880d27034b034b80d8c0dab037081b28191c8570468701a100b62159a17ac85ec4abd0bd653b9a1f601a3c277413bc217b13bac9dd90c6461aa4aba2f5a4abc85190f890400424b22f594e1c8448022481128112c0eb6076383b681db607700403010181a3c274542f609d594abc853a028e028dc146c043a469b234a80d5806b44e6f0bd6431c895d0191c8ae7457321b85154e0c27034b03b39166e0dca111608a2c0cd2a7123dd90bd6539a09cd80bec86da46938355c1ace0dbf064728cc10a740a37051b013304ebc95ec1554572217aca71d0647a36fd0dc28d27034b01b181b3606da069b81b241b9405f6538a0336d2b50066942b821a101974068502c48566831902f590bec86da469381a681b7e0c8e519821470146e10ea0a380519051b088843ac49b7d1f940d1e137c09bfd4de8863205eb217d90db48d2706df832390f8c8519466125f305eb2323d2b908dbf469381b688a242f590bd807c6428ca55e92c68323d1b7e86e04370a349c1a54069606cb81b480db206da06df037381b340daa036c036ec0d920dca4b6505190f8d0bd6466da99ed0c540c56062b818b018b407ac03ff02f7c0c8a8d1e06dfa1b810dc28d27069501a581a4c069e06ad035ac0d720d7e036301ad01abe06c906e5089c80f808501135002b9d15cca6a2020022cdc4d56a6ae1359a10a8085827ae0800881b49e8220e8206013620a321b89052fa6a387b7a92250a5824a9452f03e590a321b89084e8566820021588ac2c1001350e2695534c210a01036882f020c89da8200215c10834954e166e228b134383dbd491288bb023221bd10dd20f9646ff06e2447ba1f391fd504005340015c10834081b42130213c4f5c10010850056649e826e2426c434784b94a5f3531a298fc4cba8400483b031d84ae80c8e46dfa349c0db20dbe06e70197014cc06885332015c11856841a430b049645eb23ffc18540ac60cc8a12d02ee418e44ae825850647236fd0dc086e14693834a80d2c06b206df01ad01b9409cb13222100117ac842806138206d0cd2882f020c814e84ebc10010ae0841a040da213d2d4410010ac2063a12ba032390ae08dbf420d0349c4aa68d9720ff040045eb2986c4ae825850647236fd0dc086e14693834a80d2c06d2036d036a81b9405f64603830180ae08cce421409638103684180b4d06324c33228b0bd5040045eb217d90db48db646dba36e91a4e0d2a034b01a601ace0d8f036b035981a5e119412ffa10a01036882f020c88cc10c78053a04e589d782002336d0ae0841a05538206d084a084e03420343816cc0b374b9d257b4be3254a191d0bd652f502b991b1ea574469381b692a3c100117aca5e242b2018484ae825850ac28ae7820022f590bec86da46dd2349c0d300d8f06df834bc15ce99bf064722a9c1556081b421282cdc4660851c1198214641a0e0f3e311b0bd652c68323d1b7e86e04370a349c1a54069606cb81b480db206da06df037381b340daa036c036ec0d920dca12d902b9d4afe451208008bd652d3815c115560aaa040da17d9109e0639032e0c2b82002125917ac8fff02b7010a01036882f020c010642b0805f6430901584158c0c2702bc82cf80cd2857e05a5287d814de05d24497139882d70b3e86932349c1b7e666a0cf8865a227114c90bd10b37114585e992bb0d268553815c10c7295d20dd208a720cf04004c30257210ac8561617ac8c07060302b9d4ab095d21a4e0dbf4ae306c9434b01b840d1c323a119486f446f521bd90dd20dd606ed837f81d3e0e07072b839ec0b0a85e842f522efc169e18ab094b1324495505f6519807c2c36d440ed21ee24aa19b686ca46970372c0d08333a08008c8e46dfa349c1a4c0d9b040da10982c4425a849dc2f5915ce99b915cd06390bed0612191d051c22970dca434b01b8418ee323a0a3219a617ae866e43260326c5abc10051bdc0e1b082408f69293012951bfc87024374837781cee0ea602f5217a549ee19ba0dd80e1e335f0bd75290066e83a629478872c10051bae0dfa0495224ad0904415e0c980c9a19af0e9b474f21bb01bbc0e7a037f017a512dc24aa080290e3437601be01bf40e1e03a0024ad11ec8422082e89ca8823892b84ab02568125685ea485e0dfa8a7593e68200a1191357e0416447b02178493c1bd10dec86e906ed837f81cf67c620dd83a6e174e05aa033e21a2866bc25ac252c15b00c7c164612ac89d20cdc9ccc086424a9833721bd10dec86e906ed837f81d3e0e3f0f8f04a58200a1191357e561e0dd206f439190bbf0535861c42f446505125489570e46219b90dec90d446ed81a08898c19b94458228b033e22ef80bd085d94737a1ce10dd20dd606ff037a880cc1ba01bfc402208028bd7437a237ad0dd206ec0374039f81c3c04e444e5213381336060144db841682762276d0992044e04e525608465417080b7c1e5a11d605c932832330191d1efe02a6267311c7e88b606eda287865b0cd7837a2414d1eec3a7d1d4c86e906ef01bd01cee0702207108ff0a2d249017ad0cbb047d019a109188a0e14550bd64fbda1880187c17da43063b9a194c19a20dd20e1b335f2306490108bb023221bd10dd20e5b074f83aac200c903211fe1232406e20d548db0696035311bc825323d68200256e912369f0842371987873ba39ed0dd20ddb06ff01bd8e5342abc174c160a1cee17aa092c8586121f83c7d1d740eee07b381e704458228b080306e291b8e86e446e521b991a4e0d2a034b01a600d4806d206d50361c1a8e11bc06530910c0a808528049da911c0bd085d1046f81231169688fb167d0bba07b5a23ec11be1232092c8a6e02988299d17c422ec08c886f446f5237ad0dec86e906eb01bb01bb60dfe072d83a7c1d5607540737038fc1cf6100612062100117aca3dd1203217a10bd4840603ac21768177e0bba0252a1da114b6054c452f03af911fe1b89465f8371d1a4e0d7e0363036ac0a2c8b6646150168415968adb0b9d066e433e22ef814d40c7e08bf221f82002125947ba05e842ed02efc177404a542530296c0a988a5e11f8a2338119e077a4783a6e25197e0dc7489d0a2a91dca8f990ca4066a46e3a349c1b9c23e811e38688865d032ec3e448cc047ac8d2706df8371c0c88866a4318032791ebc19b90bac06820f7f04a585df031f82c94296cf9ec125917ac866e435201b681b9c093b42fb2299c1a0e065c0344219f10bb405d60bd10cdb5198219480cd48dc746e52349c0d2c06a406c3846f01a1e85aa0b9c88ee31570bd7433723ffc0f280f1e078fa8d4c1e54a387431c08cc10c0406520335237290d2c06d003708341c18ee222c045d840180cf8846442d081bd11bd486e906eb037f80e520e5b073f01d200ea80601432d02b3c0b228b2642bd22efc15ec0baa0252a2cb814b60c8f43180d0687ff88a711a4e22e351bd237290d2c06d0037081911191c863102c30b2e85eb234980d4806d206d581b6845c685f643722372926481326432e034a80d2c0c8e46d501b400b0c8d921bd61d68445388ca8200212591ffe0b2e42be02be8194c05a445a722cf908e20470040da24ed15940bb702400b6685eb219b946542330114e2349c0db40dce02fb24c901a0e065c0647216581e56a22c1145822ec200c067c423222ea80de886f642f421ba41bb605da05df837f81c7e06884252a297814b6153217ac8cdb431c81a100beca2430cd3040145eba18080ca4066a46e521a580dc21234431c08a1011760464437a21ba40dd006f1037c81c441c540e5b073f0180522a489b6027ca27d909c884e6429a030bc13360b26420b22ee8090c219e23841aca118023b1c0efc22f40f290400424b28bad0892044a114e835ac0c784efa0a04093b446d050a826706018dc52371d1b948d27034b01a901b0e11bc0533216a82c308b7515b6063c11711b8a82f5217a5174e43920db47dee1ffe0dca434b01b400dc28a1a08008496516821198119c08cf07732123114ee8b4a0cd49cbd0a1520d50653050a9166a3c7944ea3d2a44581006114588a8c1e54a2ae031e08a7417ac8fff036d037380bec93240993229983ef6865c082ca1b911b948688469501a580bb40daa0368017a1165c85d102be114387ff819480cd48dca434b01b400dc21059431e02cb90c62191244ea229f432908978335418f045368d2706e39b8a85eb219b90db40dce02fb2197026480d07053301a21191c867c42ed016580bd08baa1e570e7b513ea376c116e06f608c906444b1f8c8e870f288cd0dd808ba06f58464836d0451912c439dd1cf686e906ed81bd808c888ca445d18bd88ca1841825607098465428d91214100117ac8a9b02a70101408100fba451b032980cd48dcb469701a700d94043a0ae50dca434b035581b0e88021b9486960370818f091a42f5d0c80892a17ac8bd7432001b681b7c05f6483c8307c158c0c2b44d38138509c88c160300a18a51cfc86e91d0d040142290229cc5f444f036d42f5919b68c56062b83f5d1a3c06220653145785eb218f013dc86b64695036d80cc017da1c368e1e437481bb00dd00dfe06f59c17874fa1d451d4c86e90376037780de80dd7038101191382c40620b8c05c9327908bb03372883108c88bba037a21bd90dd20ddb072d83a7c1d560e7b0593240180cf885e942da029a868d419b911760464437a21ba40e940e9f075583328200c067c45351cdb824b2336d1ffe0522024c824dc097869c2092c8cdb45230502864f85a68f948464824b2257c99cc2f5923920fff034d035780da80daf06df81378191c8876456f81658a6ec2f5919b686a043512351d1a4e0696034c01b680dc206e61031866985eb21508419ea1b5476303bec0be221cb48de21a911a4e0dc70334a32ec3e2c87243e2c39ec2f4c86e0137687063e268dea489aa3758175608a73d510a3a07bd286d914be0cbb0334a37290d2c0d8742d504fc04fd883a0f9d42f594264066a46e3a1b911b9486e64693834a80d2c0698069301a780d480d5a035c81b480db40dce06bd036a81b760d8703708351c43288eda03c402f7c30de91bc027e027ed074485f442fe21830281086381d7c863209f809fb41bf040050c20838141be9cbf423705ec5109e206e423484ba0800849642330233824641de81d7c46f2426c2158426b085a442ec8a7710b311bc82002125942d8081b50b12106009188511047d054ec2a0482f10a620a4f0a81053e053b08595405a82f20800881b50af012592b74891b423614508200210600834048c447f82cf82d342f590beca152427e027ec0a7c83a2080089bb109e046f041d089aa0b542297c2f62841a02a021060181e848c42750289811f4124f431e0416508b08b0f0d110400424b2112408940406092789af82002125908cc08cf419509fa42230d47434c01b98f9d410014252884f042b067084dfc100142408d2706af040c110dc1a88040da68fc26cc10011a4c0d5a040da136510dc5f7a08008bd6430a04e5c09a80669440da372d10dc68da194c20bc107028320421491bc4f9e06a4865d819a51b8e86e446e521b991a4e0d2a034b01a601a4c06a4035c835f80da40daa06c38351c0a0205310200212590a808a2a423f023e811fe081b449da2cf8129e04a90247210685a5410011b8e86e6469381a601ab40d47106b89af851d0f7682002371d0dcc8d27034c035681a8e09ae44278215848dc1af11af48d27069501b680dc87dee080084965063a233c3eb81dea397e83220ca472fe14741de2080084965030220581db40806020301260126c0ebe505d828e83af4819840ce20b44328014a5018c14e40912145a17ac8fff065d87d710a62066946e3a1b911b948dcb43732349c1a540696069701a601afc06d2036c81b681b9c0d7a06c381b840d380d47028b223fc167c208b453b814f809120a174329017d90c72159f434423239161c177217aca074103f281d40a8085040247282050c620c0729c115da4647a2b7c43b42f591ffe05f6431c8567d0d1085dc45870323914ec80b617ac8fff0329028380bec848e431c8567d0d10887642b085dc82f4a42346ff427ec26f41ac11a5c0dcb3e750684032e0485c322428e83fb8a01b102c83dd90a029f3c0d7304965011846f0409085050282014a00cd4893b46e3a1b991a4e0698035c8351c0a0488fa09190496501ca32ec405285310334a349c0dc88d7e0695014591af408fa049da236900341f140a0486b946bba349c1a5c0dc7036e1f7b833521b911a540d7a046f8a17833723a7c1d567bde0d400dc70335219a5141c0510091906a443532349c0d2c0dc706bb019a51976140a17ac8cdb45f30315818ae0f9643e028034401e853e08de266a43224800d0a20802e14ec050528af08df024621a851a540d7a06530a178d48a1778afc41001092c866946e3a1b911b948d27069501a581a4c06a406bf035380dc2186f4643a14e014ec0594028b223dc11f4047e047f824ed3e10881b47f52129811b4082f08ca012a91fae85d102e2017a91cee86e927cd1f95429f014e014ec1fd64f7d07c082002125919b69f5c03e283dd93f628685032e07ee83ef686da46db236dd1b748d27069501a580d3006a0035e01aa00d4c0d2f02842236808dc1f7f12770bd646e3a1b911a4e0d2a036d035e80bec86520a130400424b22f590cd28dc7437221b991a4e0d2a034c034980d4806da06df035e81a8e050942842194811b4046e02fb224ed10368639023e030ad0850246e092c9f590fae01f141eec9f76469381a900db411bc0fbda1b911b948d2a034b035e81b0e0a4f02842150111b40a671277081b423e0246d084c25aa17ac866a4334a19480cb817da17ac8cdb435001b081b7e0dc70335219a50ca40cb70342032e80d0c065c064721f210bec859406dba36e90d2c06980353034bc23781f480a810531065d8413cf34c61bd1f2c87c046dfa1b811a4e0d2a0f97a35e80a5008da0a110bd647a383ced1e7c8652065f05f6850781231091c88f7021a04650309e3e3a08008bd6426282638f92417586834349c1b8e0cbb0cd30bba0bd10cdb46df8371c0cd48669464f01a101a0c86300c8904964352035f834a624ee1c769032084b84018337238f80ea21ee40a991f17469387c510a621e7a0a5024ee14743cea0cf88a6b0a9910e51c770cdb4f4586a486338644883605e986e3819a519761e7a3cd21e7a3e2010060d08323a3e002f5e08c888ca445b1842874f8341c33e456ec647413684f7c182450dc12591b8e95ba469382368d13c2f5d1c3c074030bf099a35b708b730850534022e0153135b01192194c08df397f1ef00d490d1a0cf90dfe438121ba41bbc0e7707531eec86938371c197419a61a541a8632a819ba3dc004440eaf027e83dc6859402801ecf852d067c8280072853a88798e093c1ece454b040191d3e8751437481bb01bee0dd70f69210050884087b082d1df945e5827e83c5272860a001ec7079ba13f0088872860ea218a521711eb4022207b083d4609fa3d0f05c607a7278bc3c5a092646fd21bb01c7c054c452b83ce913f41d0542ca1e298ea501110f55c1ba11bae86e90376038ec2170895b0a991ea54f53827e8ea24381c2574165013f478a63d2a1ea242ca1dfe84fd07a3c0a9889570495a37dd1bf486e9037601be41d3e0e7a0f33890f871da38f90dd206ec0374037e8efcc336d14bc079e4f34a349c1b7e0dc709418c8e8495237dd0df88dfa4374837580dd80e9f03aa038f81cf41e784f3383d393cb21e7a0cdc854c452f029a80cf8879e42eb079a51a4e0dbf06e38323d0cd48630064f0d0686bf032ec28a419b912b60a5b0caa8bcf8dd6879341e749e530495237dd0dd20dfe0252a2578dcec32fc37128dc74693835f80a62145211ee1bc30252a37f90dd20df73a0f04014f20223dc3a941bc30252a37f90e0086e90376037dc1bae102e1257066e4495237dd1bf486e90376037f81c1c0e9f071f012950a68054c4296019f10bc0045c09730a5e0dde879e846b823981e748a3639811de24ef4077f9172c1ccd03d2216581e9688bb023221bd11bd486f64374837581bb606e806ff038380e220e2a07238396c1cfc0e9f07558381c1cae0e3f073d87814094a9bad045382eac398662ae12bc053405df86e75329a9b444229116c8efe07578efa41278344c19400200a24a912569d4a023904168200a438d0dd80dd706fd024a912569d4a020b211d01e748a363ac30b770ef287578e9d41278344c19403ba7066e4eb4a12783b9c8b770d130774d1bee8dfa437481bb01d3e0e3e085c24018ee5410051254892b42390744020b473343b6c0f3a451b1dbb84ad8175886ac10050cdc85c60d488105908e4092b4d5f237dd20c885d6037482eecccc432980cd486e44695035e8af94239814ae1bad0ebe0763911ee1d9302a6238ed0e3c8e3e4374837580dd806e80388838a81c0e0e2703910395c1bf4092b42e302e580b920f4e4dd503239191e863803180319c1e968bab39770a5e03cf26a15144e85c639d9066e4eb3224990dd80df7437e21c101c7c07510374837580a988e2e0535019f1140c05d60c5c04ae85eba7540124c8df7437e21ba41bac06f10717039f80e320a06050d214390c1c060142b60137008bc219e3abc754e1bd6070032fd040146eb837e8082c8474124d10e34376037e8e83c40191d3e8ea64374837781bee07020252a257837a68b77380f1d2a0e9d0753cea2c241cea3c751021c686ec06fd024a90f3c8907028c83d3911ee6f063a8485c60ddd0f4e8200a438d0dd80dd706fd0105912568474373b040145eba2ddc21c686ec06eb837e81c9c07400495224ad3a200416442302dfc35781e9212bc04a546ff237fd0e008701438121ba41bac06ec06ed837781bee0725073b83a9c0df40e2b06eb81d001c4c0ea60e85a2ddc12549d0f44839c058200a105916fe1ab90f491cf8079d228d83a0a092b446b9cc0866da17181e9c8ca60dd5019a9191c8dc74693835f81a1e0684028a079e8dd6873a40802892a4495a23dc08e8079e420b214c0120e0a2747a7235f922786e26080285c607a726ea8191c8c8f431c0319c1e969c57027307369081c047435350bbe1a350401420b2117817ae866e427d213e50a820a6a026e019f10c028baa31631006474fa1d451d4c86e90376037780de80dd703811ca6846b823981e748ca60335228590dc88d2a1af504014e58812b9124c88aa04558105909cc0431042f09ef8200a2f5d12ac047202c2a10590abc8c1e022f0279809cc13ea080284644465222d808b862ea1e6e9c5b42ca0721d200c8e9f43a8a1ba40dd806f406fb8375c391c8b9603d2216581e968464445b984a8495224ad08028464446522178107e105a38e0895e0299071c4344c16f6469381af038ee04a54871a37f90dd806e906fd01bd0e1e4650511ae08e6079d228d8194c285a2dee70c238d89c304693835ace2c4125938bc093b42530438d0dd80dfa0495223dc38b08d6e434b01b0020fc1e7a0d4a8d2a035b1c588e0807084388c71560c78421e14ac099a204d04964e2801295094c107512770dfe438021ba40dd806f406fb8375ce2441150465470f114be1e7a0a641c2f0252a37f90e0086e9037601bd01bee0dd70200a2cdc119484644457022dc09e8841646b5a20fc1a4e092b46e39c248b7b2349c1b8e0b370e120689832829c16425601bd930b217aa16ee05c60dda8f4e880323a7d0ea28ea6437481bb01bbc06f406eb81c08094a8401459b81191119488b70228041684af0127837fc8b770e01a40191d3e86e906fb824a9120c0b7a1e9d0b7f0f4908ba05df82cdc08c8997b0bd31bd30dcea6fd4191c8dbf469381a781ad60a662b8704014337218e011740bbf059b81191311006f446f5a1bd90dd206ec06ed8391c0e520e5b074f83aac1bf40e7b02c922c99378e85e842bd21718172c0baa033e229ac22fc1b4442070ada880323a7d0ea286e90376037dc1bae1bca0de39b9d82e302e5817966e9e0802892a4495a1208817424181e9c879e4dc4a32fc227628ae37128cbf0d0e8dc78ddc26eb4dd543239375a1bb40dc4879e866da371d1a4e0d7e03cf232fc1a1e14520a321e7a194c0a4f0a1506e1434b032e8ca14346c0d200544054701524152c0d1f05e501790dc3c30984d7c1001092c8bd64262026380ee80f3f079d228d8194c066a46e3a1b911a4e0d2a0352035e812768470142d0ca60cd50519065f86698200a19b936ae1b60441706de40cf88e9f437481bd01bee04644465225acd5342f5d0cdc8c5b03170317818be0edb03c483d5c0fc80feb43f62188813f41b6303f8a62900f70845c0232213e9215e1bd208a405844a5288ca85eba6d710bfc0bfe368b066e433e23a7d0dd206f421cf0bd7433722ffc0c00064c0327033bc0ee0078c03d703ed80fcc05f805fb83fb91fb686220d9e022e808028464437a21ba40dd00e0e020b2120825cc1005081c082e04fd01900361e1b2803dd262901fcc8452046521bd10dd20e47072d83a3815b40c7f045d0b268200a190008b80464437a237a91bd686e906eb01bb01c8e0729072d8395c0e8a0e1e074382b6818dc062904e5216410840084702c2857a824b21900357e8451037a237a91bd686e906eb01bb01c1c0711071381c641c3c0e87031486ba108b804b9448f03e690a1c0519065f83e190cd28ca606e3a1b911a4e0d2a0352035e81276852802380285d0992272a139c099b13bf0cb6216b10e34376037e81254896e025b017a50a98873e46ef072088a90272935a013c21c7e8ddb0ded0926425b054c865f85b285eba2bbd359c06080c03096e0bd30bd74575230bc577c2de83f4c4e5c8c8c1ba11bae86e90376037dc1cee07000495a68782f5426e8270c1144465424ad21ee42e215de8aea4617985d8200a2e581256892a42f4a2118121e8b6b15d5066e46ff237fd0dd20dd6071d839dc0e38054c42f4a1a3029b420fc4934114008e408ca4ca0a1bd11bd685c6037481bb00df20dfa0487892683742375d0dd206ec037a01c00119488a6094b066e46eba57e10dd80bbb038001d44217098a5094b196408010400421c1a2e8200a6898082c84740cfca24ad1bee86fc4374837581bfc0e2e038c81d20094a8a060287217500bac0a1a42690659824b2336d0a420d1e0a8108ff065f8246d30cc19a6175643961bee8dfa437f21ba40dd80dde073f03a7c1cf40e9e33d5072547272393d0dd206ec06ed839f81d3e0e7a03a719ea847d014c0513c10011a4c081b44d5011f8d064386d1c3c8e1f437481bb01bb60e9f073d042e10e9c68720b8015c617ac8610135f069446950d5b8693234bd1a4e069806df836e80d1c43a6227c26fe17ae86ee4d0da37780c4c0c4703a08601821b081b8427081b82002206d10ec8d264693869a8352093b83742375d0dd206ec06fb81c002170892b425604a5889d05148ca985e983742375d2bf086e9037601d300ea2195321710400423f023e8103690824693225dccf5c1ae41afc0501144f09aa1037056915dd09fe1ecd040046db21b711b748d2a069701a601afe0d7706978206d0a02047e144f10b842f521bb01cee873c471781ba41bac0a0606ff0381c317004a5423b04ae8693961985eba17280bd485e94ca9a311c0c4c18061236848e447d9983831905f6824b21b691b6e8d27034b01a800d4c67160d300dba0bed10740db508de0555998685eb266c80d1c0ae745732323d180e66ce0a988e3b471fa1ba41bb618bd037b08ca849da46f011f6246e0d60998412370ac7103704004573a2b99336e8aab056390528603818482fb42f5915ce8ae6455502b182fb42f590c420c3f0bed040145eba263c099013860d1c663e177412162b761a920dd81d020cdc86e846eba1ba40dd80ea703a896d8859f8b6f85dd0bcf85dd0b6f823e091b869501b800d1c323e0dd81d461d3e19f2172e05ca1e550bbe0bd10751033e239e8bf8c35ac8144349c6e74165818ce0aa72b9104e443748e1b837481bd01c36660608f8206e15ce9171091d0d2e1a8d08fe046f1082823221391115c6512094a845c08c9062909c918590ded08ca4a528b06846d848c84538b06832002bd818ce0c6f09930341923b415cc464f046f011f6066a46e3a25a91a4e353e207a8aea43760e4e8437021a82d509397103708bb08c90e3b471fa1c810dd20ddb06ef037f80dec073e207118411ecf0bbb0cf910fe0bd3066e466d219b119fe068a0cf904aa1277066e4232212e50dec85e006ed819f11c7e052c0a9909a72051069606e506698495a43dc81ec1f24c9e437783a0c349c6b3c100517ae8f9a03e203e5c1eec8a3b0280063e9116e0464437a237a91bd686f64374837580dd80ddb0378837f81c5c0729072d839f81d3e0e07038c81d201bf40e1e073d82818200c190d421881208086419054270a1391094a88a704cf815e80c0286160b23092644730129527cc8bbf02a0845dc202e409a08028431048f0120809c284a544cf8295c3156850e42eb06598200a19b931b6849e045d02efc31100464420b21bd11bd6847404cf01ba40dd81026470b8391c1cb60e9f0755837e81c3c0a8e02a0814b0124c84e148a9019f122b426ea080298cc046521bd11bd686e9037601ba00df20dfe06fd01059121e04a5423909268200a62f50dd20df70c6082499121e86fa46eb01ba81bfe62ea0802883f04730622020b410050dd00dfe020b21140252c10050dd40719020b21080107e286a116e1192195e06341a0d07000384043a8252c1400232419b9095c85e8452d90e4826902aec2124175833e4319c0b2c0aa70647a58610dc28ac7034b01b242b84303d1b768d2a28e7179217ad04014234811a8124e850006fd21bb01bd6232a175642e2158e15ca0f920f97075f83e68c41c147885541ba11bae86e9037601bd080d41f181dec050007c7a61ed0f9085c60f2304440f2304014c3a211000888041643cb22ee8afc419b92b36984a05d5067c8832092a85eb2336d18ac0c570c8906510b4d0c8f4370a1a581b9445ba0dcc86981a8f07400c03065204cb15da8567860188768c8f84e524548189e1806171e0ab615d510561b8f0ddb1cf7072515d50fff0370a37190d2c0698036481b44c25c2eac89ac2ee80b880ace0ae6903d82b90b2e8200a3a7d0ea286e9037601bd01bae08ca4229041682002125917ac97e5425d014e414ee17ef0c17220580892044a076d060c90bd8493e2b7c8d2706e395c08312860188de21a910d4a86a64693834a80d2c0d8f06cf836fc1b8e06ce06db819a50cd49223020022f5919b68fff0aa4231581a0e065c031e041650d0a0cba02fb216501f7e8a9b02a702a781f3c07e107e321f900fcc057207dd217100cdc8fff063382cb90fbc858a445701400088c0464437a21bd90dd20ddb074f839ec200c067c45d505ea85df05e983748e9f820022f59098a04c603ad0203c27c291bc463d0424c352c100117ac97de42020203c17bc05f22ea10bd6466da5edc2f8617ca0bd8a315c18b40bda05ef819112ee48dbf4370a349c0d2c06a2048da123908d85d9a080088060203058582ea08c7608a411b682002125917ac8cdb462b05ec50892044a0403010182c2c13c32ea1040045eb22a6c080a040802f896d28200247081236848e4bd1a11b02c2c1772463b04e5c10368856042b81970acfc5df12f1c154842002125917ac8a6e0a3784c982584093b4afd812c4103684e8020e057c40c7805f64322256ec36d418c809d4049645eb25ded1a4e06a406b581b681b9c093b42fb241e40a6404b104b3027b90c281a222ef45daa0d8446aa17ac977146938371c0cd48c06046f046d82ebe5aa2092c8bd6435205d99127685ec0258924f824b251bc127684b1242304964352035ac0db4093b483c814c89844100119b6880f02040337c08008bd642fb247081b6c891b469502158085206b62051040045eb23ffc2e568a9b0b9f05aa1098a04c6075b83bac0f4007a803d523d5c0f5c17144b8c9736820022f5908140eda02fb247080db495a3091d040045eb23ffc2d5084c5026303bac0f5007aa43d705c6cb8a4100117ac8fff0b6921314098c075a075b83bac0f4007a803d523d5c0f5c17144b8c829982d2a1502092c8a6e04a7812392dee1a82092c970603352371d0dcc8d27034c01a901ad60d47049da246d0a6404b109e90496464f05bf0091c86a0469381a901ad6093b429916f5846b85b5d149c0a6e0b7a2349c1ad6063c13d50dbf024b219b91a0e063c0322227a90c600c67035b23d2d1a5414c20352841a41276895e0252a2eac114e04ae470321c190dd20dde074f83aa8200c0d060cf90a66031e0150113d4920c0d850400424b25b2d102c0449022503b68927c1001092c8bd64b54215382d3c857246c7a1b250d948d96469381a581a5c06980352035681ad60d870370835181b9606b1048da12390cd288db049da14c809620540431e048950c8889d6137f040045eb2336d10368d2648c8a349c18ac0c5706df8644820022f590a9c0a9e0b1ea5a4114cc16950295054086c3a1a580d444656127685320a810a66031e0125919b69668469381a801abc06c206cf836fc1b8e091b42a0219110cd28685065d832e818ce09d60275026fc2ce886960353035b82c9224ee092c8fff069f81ab8090284d80258827a90d708b2e434c036782c5412590d480d5a06b5824ed2cae1548432224af90dc284b1047d01a58205084f6426c2357cb12c12592c92054046c3a1a580d440d5f06e50246d0cd284b10912a13d909d226fe092c8fff0275013d9096208af048da1a890d2c06d006338b2e88bd8dca8b12041d0092c86a406ad035ac12768532031e041650dc286e2434b034b80d440d5f06e501b101236866942a0212c4244a84f6427409bf824b2299820b286e1437121a581a5c06a2036201239129e15020d4046560800907610370bd642f602f6817b605ee05ef056d0236a1191048da12392bfc8400424b210182bf6894f0b00019a91b94869606c391ac85eb23018aa441001092c9251103704004203011f0ae641ba11bae86e90376039dc0ea2417a149e14262bc695dd0334a18f00c888dbf4370a349c0d2c0d5a06b58357c137e48960ad02baa0800866a4aed21b99106e06982b8d0dca434b01b84911c19a9181e86e446950dbb87ff82cdc166c3f5a1ffe0ecb42cf0ed78232253ac72dc41b02f4456205bb4125923b424ee0b2c06310573a43b0647c351c247434a86cd42b5c5bb413d113d48c7a08b1063c08db122286b581b6820f213da1a4e36fe1b8e86e6469381a600d480d472b530400424b2205c08cc08ce03c403c5c9bfc349c0d4846f2237211bf08de048e85eb21814180e066a48a38c8f86938371c168e19aa2b0656060cd28c2b46e3a349c6df41005217086ec06eb8105908a408ca437a21bd90dd20ddb074f839ec85b41ba91bac1bea0dd8415608c888ca445d121483760e6b845b841686eb84168555881b83288c0f83380cdb884f0deb820022f591ffe143d454d81538153e0beb076301d901df60efe07cf01f841f8c87e403f301014081005ee02f883d99130c15094a9d054f82a908c660aad2349c0d840d8f036a036bc0ae48a6602a0225dc122c53760d3c06a406ad035ac23780a6602a02361d0d888696069701b241b9406e202b9219a523fe0439244d0a66031e019111b7e86e24693834b80d4806c408de0540824b213a828de052a1277095e04bb014c82a3e84ea031e019111b7e86e1469381a581ab40d6b0364837280ae48669421c832e8244a8fbf44570140017744fce095c8dea46eb0e0782a021b091b0e86c4469381a581a5c0d5a06b581b241b9406e202b9219a50872050008c1a18c0297088a70912a53b8252c1259291486300a5622578125c09760299053c40a8086c246c3a349c0d2c0d5a06b581b241b94057242b8219a508720641065d909a866da293819f653aa115c0dfe423221ba437a4341c0c7814dc446b853911a545382092c86a1035b04c2024643ffc1b5406d802e90b4a83372293c1ef494c80252a37f90e0494c24374837780e6c0e770753040180cf88baa032c017a10bd48bba0b9d08a705d5812b90b0a870546ed8e5a8337237f90e0486e906ef03a9c1d4c1006033e22ea8683423290de88dea4374837581bfc0e570252a2eac2c2c32ec0cd2913b213304964a4c234a80d4a11bc049da14a8a52442fc6f5429980c780540436121b111a4e0d2e034f035ac0dc404f648ff8458869f0356c0d6c06c80370015c90ae091ff021c8190408b013d0427b2297c26c4521914ee09770a2791bc824b2515514dc146f0a39224b8092c94734695034ec0d5806b4044f82769149e04cc4908a10e409624afa0dc0460e092c946c44a7893b83522349c1b7e460e28b88d2a069f01a841ab606b6037001b90091c848c48ff819a508720458027a2289826c412590d4a0daa049da12a45a541911228e19aa14cc05404362234b80dc4460e11f424ee0d488d27069d0359c113e276e080293e6437481bd0119484644229022e8116e04a5420b21c010dd8375e08008bd647ff84f31098a04c603ad03adc0ee80eeb079ba1e800f5007aa47ab83d6c0f5c080f02f90261827b206694335218f02840064446dfa349c1ad6421e092c8cdb47ff833e814cc0cba0342827a91e9c8d6b435b235b91ade8d27069501a581a5c06a003610363c0da80daf06df81a941b4c0d8e0354847fc191c91bc059f015980a80850005dd014a8127685d204af04fa1168e05724245025a9115c0464437a21bd90dd20ddb06ff03a7c1cf604a5480302eac2f44123915be2d2a1bfc0e0e0252a2efc117412e60a72097608de21a951a540d3e035b01160816c371d1b948d27034b01a781ad606e108ff818f0092c89eb44f52259c22c41001092c932109dea112408940eba476f8495d18ec11b646e3a349c1ad60a6609ed0400424b22f591ffe138e443584e58260e939708ca21198119c0468024d03bb923840c760246214e4236c8dc746e52349c0d2c069e06b5836ac0db20dce0370847fc191c8458056f027b90c2805b202ee068888dc0d2685eb2336d0c920f170335246511b8e8d271a4d0bd6466da4dd4270c1307432483c5c26fc19aa0800849645eb217c026f0846607772470848d4371d0dcc8d27034c01a901a8e4dda237211bf08de091b82002125917ac88ce09ab04c1d26c68d2703500363c1b8e066943352309c2372057248de02d1c247434980d480dce08de04ce0237e048e424b2236c127684b204b3019703444100117ac8cdb4324817c00f72866a46e3a37291b9686e6469381a581a5c0698069301a900d8c06e103650351c237811ff02472236c20cc88fb023e015988e0c12c82a041001092c8bd64309018440cd28dcb4373234b80d3006ca06a3815c9091c841c046d8206d08f824ee264806390c8906e1434b037288db4125917ac8cdb462b0315c18b40eda03c403dbd0c888dbf4370a349c0d2c0d260352035ac0d44119408de0246d091c88db049da12c8096213da24ae0eba0777049a925aa066a46e3a37291b9686e6469381a581a5c0698069301a900d8c0d87037081b281a8e119408de0246d091c92e002002125917ac864446472301c16560572442b81599103688fb0236093b82002125919b68c77068781501129e093b423e0206d08384a0a08008bd6466da30180c0a0606096104650257c92c0040da215c0ae486c9436521a581a5c06e106e592aa866da4ab46934100108044ac619b692b2469381a902378091b43512351d0d2c0698037081b9895544ab066dc336d2528129e0954a349c1b7e0dc709418644824b21a900d8c11bc049da12c811f6054046c3a1a580d92473219b689770236012390d44869606c381b840a808d0f0c890496453b84a2d129e04a80247220ed0d428d2a0d330cdb493b81911191e8b2b09412349c1b8e06840cd30496466da1a900d8c093b447d81a100acc066942b9245c06e5c10011b7e86e04370a349c1a540696035901ad00d4409cb0247220d84ed41001092c8bd642fb21b691b6e8dba469381a580d3006a00353034bc23781194048da123911b611c4127711da08e104644080084964926a112408940a66031e122282002125917ac91fd423302338100e080e0497812681234848c421c814e414ee1233469381b680bec863c091a21b850d2c0dca0905866a8319064485eb236fc1b8e11ff0334a19a9244605f646db234a81a7c0d5b035b01160204e8cbb09b1118717ad0bd6427b235ad0d6c8d270695036fc1b8e0db60322219a9180c17da16362c1a0de8232a114e12960c780cba0d110a66031e0191109ec8dbf46938d6b85eb21b680bec8c060303018f00c8886e04695034ec0d68089f09dd0c7a05958c8e82002125917ac91bc08ca0246d091c91c6469381b180db405f648f5237291b96869606970361c0d94474a08008bd64334a19a9180c0605031e032e80c8886e1434b01b2415ce857245958215c2b342f590d4886a6469381a581b7e0dc706db918988d6024ed11f6047c040da107015ce857245958566869381b680ca217da080091a9423e0237840dc46fc8dac206d083815ca1a8e8698037311b6824b225dc12ec24ee0d488d2706e381970334c2f590d40914a45eb2351d230c8698060301b9833541259129e0a660a81040045eb21a801b1e0dc70334a19a92332869606c7036dc0bec86050573a15c9165645e6092c86a6049da25dc11b6123a0800886b0437881b85eb234991a5e8d27034c036fc1b8e0dba0335217d9180c460e0d4486960370818f032241a586dbc15010d4486961b0f0bd74846231ec8a2c1a580dc2416610ae0b5e0acd0bd742b60219d186c2c9a17ae860c22db0d46469706ca82fb219443354306c68342f5d0a989166431f02c99187427da08028bd743372180522b4067c48a722968157604e6020b210c44f7c100518fc0b26468d210c816dc2b6a18d404d109e30bd744e521860270c236c49dc19b9175406810b0b05190f2305f6469386da8322243986e5419782fb430dc68d42aa82fb4329811be2d3a1a54361a0f228cbf0f2d0d2e0d6111390dc90d271b8f0dc746938d7e86950daa86358d0682ac82b3c57541bd921a88ddb05d5039ec2f54100522388bab085c217a90dd8073c473da375c1bf40dd606ed8381c0dec04ae42390105910ee0462442f092a8200a444d10ee087f020b2375d21ec06ec038004a58883841900bd2892a473ba39ed0dd20ddb06ff01bd8094a896b08c5066e487e012951bfc87024374837781cee0ea602f522ea8872425bc12dc04624495237ad0dd837ea0cdc86e846eba1ba40dd80e7703a8842ec85c4216823242b990dc286960d930bbf097305f643188c8f845d0464834b06e1882984a585df067c833721c001c7c0e7a03a8842e1094a85e9425c017800a9886820cf906ec071f054c8864054c833721bd10dec86e906ed837f81d3e0e7b0252a19f10bc017a60dd837ae14d419f208028bd742a8015481f7c8bab02f5242505834375872bc1a3033e41bb071f41bb073d417a5175405e00cf90e7a03a8840182f542f5d0e800e9b0300a335d185c336a0dd238aa12de12961bd60700080c08c78200a2f5d131e075c03bb01e880f520f1e428001110207a84e143760e1e8200210b010ae289e09b027aa14be05181455043c0220041682aa057e883e0e57869501ad84f5419b91bfc0e0e074f908683748e7785df031ec59342f5d0c100c1719b50a6613d504a5433e2241814d612e608009005092d105d0cd90af70af10a5f028c8a2786eb073c86eb07198374041685eb2336d18ae41ca20e8349a0d488d2706df9059863b05f6824b23ebc49dc12591ffe0fab12770bbf094b0bbf05d584a5825f01300252c37f8252c125920b4336e1bee8dfa437481bb01d3e0e7a080305e985eba31380c4818060ce224ee0d1c063c191d08ea082d0d271b570deb081888ca83748dfe840da36e90d3034be1a4e0dc70cd3040145eba26dc0c300416421109ca825605ea831284e4837481bb00dd00dfa020b2241c49542cdc81dc1bb00ea2100606f581c001cf408ca4232217a50bd4896f04ad04a5837486e88453901b851b831184dfc11d020b413f027a427e8149e09d744e5a29980c7827ba17ae8e1e071781c680e8004e144e5218600c02860905030a1b86f581c0008c888ba094b040145eba2678133e0601473f21d010e8286e90376037780de80700037701191094a845a082d10040cdd100210370d1f0348067c8695a1a580d4c24ee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19992 24087 == pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19992 24087 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 121, 127, 145, 155, 169, 182, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b63 b72 b77 b84 b91 b96 b103
