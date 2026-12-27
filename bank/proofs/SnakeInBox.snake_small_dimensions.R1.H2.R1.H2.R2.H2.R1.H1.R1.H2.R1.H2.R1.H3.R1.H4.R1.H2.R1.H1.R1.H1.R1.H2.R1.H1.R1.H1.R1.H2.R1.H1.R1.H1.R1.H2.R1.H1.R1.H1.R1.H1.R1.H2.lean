import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 119690002524450360552145028))) (.fork (leaf 1171471) (.fork (leaf 43431850270727) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 97316511015049))) (.fork (leaf 97316510998665) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47832446984199)))))) (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 119307817394327) (.fork (leaf 119307280507017) (leaf 119307817394325)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 154))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 97318121824421) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213))) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375))) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322647)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 94300641405253634983526424))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 46734412128261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 118211393151111) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 119310502125705) (.fork (leaf 128107668906181) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 1679437) (leaf 42336231399437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330891))) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))))) (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192783))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))) (.fork (leaf 114912724066449) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 64327135158293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896928613806145684) (leaf 1761367))))) (.fork (.fork (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 52232641470487))) (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 122610110881943) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 69825498701855))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007398866557538582686) (leaf 1843297))) (.fork (leaf 53332690051153) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129856716849) (leaf 62129722695761)))) (.fork (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295481)))))) (.fork (.fork (.fork (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (leaf 141303956283625) (.fork (leaf 136905641238745) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 141304224768221) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4211007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4309317) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4211023))) (.fork (leaf 4342095) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4276581) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4505989))) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4456847))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4555191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4506085) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 15771762704) (leaf 9664618512))))) (.fork (.fork (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 136353267253326) (.fork (leaf 1925211) (leaf 1925339))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16643981427)))))) (.fork (.fork (.fork (.fork (leaf 16644989048) (leaf 37716295688)) (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38119047188)))) (.fork (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38924746820))) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 40401535092))) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 41478251061) (.fork (leaf 5128809) (leaf 42149421623))) (.fork (leaf 5145195) (.fork (leaf 5210681) (leaf 5210739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 5292669)) (.fork (leaf 5309055) (.fork (leaf 5374599) (leaf 5390985)))) (.fork (.fork (leaf 44834103871) (.fork (leaf 44968337983) (leaf 5554845))) (.fork (leaf 45639508545) (.fork (leaf 5571231) (leaf 5636775))))) (.fork (.fork (.fork (leaf 5653161) (.fork (leaf 5718705) (leaf 46981849669))) (.fork (leaf 5735091) (.fork (leaf 47653020231) (leaf 5817021)))) (.fork (.fork (leaf 47787254343) (.fork (leaf 5898951) (leaf 48458424905))) (.fork (leaf 5915337) (.fork (leaf 5980881) (leaf 5997267)))))) (.fork (.fork (.fork (.fork (leaf 6062811) (.fork (leaf 6079197) (leaf 6144741))) (.fork (leaf 6161127) (.fork (leaf 6226671) (leaf 51143107153)))) (.fork (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6308601))) (.fork (leaf 6324987) (.fork (leaf 6341373) (leaf 6390531))))) (.fork (.fork (.fork (leaf 6406917) (.fork (leaf 6423303) (leaf 53156618839))) (.fork (leaf 6488847) (.fork (leaf 53290852951) (leaf 6505233)))) (.fork (.fork (leaf 6570777) (.fork (leaf 6587163) (leaf 6513241))) (.fork (leaf 54633194075) (.fork (leaf 6669093) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98a9fd4c29b45f531e4b04a58274c2ba60a8b04c582f543c693da98ba8823442b820a8092d4c2e243b1139a9955885d2a53531e11051a4c6a63c9632b10ea54faa6158a1f489754c552c3cc626a985e9822aa75531c9905e087a6265531cb90fcc48aa613a61573041c4b2a618020bf10bf88e0a4499235290520872c41582158f05a78bc2466e21df50f8d8f4a613aa2d298b35854ea6a531ff10f36829ac2ad6176b0b35875ac3ed609070a4d8521c11f6161d17c48922475a20ae304618563a70530c010ff88253c47e215ce9fe4c30043fe21e6d0f718260c2b061d83042f8753c179e29c905f888fc42fe129c986008246c2a36171b0b35825ac3ed60a6b0f6d85c1c148208e30e588799416f124c98600879b44292091b0b35829ac16f60a410b0e8d7043b3a0b4f1e408247c15ea3f410f1585f4c3f9a1d4b05364852618020bf10bf88b12414821cb10ac782d3c66e23c4991688d70258931ff10ab585dac3ad61f6b0a4d823ec6b822f898be782d3c14e208b10ec44ae262c820a4099c4c30046a021ff09ec4cd4c46b812d8985f885c841236166b05754a62618021e6d14e0877442cd61feb05bd875ac2c3a1d1b059d8567417e21d210e6a492263dc63ad105718738c3a863f09859187c4a5e133cf119b88d6c43e36089b0b35825ac2a76093b0bca85b524a1308010b3687da42ed216ed05408b826399608330fe9498263ad614871d684a8263cda176b1af887dac11f6161c9a04c20042cda0a810f6987f4c13a608330519876cc39961da10b7687aa43d3123f185388f7c611621cb11c804d7c63dc60a6b0ab58dcc42cd61d6b05918241c290e1f130ea182b8a55e30beb15b08762245e3093d0b764f3c612360b1b0b8d859ac16d61f6b0f1d87c1c2e7617071d6885b5439c608a30bca4cdc63fe20bf10bf8829c43e621d8892b8c246c17e139718e4c85d6462e3375105d9485c63fe21ee30ed682d243b120bb10e96858942d8a15930fb24b1c63b661fb304e985f4c2e9614ab13d0481c63fe21ee30e78872c43e621eb90ec4858142b9217530b514b6c613a60c2a9ad8c55c43c9a0bf09cd8c77d453631e510ee84c6c63b3a161c90d8c79b43ffa161d0ade82dec2cd615fa9558c274c3c9532b184e985f4c2e961e2b18b04d2c669c20c0a9258c574c3ae538b18fb585daa516308690fd4882c62c3a17e905204bcc6148237318535855ac2cd61d6b04838521c7a633ad10e714b4c62ce61f589a98c2dec51c20bf09c98c77a417d20c010f3689f442e9a1f991c888587418d2085d0520829ac2ad6166b0eb58241c290e30319d6882b8a40630a410b88876225fa315d30f3987d624fa3174d1a884ef4610d2161c95e8c20042cda174b102885bb453423e9092e8c59f4110635e1061582ea413a620509768ceb443ec936d18ec48294455c13ad18f7182b4c39a61f129168c84043ef53cd18ae987caa59a3166b05f54d3462f5217589268cc38440a2275104e9859f41856088297a8ce78429b137518ae9879ca4ea3166d1aa885bb43ae615d30fa54f5463f5208691e284d5462cda30e110b085bb41002174b0fa58274c2ba6148b0499875cc4a2132518eb587dea44a31fcd05364f14614822c518b0e8d1462ed61f6b047d4e1462cd60b7a9428c24943b1130518ff582f4240a308010b3687b4c2e960a8110c885bb42cfa08831af0858ac153a0bd30e45831542f821e5490c8c23a461c13e918b368c38439fa1f5d0f81831542c56229185e98722a792316ed1648c274c2e95349184b182ee43e5615d305794c2462cda16730f398274c2ba6174b051585bb43e060b5d18704f4463da609d305194d4464ec23c109288cfb843bb13911860087fc416f61f7b047d859ac3ad61f6b05f58246c2936176b1df04f04618021ff10b2d8256c2ab6166b0eb582dac14d61f1b0ff582c6c77c30a4105f885fc4118226e09ef0c596c2f312de18b358596a6bc31f5904418e7863ce615d305154c7862be609d30e794fb863b220c210ae0859524dc31f3112504eb8629ba161c9570c7fc43e3608db0ec482494187134e184e9857ca49c317f11c70c2dec51c3166b048d4c38639fa1f0305ec830ac13a6157293b0c596c7c822b618b3587c6a66c30b7b0fbd859ac3ad6091b0a4d8e58617e2296186388762262c32ea10b36485863a721efd05ec4b98618020beb0ff58f8042cd61d6b053582dec3a36095b1ad082fc42fe230618bcc873042a420a4097d0c9c8478420a4093d0c59b412c61e63062187f0c2dd93da19f00872a42eb135a18f3685af4297a161c94d0c7d042e82175890d0c57d476013ea18b3e85bb25d431f030441853f414fa16ec9550c5cb43f9a17ac9150c59ac14d53ca18b36820f42c7a16ec9250c76242d9216d09450c53ac3d8130a18b7182b342d9a086c9790c79b43b3a16689390c3004624217f10e8d82c6c3ad60b6b0ff585cec17a214c104ea4c486180208c105608b88617a23dc104ea498863fe20bd10ee8822443f221d889e10c30044f820bf10e8d82c6c3ad60b6b0ff585cec3ba209210f6a49f0618021e210e908cf063ba21ed51ee0c7fac5b831d6b059d4d7063cda1cbd0f9e8587253830c0105f58246c3ba21e2105f84db0614d6156b0b35875ac17d6091b0a4d8b30617e217f11260c7fc417a21dd10aa485b243b113f41857a855f41105374185fa8585413a93b418600879b46082166b053587c6c16f60a411f2087e6462830abd045e858727c830c010ff88256c2ab61d6b05b587fac16360bf10bf88788418e216d10aa48762260830c01048d8596c17e21f990ecc822f42a420a410f36829ac2ed6166b0fb58596c11f61f99055e858727d030c01053582d6c11b60a41062c87fa410a20c389e40c7c44396217f10f368246c2a36166b04b582dec29d6161d048a87b0276030c010ff88774417a20c510b288d4063e2208911c80c29043b12156b1080c75ac29353e018f3682fac3fd6166b0eb582dec12b61f990ecc85b742d7a161c9200c30043fe217e10ff085b442f0d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c551b9a875943fae0c0113328203c397208b90bb382a3c7ed21e4b0ea58274c2fa61ed30ba582ccc3c5633e90fee8f2842f3e174d18ea87854436a2ab5048d486d617e217f106008fd543d6a08bb155ac59ac14d61cbb05208200413820a810f2085d44152223a4905ac790415013f358b76871f43fc537358feb8f5542ece34351b1a8203c77aa1ed30ee987f4c13a60bd30419830ac2d561ccb17624d8d67ed21e4b0ea58274c2fa6174b0e55878ac47a934358ff8876b43f920c290ec487c6c2cd608bb0f3d874b43d693bd584008228415420a8091eaceba43fba3ca10bcf85d346daa1e1518eac5ad413aa14bb176ac25ac3a7536d586008af9417e217f11faa87ad4117614bb0b35825ac14d61d3b0520874843da93f55860087fc4602a0b490b35829ac3e36235594b0829027aab0b510b1482f442fd625d904b58270429761eb50be6829b46b8a154b0bd082f4c2c6522559bf487b4a78ab0a150b5a822ec2976166b04b5829ac3e36151b0e9d87f5c3fe21d4d0e6a8b654472b1fc90614876225b2b0c0105f885fc43a420ab105204c6562a0a3e9490cacf28475d13e958feb8ba562dc617850ec282114101e094f0bcf874f4148609630b95822ac13a60bd30e558552c2c560a6d063687c0c562b082d198ac794c3fc52315860087fc43b5a23650b5a87ad43c2a0a1505c4874b43cf6097b0b35825ac14d61f1b0bf5829043b1232650bb388b943f221ed0980ac7fc43b5a091b0f3d874b418520b490bf84af961802091b058d859ac16d60a6b0aad85cec14821799059087b527dcb096b0a8d4bb9612ba1e5d0ec649b963c9609d30ba58d1a46d4922e58ed6828a472721d2d0f8d859ac3cf528e58ba6858a441cb3c21100c4fd963c961d4b1bb2c274c2fa6174b0e55878ac75d12365845d852ec2cd6096b0f8d85fac64ca17671c9c82f443972080f1332cd7147ed13a65845885fc254cb16c905f84c9965b8a226585998f1962fa620a49632c28542a9a09d49232c78543f521eb10f604c19618021f990bcc87ea43bd20a4093d2c7f7475d13ba58548878e4151e23a58f4889414163d2da5850882a026b4b1f21169c85d9c2f923f2498d2c30043ec21e6105204ba96185a1e489b52c59b42a961d4b05e985f4c2f661e2b0b4c87a6411061f0305ae822742dd920a58ea58fda27e4b0c010ed68cf144c4a080f04b08238414820a6b0b35857ac11761e7b1b1285ad43d6a0a1505c4874b26c4b0b890e484989668d2242504e9872ac75d23c258495820cc2e662dc49212c59b42a661db306158234411061f030b3e82d642dda0b5d054c4cf162e9623c584e9854cc5b8b161104684d7163c961d4b04e985f4c2e961cab0f158bb1668d23ae89b62c53d439ea0af50b7a87bd4163e0a1f0af785d9c610a3939169c88312618b17cd0fd648316527209650a5c872e4151e080f05e488d12668b167d0e6c48d1618021ff1162289764428a39050b208d1e4148121458f018d2e468d216a90ba58274c2ce62c791122c3044118a1cd89622c7fc418a21e950bba872ec2d76166b0eb582fac1236153b0f7587b4411221d8910c28521466f21fd70bcf87f742e9a1ed490c2cea143fba1d3d0f6a8de642f3d3a8592fc85aa43fae0c710b9082fc412d2174d0e4c8b1c42f3d3085860087c6c1136149b0b35825ac3ad608bb055d855ac4db22d058520831444a0b1e950bba4e41666f225f912ec8d4e478093e058a6287f8a5c0b091b0b6d8301c2fe21f790ba6875343d853c05860087fc43b5a1ed10f888224467120a410535879ac2cd6096b048d822ec3cf60abb0fba8b6e42ee935f98f1687f8a4bf308010b718270418a21e95054085dd43da61dd30e5d8274c17a6166b0b398302c185616ab05f587b44182208c50ad287f143fc6097d1dbcc2c0c13b214d899bcc7c14160a14850feb8573c2f3e174d1d3c831443d2a1e710bba82fc451c21cba9d3cc30045952091b18ec8546a78f31f11163ccd4e43da134798ed6829ac3cd6166b04b58246c11761e7b055d8d4e43eea17750f688224467122db984e487f5c17e21d4d04aa874b4396921b98b3687b4c3fa609d30419876cc39961e990b4c87aa416d216ec9a5cc7f7414061e030a6f8237c3bfe16ff047f82dfc12fe0a7f0a3f87efc55b22939169cc73843fad35398ff8859444b513939961c87fc252731ff1121c831443d2a17750e5d82aec2cd6096b05f58226c76022c398414828a43b112439860087fc44bb23b010414828a467121d890f8d8526c2cd61d6b045d855ac2d6a35d98f0a829024bb30c0105f585fac63b3166b04b5829ac29760a41136cc78543e2216b4956cc200418021d6504b2852e439720a8f0407874f468d2179f0ba587d2c11961ccb04e98574c17a608330ed98302c3ae6168b0fe982f2417aa0a810baf827043ad21dbf0f5f82afc117e173f13cc8290416c21e150f8885ad42976096b0e9d827546f33174d0feb49e6614d61e6b0ab5859ac12d61d6b048d822ec14b60abb0a4d8586412be153f0f1f828fc107e0bdf1a4c82b4439a216b50eaa85dd2693337191c8c87c14160a1fd70ba682fc4705217f09b8cc20043fe215c1041c87f5c2b8a174d05f88573c4a330a7112d44e46618be14990b6f87b7c13be15df0eef87f7c187e163f049f82cfc2abe0a590b2c8569414be1ed90a688597a40330c011b6089c84148137e984e9883a24fd31ca1058a8595257d322910b2a4cfa611061f030b3e825f473d135e98f28878e24bd3082d0f494e7a62cda16e30e7e85bf47dd316ed0ff18dba611960bd30b554eba62cda16e3044187c0c2cfa097d1a74c5bb411fa1fe29c74c58ac17a617b29874c268411a120e98f258fda6185a0a6c97b4c2d1415522b690ad24eda6179215a495b4c302c2c1609d305e985d2c2f6634690e4c4e5a612c629699354858aa62d315a50ae98282a7cd309d306054b9a668d22c910605499a63ce615d30e994a9a613a615d30439879cc10b217589a34c59b4147a22f09c34c7e64173208b9048c481a62ba6) (ReplayFast.packedGroup 6 0x322384418888e3c5617d30ea58fbb2684716430b764908e1002166d0a7282b94186920238b71829142c8a15a49be1cd57429c527c38ff28ef0e126a0b410e864cf0e100209e105f0878d25b871cb90b1489f44655139c38f3682dec2df6161d04ca85f725d871f6905b4830924d8709b905bc4eb0e3b4214989561c7b8c14d6156b0b35875ac120e14870f898eb44670530c38f918a822418737ed0b814fd0e1172344297a1c30042ec2166105204ed0e2a0e096b0f6d4cd0e2e5a2c4291a1c237411d214e906124d50e10021dc105e085f642df20c2490a1c7fa43ce23dbc9721c274c2f553643857e87f8a4c871ea105404e90e18021ff10b18878c43be20ae69621c7f3410d934438f7485e6248870b450fac4e10e3bba161c9421c744411b130438b3685bb42e7a174b04e98772a4f0714d30f894ee0e2b6e0ae10ad34ce0e16860ae291c1c721c3ed60a9a96c1c596c5f7a155a92c1c23243b1139838400859b43c96094b0ea58f97413a615d30be9852b43da61d8b0ba5872ac2f5614b30599878ac2e06091d1b7685bb468ba16911b9687974106a0a8104688754c12822eec9281c2bf429fa080311018792c129609d30ae985d2c3956098b0f088d6b24407166d17fe85bb43a3a151d16fe8274c3d160c2b0b168b1f25ffb174b04658274c17a616ab1c96881f247fb091f0e9e877da5bfb16e30e558efb43fc60a2d140e4c7f62e5a225c90fec2fd451c93efd9e508d1a42c1d36fd8600879b46e8209d50f6a858743c2a1d9505204d3f641da1750927ec79b43dc6153b0b9d859ac16d60b7b0f8382c1c2c3a2b7d8f898eb442a461ce29ebec30043cda1d950aee8bcc272fb1e2b0be98752c5779217d8f1e830f42dd92e7d9a348b82477a9267d84828caf42cb52a7d8b35827a47bc1227d857187d0c2c392c7d8b368c0f42e060c350a7e874742dd9207d8a99878442ea12fbd8b3582dac3e0e0b071e984aef618da14ad135e48ef62c861e929edec2fc4120a35bd995e8246a4b7b16e305458762c39561dd50ff182bf428e936bd9e5687c0a4d7b0c2b131e8274c579932bd8b358776a457b14ad0ff14f2f62dfa1fc50fec4d2f63fe20c1f0a9787622517b0bf505e84c2f6727221a0905ecf0f42e9a1f570f288775a4e7b166d0e3e8df741105333d8b71830ac4c7a09d30516894f639561fe29c9ec2f2418d9293d853e8e0f2627b09fd0ff1820ac2ba60aaa9b1ec5ae43b71263d8f1585f4c3a96323d85e4829b2447b1d1d04414f0f62dde1e510b874d0f63ec6243d9aae87c6a707b1e3d04414a0f62c5a0a6c981ec792c1856086d0eda85c0a6fbb151d0f4949f7613a61e4b06364af762cda1e4b04a58274c2ba6174b04c585bb414fa1e3498eec792c14d921dd8f1a881a412952edd85d782b842ccd26dd8535855ac2ed6166b0eb587dac120e1487047d8837271bb3ca10ba58aac414d920dd8f3687b8c6e623ad10b918748c15c6161d0ea187c4a7abb0a410634858726abb166b04834957662ba09d70a708799a62bb16e1057087a9a7cbb16e30f258752c13a617d30e55878ac4d59225d8b16821b278bb15d30fd58754a68bb166d0ec585d2c595a17b4982ec287c763a3f690400859b42dc61e4b04a58752c13a615d30be987b4c15161d8b0ba5872ac29660b330f15877542e06091d0b76830f412ba241d0bda85d9c295a16911b9687f8c579a0a81046885a4c12821e489d8ec59b43dfa14fd05da82a3c11720c6d0f258274c2e963ca10b7685e7c3c7a1f850af7890742ece16911a56825845c592c1d841687f8a683b0a930ff1490762bde0bf511e64a07610da1db50f1a87a2c13a622ac9bf6c21b43b6a0c349df6c5b8c39561fe30516821b43b6a0c3506248562c3d2631ed8be982eaa43db1e5d0ea94fbb62e5a086c9776c2c943c9136ed8b3685b8c123a1e7d0b7687f8c12ba14ad0e3a4d3b648da28ed113285d4251db1e111fb4883b62cda16e30f258252c2a961d4b04e98574c17a617d305458762c2e961cab0ad585f2c3c561dd51e508f2b429fa0afd040185cf43fc6151d15e6831243d25246d8400859b4187a1e3d0b7685d2c399609d30419854cc3fa617510fa8879045b5b14a105404d6b62cda16e30a7e82bf4100616ed0ff187474145a09349356c5c0c3cfa1fe29556c53143eb132ad8524829b2455b2bcd05364f2b6785a166c9656c25742dd934ad8400830043fe21ed305408590417123b2c9796c59c417e1372d840085a445b493b2d8520879ac2ad6096b0eb58536c293628511be64e4b62dc60afd05da87f8c3c5a086c9716c2a443d220a8f04f4858e42f322de1046d4f0b610ea170304ae824742dd9382d8b3685b8c3e0608830a7e82bf47e6937cd854887a443c720a8e95e6c5b8c395635f891e6cd69442ea0c1118e6854143fae0bc9174a4c7363fae0bc904008fda43c96094b0ea58274c2ba617d30f6982a2c3b16174b0e5587e2c16661e2b0eea88d342c821f11054085d9c71ea08d091a6c30043fe22e8d0520829ac3cd6156b0b35825ac3ad6091b0a9d824ec1576149b1626825243f921d889626c7fc42cda268d05f885fc42a6215490ec485b242ce209c90fba82c7c2f2a1cd50f6a877943fba08830f81830b429fa0b0d0b8e85bb25d1b350d154689a362e9a3d750bcf4aa3617120c010ff8890345a1a15150490874843d2a0bf1058f8246c2e5a166b0bda87c6c57ea1efd0ec482494151d2d0d93d287b526a1b1ff104a487e943aca16290fe485d9c3b121751044d825ac29b60abb1dd24883613a61d8a9e06c7fac17e21d6b0e8d4903618021ff10a9d85cec2cd60b6b053587c6c1636396105204afd618021ff10ed6829ac3e36159b0abd829043b121d210aca87a54135a15c89b7acef544deb1ed30ee987f4c13a60bd30419830ac2d561ccb1d744e3d62b821750947ac30043c2a08c11fbac27542fe237758b9d82dac16353b758ba28792256eb153b19bac8a84148123758b96831b27aeb1e4b0ea58274c2fa6174b0e55878ac4329217585e488c54632a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d3132dc5e2c185a090c952dc26cc2be60a4b0fe585be42b1a09fd061682c544c7a1ce9059e87c0a5f373e9b0bf882fc42a621e71053885ee47336154e96cdc2bcc2ba6094b1fb44e66e18023df10ff84c66e185a24ea90cdc2c5415013e9b8f368246c2e36166b0fb582dec3e0e17071d688738c49121f230b0e4e26e2c2a161c944dc20042fe20bf10a9885ec42a1a158d060a828043929331b8f368246c1636171b0b3582dac3ed60b7b0f8385cec2e0e1ed512448986e2d2a161c9d0dc30b414da094b0ae98742c3f16341b8486858343a620c14940dc7cc41481301b9d328762240370801061688dd43c96094b04e98574c3da60a4b0fc58f24c121a1d3105404e7ae79d61fcd04008fbb43c96094b04e98574c3da60a4b0fc58ff2a45d7382b0ea54f3ae3f9a157d05888fea249d730eb1c75c7e24425528eb8ae98fb2a61d734ab0ad2483ae3b121f1b0a4d82a6c2cd61d6b0fb58241c3ef61c871d6882b8c3e860b4319354a5ae3cda091b0b8d882cc2cd61f6b0fa182d0c16f6326b91c58587244d70b4b1235820cc121615a49235c792c2a961d4b04e982f4c2fa61fcb0bd9878ac2d321f030aec827f247571ead0ae44f6ae2afa3f410615828ac13a615d305458262c17aa0b110f1a4daae13a61ed29355c23142b493aab8ba68aaae3bde32ab8fe682f9446960a6c9655c72844c8534ab8485820cc16960a6c9455c77d43d7a28e49055c7a5414813f2b84008792c3a9609d30be982acc16660ac90ba8877044169352b8ba68bc2c3bdd392b840085a642a821c989095cf92c14d93e2b8ba2856925c5716a905404d8ae2ef61f7b04b5875ac29b6175b1e15c316414712c2b85e98552c46e9242b85b882902705717d305998784411a1202b8b90829027f9722930ff2858326f973aa9040049f2e1792384a9de5c25c414812bcb8ba58cf2e13a609aa91e5c7e0c3d253dcb8b3687f346d96172d0bd68252c712632cb1e454fb2e3f16090c9765c85f42cd936cb98d48ab2a4d9715610430829025597172d0bd64cb2e2ba6151d0ad587a4a59970a590e4c4d32e3ac20c6105204e32e3b1223830f894c32e18020b610530829025e9716e30ec5872ac3fc60afd0a56851d24697094b1b25858325a970c010f36822e43f3217990af4827a47ab93e4b84868252c6c9715d30fc54992e3c96330b04c64a92e3e361d889925c736c3bb61eb905024b12e180208e104b08290270971fcd10854a12e115e0b9f15454812e3a7a148504418a5a414c5278b91ca87fc2771731a50bb58ca2c6b15238b8f7185c1c390e2b7c9ac5c79b414d6176b15618dcc42cd61f6b0e698548c120e08fb113e4aa2e791633429945c7dac11f635c09e45cb42c2dc52c8b8b7185cb446ea1e4b04e98c22e3b161cab1b2185ed25e17172d0e8a88dd42d1a1e4b1985c274c1495230b8e8282d142b492d0b8f258752c13a617d30e55878ac5025210b94b9859b4541614ed0e7682c9c7fe52a0b9a058908c131615d304a5829b26817357304008ffcc13c233c31db98b48a7fe735f31111859b41106293d18ee830f4792123f38eb58526c3b112df398a0879b26be716e305f185cb463e529f385358290263e7086d0f258252c3a9609d30ae985f4c10e61e730f1585c0c3dfa08591d19493ce2ed21d6906124a3ce18021e6d1da087e642d020abd1c888587276e7293d0bf2828ac40d209349eb9c2904156217f09ab9c20042cda2e730b714a5ce1002166d0b718f6cc5ce709290e94822dc10ee097719a18792c12961d4b04e98574c2fa61cab0f39878ac2e060afd155687f8a4f670911046c4eece108a17850bbb874f42c6d3db3991187f7445a626b292d9c21142f0a14ef0e9e87bda43670c470bc28751a5d670837042287e7a4d67166d0b718c8cc29da1c83054185a0c164e0c5719994e2ce298616b11859c5fc44167091b0b8d859ac3ed61f070b838c0c2566732d30bf84ccce5ac608011f768792c129609d30ae987b4c14961f8b1b1988a4a5c670aa912214d8ce4f8608009319c2cc476e93a33846282c4429b1323392198fbb244673ee50f6d4f0ce3ad61fea9619c739c2dc21de69219c59b42dc61e4b04a58752c169609d30ae985f4c10661cab04c5856ac3c56090b121185c0c40463893057e87474186a15d50ff189b4e298a273c9d69c5b8439c21da69969ccdd4123522d38400859b42dc615050a528894c1202255316a9820542a3a0b1d1289879147dda094b0ae9879cc50852d539c498fbb26aa7206905154954e1002166d0b718720c2d061fe50b96821b4129615d304c587e2c7785225399718d14c5ac624229a29c59b42dc625930b8482c9c67861e8b04c58562c5a4609d30ae985f4c2a3a1cab051582eac702525939249820042cda16e3054185a0c18ae3eed0f258274c3da60a4b1149c2a047927172d0f8a85a3269271cb105204924e71ba30129c49c59b43c961d4b04e985f4c2e961e2b1f1149c4e2dc60c2b05158274c2ba61cab0ad587a4c3fc525139f09830d4131615d304a58c7f27c2716e30aea8c0f463fa09d304a58752c395615d30be9856ac3c5638138f498a04e6c8617029809c59b42dc60a6d0f258252c3a9609d30ae985f4c2e961cab0fc5856ac3c5634690b8182bf429fa30430e8e854744e7a160d0f6687f8a65c708010b71831143c8a14c705638785c2a2e1cb70fe7820bc2e5e1caf0b178735c75463d63054048d8e59223ca09eb1ce58c5ac7098b0ae98252c7dd939638b368a18c186a303d04e985d2c68d23ca10b96821b43a9617d30f1585c0c29fa3043058e8d88a50c7166d0e8e8e68c3faa38dd04d788e8c3e3228a30b7082bda4747166d125185bb42e9609d316984e68e2cda1e35181e8274c2e9616ed0a7e8bd442e053aa38f6987f4c13a608330f45830ac39962c7c9251c53f4544617029451c72a43e320af718218b70c29fa0895043385c0c2d220c2b1106821d25a47166d0f458262c13a615d30ba5828ac7c4716ed0a7e85c0a6c473a2317e88252a744720c31511cbf441455) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x278f998585caa771f3d570b714ae3e2cda1cab055585aac13a615d305e9830ac2c9608cb044187c0c2cfa16ed0aae875742b192a8f8400859b439ca16e50b464b23e1002166d0fee8883c29ca1ce50b7285b5c2e9a14ef1fbb8ec3e2dc61e4b04a58274c2ba60a4b0e5587e2c6c1e168d0f968af343fc61f830b064d83e2dc60bc30bd187f8c105a160c9107c20042cda3e770f14824a43a52094704f3852dc2d6e14770b3b855dc3c021d010eab876dc7766174d0bbb874f42c6e16e1059c8b3dc7def17c91fb48552c3a960bd30be9858cc16660ba116e24b3de134e1cb905fa858a4666e093717bb8fdde17923f6897bbc5b8c3c96094b04e98574c395617ab0f39885dc3fc61f2d05e185bf462ef1fc50ea9485de12fa2aac9f3bc2f245eae34691e508955c7f6e2877125382ce440ed2c778e7785d343dad24778bab85d342c1d2877862385d34294d2077920b8deda7f6f1ce70ba68255a6f6f2cd706368792c12961d4b04e98574c2fa6087305458762c395617ab0f39856ac3c561dd5129b85d3475a63efd0e7785e7c29ce085f0aab8729c3b3e15af048f872e42f0a162905fa8cb5c131e333790eb8774417a20a5104288ce224a6f166d061b87f5c3dae0ae7051b82b5c2fae0a470bab87a9c2bae1f8512ae872e417ea3bd710d385bb4123a0b1d0b818f22c3dfa085915564ef5e3bae32d7105e87d5c43ae3b0104e88e4e410521f1b153e8ce2243af0beb0ff5859ac3ad60a6b05bd8256c5a9532d78b368fc5c2dc53cd79c9c8ec0259af3f6912538935e3c96094b04e98574c395615ab170b4bd5e2dc6174b04658274c17a61e4b0b558f55e18da0a6d1aabc7cb45839255785ab85d343eed295785e382ebc3b5e15ef0adb827bc2f8e09d70f1782bbc136e149705f78725c794e1fdd05e48c15e494e38670b778fda43c96094b04e98574c2e961cab0bd5856ac68d215f70bc282ce42cda16e3120b8799c4aba16290e5c8868417d61feb0b35875ac14d60b7b04ad8b52c2e1e2e171f8bc8c5c2e06097d048e87f8c2dda1fc510f648c5e2cda16e30401859742dfa16ed0ff185474105a14c50f494b85e2cda16e30f9687f8c579a1cc504be89cf42e06165d0b764905e2cda16e31db38fda43c96094b0ea58274c2ba617d30f6987ccc10e60a4b0e5585eac3ce60b330ff187cb445ce08030b2e85bf42dda0859058e8584411b122e78400859b42e06091d0b76879746cce1d53175382f1410e216110ee08234276cf082d05368792c12961d4b04e98574c2fa61ed30a598742c3f1615ab05998999a6ccf2ee50b364999e2cda16e30e6289cf42dda3aa70b2e8524c2e0524678b558f91a70cf166d11ba85cb43c96094b04e98574c15161d8b0ba5856ac3baa21a70b768247416723c8b041689b4a634f1c7d11de4869e29fa17150bda4ba9e29921cc91f9587d42754f08011d1385e243a623da89e53c2f24594f3f69059c8fd92494f2927131e4e29e2cda16e3044187c0c15261c7d0a49829b42dda154b0aae82f4c724d3d278b718278c3cfa333d04414e49e11560c629493c30ac3c5609d30be98752c18da26278f968af32744f08010586879242e820c149e13c59b43e3a171d0b064909e2dda38278eae855742d1930278f718776c3e0e3f090b024df1e64a2148693e3cfd947ed13bc78f3687ff4397214e10b14827c41236151b058d859ac12d60b6b0eed82dec3db6155b0efd8d684498e1e050ecc8737410d209bc9263c79b43ffa0be90acc826f4133a177897a3c5e64748e1f9893a3c79b441662b478ba18230c64d523478442874144a8d2d4785e98552c7ed125478aab8fa6c2c2d29478b718278c540d2147842e8e10a7c8f16e305368ac5418d926478b3585b6a748f086905f485872648f0a15117d4891e678a3c251d7488f14395524478b508b6b2708f166d0b7185bb466f6174b0f2989f726f0f0bdd0b0e49e1e446615789dc3c7a5418a233c099c3c29f43cfa34e89ec3cdf2c15012d878b35825ac3e3617eb1f434a61e49820bf098c3c220c6aa616349f43c76245d0f16510ee84da1e11a2174b1d43c274c2a652a8791438211443b5228784228ee2a790f15dd0b0e4b21e2a4a1f129a43c7ed410da2ab10ec54a21e2d5a1d889843c55442b9120878f7187c1c130e27829b83c2a5413ea1cd49d83c79b43dc60bbd0bde87ef410fa15ed0609890742ecd2907860087fc414d61f1b0acd829044a761d889d03cb6ec3fc52a078b7182a4c4d7a08829e03cb2ac10012c078536831b4579a38078b718794c14a61f0314b48798a5ff70b3d0e9e85fba4ff7172b04b14efee160a14850be74cfee6eea1cd491fdcfda47bf71e4b157d89b926bf735c10f6a497ee71620a409cfdc7c14160a158e98fdc79b43dc61ffd04c18560c13da1dbd0a714abee13a61ed31dea48bee13ea09d49e7dc27d447992cfb862d8236c3c3209389c7dc3004771621db1ae082dec11f6166b0fb58246c2ed63d7299bdc59b47dd216e29ebdcf1943c552d7b8b14873847375257b85fa873842fe20bd11e198746a7cf71dd10f6a8f1247271267b86008db043ba20beb0ff5859ac3ad61f1b0e8d8e1ee17e23371183dc79c41481207b8400859b41856162b04e982f4c2e9617b30b76824a43d312dbb84e9872aa6b770aa905a282ee2737739eb14ed87f74417521bb860087fc416f61f7b047d859ac3ad61f6b048d8526c2ed617f105f8859c412e2281b0ec4482ee5a76172d1785877bc6b820b7b0b358246c17e217b11a9d4b4ee52763a1a9a9dc992c18d9253b8638825442b91293b8400830043fe235db06078b7cc16f61f7b047d859ac3ad61f6b048d8526c2ed617f105f8854c42f62265b04e987b4c1496158d05c482c543b120a8106388ae226bb70c2d05368e3ac44d529db900d8d36c743521db860087fc43cda358b14b585fc417e20ab10a588290418e220ea9a6dcc66c164a2d9b17cd8773c2b8a168f14ad8246c1636166b05b5829ac16f6155b16a58303c167a226b1fb44a56e2fe20bf10a9885ec454b6) (ReplayFast.packedGroup 6 0x2ecab5d0d8e843aae16d73b108275ac74308010bc291684110214810a8487424292e2f571765516861002166d3c50878a412520b290a5b859dc136e2f430a9e829ac2ad617770b35875ac890209070a43874dc75a23f6905718252c3a960b830ae985f4c15e60b33046885e2418921fb8bc50df484ea420c450e5b87f3c115e162f17a1854f45d96156b04d785d2c3ad644811b988274c290e1d8f06058eb4440461d05186185d3afa430a6f0f778c2849a4339a917655d4868a421eb73b10856da8a4371210ed7857bcb102492191758fda2e24308010b369d88429ca1ce51fb4829544522154abb10cbb2c2e9609d32310c54cc3c9632ad04685a886106e0c0f0a7087d9aa44316370eab85384134d7c218afb87bdc5d956c21b01082fbc167a153d05078217c29c609070b35829ac5e860c36a810cd32c180160218fca830dc810231a50e9e829ac6f86085eabe0c2854152a14d4a3e0c9b2c18017bc193c597802b7830a950f6a5af0617922f56a5e0dc6043cd973c1a8e085f44108e1ee7048b85c5c3b2e1f97052b8255c3bce1ce70a4b8205c58661f8538e0c5d34f08151c1b3208311c146e0b57061b87f5c3dae17d704eb85d5c15ce0ad705238575c11ae1f851f3b9f30489022c4abe60c59b4f2821dc90eb28929c55de2f571fb48792c129609d30ae987ccc14961cab0bd5852cc3d661d0b0fc5874ac2b56488118bf8befcf80232d7182187a9c3eae091d058e82fd443ae2177046c8f22c18221dd70f2882742f283488105e49f00418da32ff12538f0fc3c96094b04e98574c395617ab0ad58cb5acc835a412320c21142f0a160ead20d61043dc21f870f238731c138e1e270a9385c9c178e14a70ea387d1c50ee16e13c20d1e048d015841a4408bdfad0831e6d0f7182ef42f7a1fbd043e857b418261e13050f890742ece17c92f8051e063cda17650eb289e2c3e36149b0b35875ac2cb609070fbd87e642f321ce310a382b8acb031e6d0b7b82d1c2c1e080f0a7b9c6068d02176513c587c6c29360a9b0b35875ac3ed609070fbd908028d0375011d689e804a2021e6d048d8241cbc020ae30a4d82a6c118617430eb587dac3ef6326aa240c55ac4c127a00ac40c78bc60ae0aeea440c2f24494e2f57126b8fda281030a0f0b7082fbabe031e6d0f7182ef42f7a1fbd043e85c4c2bda0c130f098287c8602080ea980c2b4c2e860ae2a180c57bc479a09f5058f8c17469d975018f838521c390e166b0eb587dac1236156b054d97802a203166b0f8d82dec5dfe5e01860087fc417e217f10e58822c446a946018a9082e62f4031e6d053585dac2cd61f6b0483823ec84032b4705715f006494e2f57120b5b00618021e6d0b638745c145e14af0f57854bc3c5e15af0b7b8319c2e9a1cb90b1482fd4784227210520829ac2ed6166b0fb58596c2a7608fb0bcc8dd046f0e1ed490ffc957475a615f6977fc5c6c3ed62746937fc72e4515621fd0ff74cbfe2e9609d30f258e4f259ff08a70f2b8787c141e08e705f78217c397221fc97bfc2f24494e2aef17ab831b41296317f0ae9852cc3d661d0b0fc5874ac667d317f8f258252c13a615d30439872ac2f5615ab196b8216244ff0857060b8555c7486091b0b8d859ac3ed60b7b13a34fefe591e295697dfc20042cda16e304b6859746cce170304be87f8c2a86363f059282094178a0871061682804744e17a90bc485d62557f166d0b7182d14547e16ed0b2e85c0c12fa1fe31b1f85c94178a16b9061682cc43b720b590f244ccfe2cda08c506168a8fc2dda165d0b81825f42a863a270bc4874c469a1363f8b368597443d93a3f8e4285692547f166d048e82c743eb13c3f851b82d5c186e1fd70f6b85f5c13ae1757057382b5c148e1ea70aeb87d5c62ba1f850e5c8b77e17ea33369aefc5a34131a0a210e4a4a77e760e0a1e98efc2e8c4b5e1fdd0e9e858f4107a153d1eb782f24100216e312778de7c110214810fe8820c418620a310b00854047aea3ca10636829b446ea174b0fa587cb413a615d30ff185acc2ce61cf30605830ac1116164b0415825f4298a1c930e4a85c0c2b1a09fd0fd1856942f7209d90bd4885da6f3f24a715778fda41002166d0b718792c12960b4b04e98574c10661e330f998292c3f9615ab04858d87c39ca16e505808f47c2e5a08ad0f968af343fc608c504be87a4c2e0617a30431827f42b1a15a50ae2821c27a3f16e3154787a343f460bc3061187f8c10e214c50e64856926c3f08010b3685b8c69de1e290494874a4128e09e70a5b85adc28ee16770abb874042c6e3bb310bb8bddc3fc609370f96822e443ae080904628edbc3eb209a70ac8855f42c5225bd0edb886842f6d2aef8b39879cc13a615d304a58cdba69df30ef0b71493be2dc61d570b6b8c3be7aea2f6e9077c25f43d253f6f8f60829025edf0c6d1bb7c29b43e5a35f89db7c23142c22175899b7c31b44c4e0a6c9eb7c7c8460de175714b785b5c42dd296f8be48c57413ad216f8400859b448de09290e94826dc15c209a71137c23142c2208d1133485d6248df166d0b768cf144ab9306f8b368eebc2bee16370f7b8b6bc75a53baf8b3685b844aba1daf04db8b6be2f9233c50b76496be2dc60bc912538220c3e06097d0fbe87f8c3e5a0bc30b7e831b43c96154b0ea58274c17a617d3052585d2c11560b3315478eba43cc61e2904a38279c296e16b70a3b859dc2aee09370a82852142e0a08850b1b85cdc3a6e1d57045c828943dd2080d1b158c33c2cd6091b0b2d871ec759e278b12e787c8429c22f4304d3879ac3ea2096b05488536c127125cf8f36876b47e861d991ad0821a43e9a161d0e6e8d33a759f089b0e4d825ac16d614db0fad8f0aa699f17f105f88850c14e2399a9867c2d6c11b63c2a9fa7c29c43b112f4f853c828126e9f1ee30bb287e944c9e278a99a7c7fc43dc61d6505b285e94410e166b048d85a6c13e23ea90538876244c9f089b054d825ac3ed615870e4389e0a589f091b058d859ac16d60a6b0aad8c192409f1f2d05e18798c131a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bcab0c4c5c4cc0a14189b8f8825e417615e898ff890a2443b54e8985f587fac2cd61d6b053582dec16766a899ae08dbf295131e990b4c856a413522508a144cd704cee21f7b0a5888fca9913158f0f5485aa44a11648985549fc243d3178898f2885742b1131e6d0f7182dec3e0e161d0e6187c4a81131e950b905fc263b6617b304e982f4c2e961cab0b158eba28e13096b05ed5ec263fe21ee30b128789471957309848382d9411c563098a438721c3ad61f6b0ab582a6c8be1750984718538c75a237c71ae05e4261002166d34f8824a42a5208b7043b93bc415317e098ed2857e416f16e098f3687b8c2eca1fa50b3289e2c3de21f1b044d8526c1536166b04b5875ac3ed616db048382a1c17b61f7b0e43980243ac60b230f9187c4c2c3a1d7d0fc9580263cda1ee304829efc43ec608c30ba1858743e2615fd1ba75efc63cda17630b6e8c6c43ef173f1850489f1aa7e379f118d292f046b820b7b0fbd859ac3ad6091b0a4d917c64f1663d0bcf8c5dac65164480b4f8c28242c1227c6b8f8c2dec3e0e35c11818507c62eca278b121e8238adde33a070f2553bc63b6617b304e982f4c3956154b0b1592c443e054af18b368e11c2dda1f0316d885d2af9e3166d0b71853b439da14830e4182a0c2d061e830ef187c9c18ae16570ebb85abc3ede1e9f05cf855b42eda15e33db8915c2cee335c10e7089382f6e3080106168895414da094b0aa58574c17a61f8b0e45824343a620a8113f493ec2cae30b2d0ae4515c6181e08370bc2945c43e4232653510545c6d8626d312238875942c52278b0fb387c6c2936166b0eb58596c2ad61f7b0fcc85e64395243310aa782d14c8e21f9f23c085d34e7a21deeb238c221469214471aa188318c3f3e5cb125e08553caf621cb90fb38895487a20c2d27d8c98f47e823a1aabd8d06c43ece225521e898ec42fe215311d0d87f34425563b1848d8e1443cda091b058d85c6c4166166b05b587dac3e0e155b0b838eb44e3631f990bcc8851c39c541b19a8887e642f321ca916cd94ac43bde393110fe8773c2c3e1d050fe68e3ac177152b199558bc2c2c3e48b10b8f572c62e9a3aab1a95877bc2c3e171f112a90f443ece68b18e5c922c643424ed124e882fac43ae1f990bcc859ac2d1e09690535926443b9e15c521988553c168a1d050ad28d2c439f1433186008a2c43cd95d318efa88392da637c312a188318c3f3e5c310400872e4b4621def0616829b43c96094b0aa58274c2ba60bd30f6987e2c3916090d0b2a874c443355a318ba68b5ec4fa24bc10bcc8553c726253d0be18c58a4b86332650fb35b0c6c8621f9f0631950c65a8e08aab218c7af45be60abd045e877bc16f61f7b047d859ac3ad61f6b048d87e6c2cb6149b0bb589e2cb7a21cb935e856f46fba26bd18fb38c994e7a3225521e854f463a0a1dceb1e8ce1ec180143d1922382002fba30c0132e8978042fe228f32ae8c73043cd165d19d558d4ac2c3e4ed10b8f5a7463c4a1f12a4e8c596c12b6166b0eb587c6c3fd630bcaf68c58b47b556ed18b6287c4a9da30b7b0fbd95b462cd61d6b05f58526c61795ad185fa9ab4618021cb905708d68416f61f7b047d859ac3ad61f6b05f58526c2ed639393c68c2f444c4250d0b468c2f9c3d7a1556b868c2f44a1a31f110520583463fe235c105bd87dec2cd61d6b05f58526c7cf647518b2887622f6a362510ff856d463a7a1c98b5a8c7cb43fc54b518b3685b8c13c60bc50a568f22c6c7e091d182153546152a75518ff8879b43dc61ffd0efa9b6442a760b3b0b35875ac3e3609bb0fdd87fec88a21feb0ec48e4e42fea16ad0b2885e343ba21edd05a994142a4a31f111215589462a760b3b0b35875ac3e361feb0ec48e4e45d0d645199a1876da88a31ff10f8d872ec3b1216ad0b28823d2a0a314b90bfe581463c267f90a028c76a415017f918f3682074183a1d27042b8a77aaf2316e30f258552c3a9609d305e985f4c2e9608ab0f158f2843cc60c530f815b6463bea5bc0a6c8c54ec3e76166b0fb5829ac16f61d5b24c85a646714e1fe2a4c8c30043cda1cb91954906462f320be90ef48f572dd231cab0b558274c17a61cf304798d8f2f5230a650fbc56a4629720c38b548c23443c921d330ae9852cac52317fd047a50a463cda081d060e8749cce214c91859187d8ae9231ff10f8d8566c2b921d88bc48c7fc43e361ddb0ec485894120950918b2d8556c2cd60b6b0f8382c1c9e233ad10fb15dc463af23b430a7159c4610ae6840a388c59b42e06165d04415ac4655de3b6ea588c5b8c14da0c6d0f168cc528623080104689f98414221fc105405d44693c21ef53230967828a23093d1a3485d2c119609d305e9822cc1816150b0bc58792c135616ab330887bd45ead6611a8f0829ac3cd6156b136e8dcc48902166b04b5875ac2a7609070f038521c75a20ae3186182e0c73f62f570616820042dc614f5057a8780ce7c20b0d0ef28305429aa16410ba08f5f43c921da30e6292f8610a61fe2b9f0c5b8c10921f890f49856943fc615530fd65378629ea1cf5057a8559caf820966bcf0c2704148159e1a4f087bd47ed149e19d699c7864aba1756a8f0cc69461961ea6a0f0c2f24e4c2093d059e8bfec3bde162f0ed7857bc2b6e1eef0f17826dc68d2174b04658274c17a608b306058542c2f161e4b0b558275c108a7f610f828213c890247c10f3387bd4d7817f61adb09ed842e8a16490427829b489021ef53eb05ed86bac215a4adb0c212414da1ef50f3391f0489020b3104275f5868f821e66aeb0c5b8c82c215530ff1878b4d2c247c10f3387bd48c416961a2408213c5eae1e43057a8e89a82c30c2d0fd65f9863dea1f50af30c7ba4399d6e61843b9f4829cc316e3176585d2c119632ff04e982f4c3c9616ab1bb75c986d8c215f70607858dcf84216f520305b186b0c21def351085bd464c964618ea585f4c16662dc4ac30dbe84a442255d0b7a9fe845d9640619bf485d2aff4316d70a708299adf4308010f7a9ae842e021f0104f082f1c6d0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e31ebd8220c3e06097d057e97aa2ddb335c110fe53b663cc60963062187e0c8a5146d98554876e2f5b31ff10afa88684dd321f09044894d62c5b378d1060050b662b8a1736be6cc25f4298a14d8b66cc571446154cd9860087fc411221f110ec4829042c4a1f910ae4523662bea29b0b86cc30043fe21f090b2885ab4e92252510f6853d668f520800bbacc300416f608fb0b3587dac2a76176b1aec87352e6b308c5175254d6617a21feb0eb58746c2fe20bf104b8965a2eab30891145e555661106167d2f2c5156618560a2b04e98574c10e60a8b0f39821643baa46a917a55796611061f0304be82bf429fa337ab32cc52e473614659853883012f4b30a95294c87352d4b317750ace8eb82e4b31e6d33b88eb443daa37411e438738ad8b30b7b0b35822ec17f64fa8b22cc3004770e2b750f6a5616618022e611ad08774411f60c5112fd5016610a615acbfccc79c414e25388b7ccc246c163677998b3582dac14d60b7b0b9d9aa22b7330c010ff889034db320a4119b09aa2287335e891c7d9e9a4550d6d9985359e7c42cd65599860d8246c176217f0bcccc300414d61cbb16825266614d636c10b359cc22c3330c5105ba506666b823740bf4cccfec2fe15e999c7487262dd331ff105f587fac2cd61d6b0f8d8746ce9315a9985fa878543e227299be3482f42a5331ff10a9d85cec2cd60b6b0f8d82c6ce9332f2d0ec45526610020a811e8887682f1331ff10a9d82cec2e76240d0b35875ac16d628f50f8d87fac16361ed1153287622ce335519247451c66f0521e48bd8cc20041856162b04e982f4c3da617b31ec350c663b0a0ac513c385fc2da331e6d0ece856743d8155198f909e42443fd451986009b644152a153b0b9d9d5442cd60b6b053582c6c14821f310bf8538666552165b04ad8556c2cd61d6b05b587c6c3fd60b1b1660548663cda0a1d0f2b8239c186e1f1f260cc72e4bf5174198f698774c3fa609d305e9820ccc3d168198f698774c3fa609d305e9820cc185616ab0e658220cb6d21f02abf4c302c6eca1e0aa3f4c5d34a7e17be98efc855e2b7d317870b148900297d379091dea87b4c3ba609d305e98792c185616ab1f2387c0aabd308450ec282d3a8bd31e6d0f7185ef43f7a087d0af68304cf5d161e9861585aac3996382caf74c596c2ab6166b05b5829ac3e360b1b22f85eba6143e3cfb058f5aba618021e6d053582dec2df60a410b0e8d6843b2a17e90bee5d3a6100217510468857042f2178e9840087704862168e98e8285ae291d31f213c849c782a1d3166d05368252c2ba61d0b0fc587834121a149d060a59da679a21f8aa3b4ce81c2e557b69b1b488942b6d3166d19c385b8a96d3091b3ee498ec2a6d32df316a558da62cda16e30f258752c13a617d30ba5872ac3c56088319c387c0ab2d30c010ff882f446d820beb0520859ac3e622a4aaf34dc0a43da61dd33d548274c17a61e4b12335e9a618e23d88ad34c792c3a9609d30be985d2c39561e2b1c165f1a63fd62dc10e6a5b1a65eae3468a634c7f7483c17469854a94f2439a964699f4d85fc288d316e30b9587cac13a615d30e55856ac3fc640698a62883baff531f43127e57ea62f0a16292e9853ea616fa1cb4bbd4d24a45be557a98ae98252acf5361890f7151ea62b821d90bdd4c772c18566ba98b9e8220a975316e30f258752c13a617d30e55878aced521fe2a6d4c7f8c3f8a26aaaad4c300414d60aeb10155e6a63dc6153b0e9d859ac12d61f0730d4c5a1c3f261f12bf54c7c3463bd5ea98ff19baa66fd21caaa754c7f1417b176a98e9c85bf43e0566a98ff191aa616722176bd54c5b8c3da61dd304e982f4c3c960c2b0b55829b418da1d0305499ad42e95308010b368539439ca0c54bc54c79ac2ad6096b0eb58536c2eb65148b054c7b8c162617130abe90a42de5321d71cd853ca615221dd0bb94c7f142b495729860082a542c9a6d912bc492e242a760a290b358ee1cc4520bd0be94c20042cda09290a94858dc2e721498b294c55f42e0545298b768770c3fc559298f8985d0c3ec54929847d93b443ed6176b2810504a62dc61e4b0aa58274c17a61cab045587f8c14a61e62bd14c5b8c507a1e7d3778528a61482171105e8548a679421e62b114c5c4453e542298b9c93f22f8530a250f74899f47e854c298400859b429ca1ce5052a510a657d2154abc14c58b42f121e34b414c5f2c2e7948299694829aae0533c0737e4540a6185a263cb014c2ae429f140299dea8292411a15fc98a5c9e222df9316f527e4c2cf4f21177c98bcc90cc43f3167c9853595b442ad57bc98aa18e89ab7933e0135e4d0cc42f314bc98a9a87d22e7931695056a54f2616763c3310d050f2617a616f2bee4c59ac16f62df2b6e4c59b414de30a11cd485bb2cb9309d305e98552c66dd59c98a77854f43b5d49c990119e424181636ab1e03507266b423451162557b263e1a08ccb764c2cb418d94ec99c70827c2ed932a09306455b263fe21ee30ed6876943c4a16250f8987624116209f104fc855c416f20ac30fa6533263f9a38dcba64c30043cda1f1b0a4d859ac3ad6165b0ab587dec83221f98b064cfa6cc7a140c98f3687e642f323065043482fa458a15749860087fc414e21e710ec48290429222464b9a4c30043fe21cb10e78822c414821d890ef4825448111554984008770410e1454986058582cb29309d305e985d2c115627a0a8a4c3164187161498ba692f0282931cfd1f505f9263e0608833b24859b29c9338270b365d926784e2426ab24c7ac4148166498e5182a8cb1117a498b358236c3c716a498f36877b463f57249860087fc43cda1ee504f287ebc3f1e0bf50e6a854ec2e76166b05b587c6c1636301aa424c59b439fa16ed0f54885dc2db20a98afc4c23f43b861d52a7c4c2bf43e0577898f4a823d2af130beb0ff5859ac3ad60b7b059d8d7ea97137b51306887b52a7130c011c8087fc287130c010f8d8526c2cd61d6b05f5855ac3ba24589862882902f3130c01053587eec148209710426546263e62) (ReplayFast.packedGroup 6 0x78158f1c87a543bfa389b056a5c05615ea7b68a80ac5f54cfca09d70b7a9bf24e0521f213a0c886843bad67e58fca82fd415526c790fab977943bae1cf52aac99c649e524558aef2cec04baf25fc8a6f2c2d6c2eb6166b0eb582fac2ad630cb1d805a79617fa1f12a4f2c2984a71171e5b0f296a42a3cb78a930f2c78e43bfa1e18bf72c5a643d320aa9264453b9618021e6d062085ca43e5208a90a5487b9c396e1eb70e3b879dc3aee0b770ac082e042fda58e505ab85d342b6e0bc9207c56396884a482531b2854143d4a1f05058282d5c166e1f373e7c8569cfef242f93efc9dbe42cd6091b048382fc4a6025c24b1b2df594e90a15a6beb2c7fc416ae084539529b2943f6e0bc93fbc971943e1240f913e3856dc15ea0bb704489d5644af60beb0ff5875242cd61d6b20a28586c3a360b3b0e838219417e26d910e7187fe411e15c65b1d2943e43fe215f537fc903e42b6e5fc53cbc854dce94a09c52fd29da94ab3254250ee857e962b727df90ebc87cdc2e8615692802859ac1236512505f8876cc2f625184b1d2c75143cca1da5207c856dc4f8e1df5057a9ed44176e32473f42856e42d8a6ea50b358246c120e17f10f3c82b8add4b76f925c287cdaed4b17eb0ff5825ac3ad60a1b0e8d85fc4101a0bb0b952c5e9414ca14b90a9b9d2943f6e6ca58e7a93296179227c6ba52c56d4f14a0bb7057a97b42f14b15f505c482f24fef240f90adb9e5e49aa26d250b358246c2db609072acc9449417e21d790adc876cc2f62174304e9970943e6e15c50ab498612da4b1ee30b039dbe43e6e6c79059b82314970a08130ba18768cee215125848d85b6c120e559905f8875e42b7217b10ba1970943e6e15c50ab498614393209d30605830ac844b15a50a629af12b84b1ff10f7195ee414e238caaa12c59ac2ca22a4aa212c2034d04a084505ab5a096804a48258ee49f3e42b4e162905ab50096aff253c505ab57f1629726dc516688e6c2ef8b1fe32be2c20b412fa0b030f49873f468456bc58f548756473d20b02a9e2d4a14f50a74850ad382f24eb896dc58ff887c6c6da175c5a07c856dcb48a0b8913e3853d439ea1fb739629bfe4fd0a1d790abc82d8c3eca0c3b051d858ec2cd61d6b05b587c6c3a36081b14c35cb16297215373fa2859acedf21f37363c855a42b8a08c50ad28302c2c1609d305e987b4c3ee615f30bd982ae4c9097f45848d9566417e215b92efc85ec43e6e15690ae298614d68b09d325a2c302c4d5573458ed9873cc18161c99043c8569416d209430f2187f1466f565458400872ac2d566e9104e982f4c2e621db30ee98f61a828b27c7057a82edceab20beb040d859ac16d61f070b1d8bb42b48b1ff10ea2829943cca5c450ea485d244af650f8ae22c9f1c39ea1fb73f42856e4bbf216c50f9b92e142cd60beb048d8241c73620bf10bf8854dc2f621e790ab48571411c615a50ae18302c69c21ef8a5c2c7fc43dc61f1b0acd8236c3e0e1d893dbc87c4c2ca215370f56855a42b8a15c90ad285ec4e30b0c0b28c2c274cc30b1f730af9980a2fd0b0b372acc859ac11b676f93dbc87cdcd8f21536bd42c7c84990a15a70be487bd4f211528584e2876942f4a74850ad395214990b0bc93fbc5d2162f927cf8aa42c2f24e1096485840085a64725614f91e0387704a9317085a07c98c1485f20b3705a297c162b4a6f0586058282c2c16570584e98574c17a61ed3043987dcc3ce60af30bd9973e2c60b1ff113e3853d439ea1fb72482956642cd61f1b0ec4859443d923c0d0ee852416f5f21ff10adb89f1c29ea1cf50fdb9bfe42af21d790ba18558ca00a166b05f58246c3ba239b105f885b244982089b0a4d825ac3ad61e1b041d821ec3b7608f10e9285fd4152a0aad0bc6540163fe21ee30f8d87c1c590e1d88b7fcc7fc42db62d870f6d55fe63d4a1f05058282d5c166e1f373e7c8569cfef242f92efc9f7e63b4a7af8aefcc7fc43dc676f90b358246c2db60bf105388762411360a9b04b587dac17b61c8705028558c16466ed10ebc5dbe63fe21f1b0eed919643b117af98ff885894f6121d890ba187c6c4c8e1d78a17cc22c486317cf98f7a92fa2b9f308010554872646f961e990540825043c8246d90bac85ae42ad20858a87cc2edc15ea27c6a07cc5bd4bcd17f798f9087384df9215b6a7bcc5bf43f8a15a50ea98b90c18157b798f2896a42b6f315370f2896a4411b6166b05f5923642ba25d798f908304415520b450f4c876cc54d20bb2bcbcc7fc42c5208450e708e2cc648e0b370a9d82cec2e761f050b35875ac16d61f1b0ff582c6cb7720bf10bf8852e4296215370ec4829c43e6e6c798ae2855a45ed174798e5c93862a8f3174b04658274c17a61e4b0b55921e62dc6376f197f541e62dea0b3d057b8303c2c6e17f7273053ee63bde16f53e7855ee639a60b230e7151ee695720ae2bddcd6a64c8b15bb9baac9ed42d77370d9375c52ee63fe21dd105f5859ac3e3628873a48576e63cda1ee30ff682074183a0bbd0bde87ef410fa15270e938215c2cee08af0af68304c6d8a67a8b75cc76241122092d0f6887d2418a209b1052056ae63bea5728b55ccc22c2dc54ab985a19fea2e57316d712d982f24f97142b98abe89f2af9734cb90a778ec3c7ed14cb98b7185d34b672176513c587c6c2cd6090705718738c170615c31fb48792c129609d30ae98292c39561f8b15478d55c2c195b399fb48252c2ba61f8b061698ce63c1a160d0a9882e0c61656d398b9e934e65a8e17caba9cc7e54167a59c90f7b87e1417920b391577978e43e424c290a459972439155e398b718fda43c96094b0aa58274c2ba60bd30f99826cc2ae60a4b0e5587acc2b5616330e45930a42b4250390ff1825f4298a082d0f498790c2f5216110e6c540e62dc61f2d0b4687a342b860c530b118594c2f625549046782ba4299208393e148743ae7b3157d141e8252c2ba6098b0b16830d2dbb30c0b04858274c10660b4b19b751766d79232a8bcecc730470d159d9918582f143fc549d985fa88392e3b3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cab055585aac13a615d305e9876cc185609330eb98774c3a620a810eb48df2c2d321ea927ac8e7a42fb21e5905815c1b62cda082d04be9dab413a6174b05c49c6b41606162b0f1589c4c17a617d305c18590c2f661d4b0b7687eb416d20b2d0e4c872a43ef216db0f6d859ac12d61f1b148385fac78f171ad8b36873f42bb209d90b7687aa43eb231710e4c5dab63b661e4b0615826ac3f5a0b030f4982cb42bb20b830e4c872a43ef216db0b35932b63e0e09872086552b62a6208b10e58930b4a25a0b252a16820b412fa732d04e9859cc3c960c2b0fd682c0c165a09d91483853642cd60c1105f587b42e65b0801060087b4cca5a0c110a8887b4415020beb04e08cdd2ca5b73590a59872cc2ba617d30515825cc76f1512d8b3685b8c968a09d30ba5872ac2f5608c50ad28282c3c1615d30be9856ac3c5677c52916c59b43e5a16fd3e16c754c16060a231f50530b618a216511ccd550b6100216e3059287f143fc61cab0b558274c17a608b30ed98542c2f16152b0ee9830b4e6b2151105408df2c3d527bc8b5e6c7f8c2dda16fd0b3e82c0ac79b15c50ab49a73413a61ed30fb9857cc157264850bd982f4c2c1626aab4e6c76cc18160c2b211287262c39b17250a5287c14160a084f0e67998343e36089b0a4d82a6c2cd6096b0eb587dac17d6091b0b6d822ec3cf60bfb04838561c2ad61f7b0e4392d34182208910f889fe6413e215310b719cd64a01a08b30a5982cb43e5a09d30ae9872ac1456410d0ff152d3610020c010b3685b8c3ffa1dad0f6882a4418a216511ccd8290413e217f10b2082d34794e0b8906169d13413a61ed30ab985d2c39560a810eb4820e4180616fd0e7e87f8c2dda08930b21878743a5a0b7d138987ad412ea410cba26c20041802166d0f3685b8c3dc61db30b398792c18561fad059687cb4821a1fe3055585aac2ba60bd30eb982cac3ba60a810eb4820e43efa0c030e7e8e7a412461e1d0f548587415321cd90f9185f042f1214d3056f8797c3e261fff0bef85d0c2ffe0c3f05bc87de43ec615ff0b1f877e42d820add0f7f8257c16be14ff049f85dfc3a7e1f3f0a5f85afc2b7e17bf043f871fc2cfe1d7f0fbf90c343ebe1d932046c237c39fe16ff04ff823fc17fe0b7f0e6f825fc293a0a7f0eaf851fc397e1fbf05df826fa861b166d0abf879fc14fe0b7f0a3f823fc3f7e0aff05df827fc137e0bff0e5f8737c293a1d5ea086c7b8c1126097d0f8982c0c16461f7d0a695983617121ff10ec4823242ca20a71210687c1cd81a0886a106d7fd414d61e6b3606c59ac12d60beb048d8766c3da209f10ae4830442a620b2d2806c30b4e6b21fad2bd4852cabfeb0c010f3687b8cc5ea09f1048d8546c3a36171b0b35825ac3ad61f6b3a488216c3db616870ff585c1c165a1ead0f6887c4c3e221743052082de43ef209c11790859a43ec6179d0ae182fe43f2655a90be6854543f5a1e4b04e987ccc149608710ec658bd610020c010b71854c439620a4104e096dd42cd60beb0f6883044185a735939ba822cc39661f2d04e985f4c3da61cab04b982a043fc616a904be87362b6eb74910596830b4e6eb08010fd68792c129609d30ae987b4c29660a810a8887922caeb67c927689274443420beb0bf587fac1036166b04b5875ac16d6161b0f8d8566c18b60b5b046d8736c3e0e0a1b0f4d8216c3db614bb0e8d858ec18b23ad12cea82d34129a4fb5303a8213c3e0a1d050afb8733c5be64990b03ad32d4399e0b050afb8b7cc8bb14fb58ff887b8ca06a15f73b9a856e4996a1ccf04dc91ad43b12165128da875143b4a16c50f8987ab42b92253b0bd89c7942e1e15c50ab49c6142b4951b58fb282714a00a09250ba185c3c3af215690e548ada44d5546b5860087fc43cda1f09045882b1413e20b790abc823c410ba16810b34532d63fe21ee3285a876241162089105628faa43eca152d34e8542d63dc616510538858942b921f650f569bb42ee6b1ff1042787ae4168a6ad5055499514399e6f050ad2827143eca4535349a87624f86a0a710f8882ec413e145358f258252cae0a154ab49ac30043fe216e30f71876943a921ec504f887c4c3ce208530591829043fc616410416825f4f6321fad058182cb43efa2086be1ac30043fe21ee30ec4829c42c4a302704f887d9417620b930bc982b04136950358b718b7cc6552179910eb92644395243310b878733c109e15c505a288c2c18160a0b04858274c2ba608330e5582bcc16960b310616821e43f5a1e4335a85675618025e0131e882fc42fe2084f0e6787414adaa15f716f98c184655156d58a8c98f44bc021ccf292a8213ad5ab08f9380a903e4aeaa6cd52a6a87c7c39ea27c6b66ac5bbc39ea397d2aac55356c72a70d513e3853d439ea1fef274490352e1ab174d13e3873d43bad40d5a80a82f44eab2174d21cc87c44b73157558ada949543c3e0aef0efa9b1e4f12a1f0f04e287944c72a7d558600879b43ba20beb0ff5859ac3ad60c5b05ad8236c16f616070f8382cec3a0e0c59061c878e46b823ad138f28306416420bfd2b94858743b460ad50fce87d8aa4ab15f529ca82fbc9bca0c5905549b1e4f12a1e8f04e287944bbca0beb0b358236c187209690e4c8ada43b660bb304e98574c10e61cab0f399a6528f2b09d305e9859cc18160c730b559a652a72b7e9531cac7c84872b4a890ed982ecc2f6609d30ae982f4c10e61cab0f398582cd32b16e305549b1e44616085905e299aa2fd2b4ed110d099f2417d617eb0ff58206c2cd6096b0eb582dac18b60b5b046d87c1c14361d1b059d858ec75a20c59344a87d94138a789585a29bc14461568958f3687694fe2a35c135449bb64e8297f15860087b8c13ae6c790b878f0f4e3ca1e392d4885a0417fa15210f8982fc413e21ec505a682ec2ba2b096505d282e14130a08450feb8235c29ae1ed7061b9c0542bae501505f587fac2cd61d6b05358316c16b608db05bd82cec81f209d728f0879b43f2a0bf51ae093a244f8e1cf50eeb83164e82b6c790fab882f4e3ca) (ReplayFast.packedGroup 6 0x17d5057a99d0c29da1ced0e4182a0c2d061de305f182c9c18ae42830fe687d9c2f921f3911288792c12961d4b04e98574c2fa61ed3052587e2c1666160d0ff282a04f1d222eb0be085632ce870bc934a19150c968609af362152d0ed88608b711288792c3a9609d30be985d2c3c563ca11fa087ce4f28545438fe79b10af2870a0921419010ad28716e30b6687b3410ee0a6f18508567c3c961d4b04e985f4c1496174b0f158f284c48617390f9c85fdcc5fa1d66b121c220c3e060a7d27249b722d887428328218529c29ce14ef0f9c87f342afa09111c258bea47ed15043a6c191e0c808709a711288792c13a6174b1e509eda42d4a6a02a3c1c20042cda1f3928c1824a43a52225104a58574c3ce66d82aec1c5214b6a16d838abe89eca9b0708010b368539415ca0a670fe6829b4129615d304c58a6a2a3076a831e5085d2c119609d305e98792c2d560bc92d418259c3dea4878ad41c2bd450796a83b1418259c2f9252838f7a89f1ac5070af5238150a0ec5fa7882be41c2c94d2055c838e5585aac13a60bd30b958232c4f41448385e489992f1070b393d818583c123e17770a7787e7c15ea35c523818fbf411960bd30b5582f24771d470385e49eda2f60753030400859b4affa56fd2a8154c0e2cda16e30e4182a0c2c3e0c0f057a855f440955503bffe9c80cbffa0b250b929a40e2dc66a0327018258c3cc60c430fc18594c3f86337aa701c5cac3e5609d30ae9872ac2b560c2d2e7e5a80e3c9659490aa55c80e7dfa1d3d11fe85d2c11961d47057a855f413a60bd32ffe8f5d411661e8b0b4582c9466860bd50b1682c448e317ffd845297ff6167257fd05e493bf4fbf957fd8400859b4125215290edb858dc15ea157d0a42874f4bd320882befed7bf447fa1df70a42915244d5555fd860087b8c3b5a0a413ccc831443d2a0b750469856b2c3fb1ff10f688faa48ea15efd857a93324e0294efd8400859b4adfb14e5057285ebc3dee0af50abe874f416223186a97ecf5d47ed162fd860087fc43972477cae7ec5b8c3f5a1f2d0ff1825f4479564fd8b36986f42dd978fd8b718e7a43fc636e930de5c3f617d616db3d488868281fb1e15136c879d415a96f7d860087fc4ccfa1cb93abe91df681922c4f3a648596c12b609f10b35875ac14e21e71053587fac94521d88babec30043fe26ad11ad087fbc16f61f7b047d859ac3ad61f6b05f58526c2ed61dd105e8831442ca22030b33ec259c3f86647d0b35823ac1236165b0b6d827c43ce2747d3c9e9b1f681920a653b1e5d1f618023d510f36591f63fe21e6d053587c6c16f6161d1ad08585410d24bbd04f8829c4ae921d890a75873ac158a096b05b58796c13b6763ca5dec546c16362c4f04b582dac14ca1edb0aad85cec3ef20b99056a82e0c12d215150631823742e5609d30f65586f62dc61e1d0b3e82c0c3efa16fd352e87f8c39560aab0b558274c2ba60bd30519859cc2f16172b06198774c3cda0c4306318570cce7a4f5d2b1e82fdc3bee17f1048d82c6c2cd60b6b053582deccbba173b0b0e85b746df9673d8f368259c2ace1da7369e859ac16f616fb0b0e8d6842d2a5d3d85f485f72da7b08eb048d8596c2db609f1209e9e4f66b421f7b047d875ac3ed6149b0bb595d22827b40c9053282e24ff321fa93b1edefa41731563d8ff8879b49eba0bf70efb930f42c3a0b7b0fbd859ac3ad6091b0a4d9b0f64a3209f0a61ec79b42d2a4edd0baa85b74cbba166b047582fac1236169b0fcd8868413e20a650bd8829c43ce233890f6882a44a1ba08010b2087b0415021fa10e5487d6439b216d90bc485884185a0a8d0486597763e361ddb24ee827c414e25f5ca4eec7fc43a361d6b0ff5886842f4a0b891fa7824129dbb0c013e6e827c412360b1b0b3582dac14d616fb0b9d85f7415aa0a191aec5f37614e21e7119c497d742cd60beb0b4d87e6c2a7621a1056a829943c2a50ddbfcc859a47d52152d170257d763fe21f1b12d453d763972435d0ff79ab44589e40c904f88256c14e21e710eb58ce2460a1435d86009797416f61f7b047d924a42cd61d6b0fb582fac2936176b0ee882f4418a21651052085c4469795e5d8f36858746b420be90b4a903242fba165b0b3585bead4bb166d0bc1985b4105a15ab0ed582eac88d215d305e985f4c18c6094b0425825cc3f5a148d0b0682434153a17890e6c501763d52167d0e4c82c0c2db21f58bbcec25f41605579d85d1916743dc2084705638249c9b3a17c70ba689f1c3dea17870b1499dc4c8d14d9d8b7a903e4a53a57e91d1f516762cda16e323f495474fe3a16f535f6922743c8a14c70f0b82424c93a529d0e428569418161e0b04e985f4c2e961e2b3a4e54a762cda0bf30bf98274c17a6174b0b159d276110641490f8159276df9249c90f5082684163224d0a44ecfd9467d20c2b304ec274c39563b8ebf8ec58bc3dde149705e39d47416a227c70a7a873d415ea16ef0577995d416ca17a50532872e42bee61cd268edf5b42b49751daa7692872aa3b17650b32858a44f161f1b0a4d82a6c2cd61d6b0fb585b6c17f60907054387dec390e54ed22f6950743dde149705e3928763cce57e9137a8cfa4448e15a50b158ef5417a617f30e4255076d7da66ed2bf48cfa42b4a162b049582f4c106617f30b99872148fda40f90f4b82a9c3d2209a13f3051fb6100209e1187482e1ad7db16270acb8c2843c96154b05a58274c17a608330f6985fcc121670291d1f517b62dc61e450a638785c10ce162f12e88c24457a209d305f98302c40461c8504d09e422cddb3f652d768224c89d95aed8f3687b8c3e260b232e76858742bfa6ec91ba7573b63cda08c30fbc876743ec554ed8b7a87bd43ccd44ed8f3685b8c3dc61ffd1fb28cfa414da0c6d061585f34165a09d30e5587f8c10a61f130ba187e4c3ef2179d0b0e85df43e4608e305789b822fadb16e306058282c3c1609d30ae985f4c2e961cab0bd5856ac3c56616d28b6d48b43fc5616dabe2859b282db0b250fe285f14100216e33836950b43fc6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61f38e5a87ab43cea15c8af79c30042cb61d5b0b3587dac14d61f3b052087a5415a96af38600983cc2cb61e5b0ead859ac12d61f6b0535826ec29d60bbb0e7d87cec3fea170d062e82b54296a1e951fb7583ce180240c905cc829943bd21f790b6d8276c2bb6166b05b587dac14d609bb0e7582bec2f760a410ffa87b0418ba14b50b865d5ce2d2a15fd05f48528c2fb97973852693782b2e714c527a95a5ce18021ff10ed682b543d2a0a410f58823043b124e738e9687ab4156a66738b3a8534a8ce71e6d0f718241c3ec61f23059187c4c290e1d6b0fbd85874d8e708692fd9531ce7e121f62ba39c79b43dc61f070f8982c8c3ec6150704b587b6c3ef208690fd494e4c2c395fb385cc9bece2db609073bd9c75e417f21f62b3d9c5dec3ef6096b0eb58561c290e410cb9d9c79b43dc6165b0b3582dec2df61f070f8982c8ca12208c30b0e85a542bfa5d3cb4d9dd324819239390b2d8256c2cd61d6b053587facc5b14eb38f2192b8c10f243c90ed551ace62ba7a332a99820042cda082d33998259c2ace14e70ba692f048f0255c30bd3854c43e8a1e430f49826ac3b5609d305e987dcc2de60b0b042582c34adc61f412b99c2a74182967338e5c8a3942c52091f044f9cd8c43424ed133e492744b79249910a6282d3cec6617ceaa99c575c3bae1ea7051b872e48b464ed133e4927443eae77c924c88531411ae14d73b19c741495c615c518b4856aaf4674b533c198775c3d4e1cb9276899f2493a22d4b3be4926443eae14c5046b96d4ca1a614d6bc19dd74c2c5254d30fc1820b4298a4f532234901a4110a170504d5856ac3b560a4f0b678274c2ba60bd3317e85d2c1296084b0a988f2843f5a090d0a468318aeba71f830416853149ea64469203489c4c110a170504d5856ac3b5617a70fd38274c2ba60bd30ba587f2c1296084b1e5087eb418c60b0305968570c291a1fc30fbe827f46e9e725304865534e39724ed133e492744932277c90a6296d4c9ea550d3842185714184615a50b3189aa42c154f538fc1820b4a4a6446904d588d8c12c55b53844285c142b1d4b538aeb8259c2c521f830416859b4298a4469203489c4c135615ab0ed58274c2ba60bd30ba587f2c1296084b1e5087eb44f420c63058185234110a17050aae827f4121a0c4f05679c94e2a6264fca929c7e0c4bd16253840087f4410620c31054b82a9c3d2e5ad10e5c82b84cf9249d1249487e642f32499116a59df2439520969050b85f9c102e0b450ae2874143b725b9398f0853e2d727656305e49364ca92553938afe9aba2c72725031cc150e4e397208b905d35764e3f8a61a2b6c9cc7b412e54d93bdb49d64efd263d7b3cc95964e2cda091d36495e64ed326080332945a64e2cda47110b818e12c708e1d1d23d15fa4e2cda16e304f1828b43cfa333d053691c4470961e4b04a58274c2ba60a8b0ba58262c17aa16ed3649c747418694c938b7e994a2e92714c53ad15524e100248130fe8820c4146216010a8087824152e2c333e099928c39ce49e305539ac4c12ae3ca1046582f4c2d567ea8b589c5b8c97824781040b943a4105a63c338898792c942609d30f4b872acfbc61fe3050b87cb42c46353ab889c8dd4771e1e970e5582aacfbc609d30ae98285c14660c0b049982e843ea26cd90bc85284e2dc61e4b28f18274c295a253cbe09dd04c12ae6c13af518bd5c794174138ba68739aa827178b0fc58274c2ba61cab04a58ee3a902778e313e35c04e2a761f3b0b3587dac14d60b7b0ead8b52a9fc71e4b0ea582d2c13a617d30419878cc1666090b1185877142b8a16113a745f78ebdd23e9b318482fc475a21e713cf185e94bcc579e3ba6485e6417d276c8a4f1c72e4e3c7162924ec5478e2cda1e4b1e458274c1006091d05458775468b956e38fdc9a3a410f146e38e8287be2f5c708010ea085d0411a14ae384169468ae5c70b310b089cd62c5c71e4b04a58752c13a615d30be987b4c29660b3323b15138e727262d8bc71cfda45eae1e4b04a58f284a0522aef04e98574ce7821f730e5585eac29660af335b151d8e69fa372d0616898cad6c7488118bf8aafae6c7091f16ef8263ac6c7153b0b9d859ac16d61f0705838eb448f71556384a1821e2cac71fdd26525158e2a7a5ea2bcb1c302c2c1609d305e985d2c11565228b0b1c7f341222157d17d45798e13ea7a630b4a87c8c17d266638f6a8b4a464957a6386008a824ed920a410f8d878547a5162638ff887624f6120a713a488a38413e174638b7193e8ce7e216cd0f668c284db921e4b0ea58274c2fa60a4b0f15939243e056fa38ec8820e29f47167d1ebd8220aaf470ac7049389f1a8f473f690fe68792c129609d30ae982a2c13160bd5061a5f68e46ea1d1522145b68e2cda41a30b715d68e105a31a6aad1c5f24cb4763c325e15168e925249d133e494da2d3471cb90a5c823dae3471d2d04da5468e3c864068b0d1c7cb43aa541a386298557466f55ea38b719b28c159a16cd0f6685eb43c96094b0ea58274c2ba617d3052585d2c3f161e2b059c9f922d9470bc92a515328e13a60c4313fd5528e14122ca6b251cfd94c13a50a2bc51c7b8c110e61a8b451c7ff41576080731485428e18561f0315c78f91afe470c430b7657c8e3dc61e1322f453c8e2dc61fe30f2987c0c2d4a41291fb456c8e3f061fe2b591c55c42bea21a105f585fac3fd6166b04b5875ac3e361f070f6d8746c14f656c904f8822c4985a4bb8b891c7c14c91151238b3685b8ce8460a6d06368e01cc44609d3061585cac11061f030f318258c2926155d0b8e92bc2c44716e30ba5872ac3fc61c931cb48e29ae84716e30f258752caf2209d30be985d2c39561e2b34c85408e11560962b011d01847df94023a7e1874f47dfa17f717ab53f0e4f8e30a10bfb85214d40547c3840082f643fb20821057452f0e100209e10af085d42c787153305998274c2fa61cab0ea58ee3aeb872f571f7e5570e180217f11fba8246c16361e150b3582dac14d6173b052087a543da95ec38400859b42dc6) (ReplayFast.packedGroup 6 0x1d6330a559cee3cda1ee30ed69b0ec10d2747d33ed858743d2a0b7b0bbd87dec11f6166b04b5875ac3ed6091b0b4d8596c2db6153b0e3d82a1c2dd60bdb0a4d8521c2ed61799056a87b543aca0b650bd282994142a090506029eeac299a1ca3053c9e52c3e256c3b8f36876b41732165b0aad8756c9656166b05b587dac16f6167b0f9d858742c2a0ad504ea82a54299a16c32ef959f6e3cda1dad04349d1f42c3a1e950fb8879c416f6166b0a9d871ec15aa1ed5050a85332abb70c010ff8879b43b5a0a5d0f7685a5417d24a1b0a739156c15aa153b0e9d87cec2cd6096b0fb5829ac15d61f1b0eed872ec2af616fb22f987a6c3ab675730b6285e6417321d6505b285e943f520a4123ad87dc43c421d710ad68762411ea0b750a9687b74140a614b0e3c9956a8eb71ff10f36876b42e42090506028254415461edd053c871e43b1215ad0eba854b4cab76b2b3cd45156e18021ff1050a878549936166b053582bac3e361ddb0e5d826ec3f76157b05bd85bec8be60a410bfa9d5cc2d8a5b9b0b90825443b12152d3c2d85e94ef924b2b28cd82a8cd43639c2bc2dc79b43b5a09053c8d830143dba15ad0eba874d4166a779b25959466aef37179905cc8759416ca0a79314d56e6e18021ff10f36876b43ee21e710f10875c42b5a1d89047a82dd42a5a1edd0e9a82cd4a33617990bd29da6c1409519b8ed68556c3ab60b6b0fb5859ec3e766feabb4dc759416ca729b0f2d825ac3d3678a30b3c8faa2e5370b9930a598a6e38f21f930fa487a1c3ed6099aa64dc30042d36165b0a9d871ec7e86179905cc87b54174e1d650bd2829949a360aa33c8d87dc42ee20b8d052094e243cd6096b0ef582f6c15761d51050282dd438f21535059a87d229a3716e30ed685334b5d61fc522f55e46e18020aa3048282f6c2fb61fdb04b582dac3ed61e6b0add827ac13f6147b052085fd42e4217dd350dc55d418994a1ba06585e64101a1d6505b285e9414ca488b20a582dec2ef61f7b0b35825ac3ad609070f7d8521ce615501b8bd393fac3d4d401b8f9693de2ffd70c0131e5879b2dfd714cd0f6a53faecfd61d653a6489e2acfd716e334f58539c148675eb0b3185cac115609d305e9872ac2a966deb8ff1937ae3e5a4160baf5c5b8c17861fc322f5c7f8c66f6163d2e415a7ae2e9a7de2a4f5c5c943d4e56eb0bd3822143a0a14e70fd385d348f027de2ab75d6bac3f4e170530a48539ab5d71e6d0f71876b48fd214e725958fd0c8192792b05d38759416ca17a505329f1ac14d61e6b0ab585dac2cd6096b0eb587dac2bd6091b0b4d85b6c2a7608bb0f3d853ec150e0bdb0f7d8561c290e08fb3735858742c2a0869056a8275417321f790ebc831743d2a1d4d05fc872c411621d7d1ccd872449ce61f12af35c7ab4cce56e6b8f7185a5417d27573056a87b5417321f130f0a989ac13e2618b3fcc589ae39e21c7906025f1ae180271ab0b358246c2db6153b3dd585a5417d20ad50f6a82e643c2a0a410f38827c438f20c0505ed85f6c12d60b6b044d827ace6917bab8f3694eac905609f11de89d8f2a7570c010f36872c411620a413fcc87a543bd20ad505cc8585438f2161d060291c242ef571ab8600879b415d61f1b0eed872ec2af60b7b0b7d94aac2c3a1e1d04348e7a4173276cb0ef48d24aa5570c010ff8879b43b5a1eed0b4a82fa4eae645f305cc87ea414821e71060285c84120a1c7904a882a8c3dba09f10ec4856b42a36152d0eba825acf1461e9b3595c7cd43e914b2b8b2d8796c2ab65ee90b35825ac16d60a6b057587c6c29d60b1b13c59c42af2570c010f36876b47e8640c905d3875942f4a5bcb05cc87ea410d20979053c87c34af9616952c15829c43ce20a410f35825ac3bd60bdb055d875ec3df61d5130a59d5cc3dba15ad047a560ae13e235bd0602520ae16f61f7b047d859ac3ad61f6b04758246c2936176b288555f2e3cda747d0b0e879c49d915bcb8600879b417d21de93ee598f2e3c2a16151e285f72e18021e6d0ed69cb2c2c3a1e1d0b618730c173a39e93b65872c411620a410535859ac2bd608bb0f3d87244e34576cb8b3692b2c66f616ed05e187cb478ba1f4aa565c20f4def972cb85bd85dec3ef608fb0b35825ac3ad61f6b04758246c2a7616eb0a4d85dacae9209d539a4827c2a1970c010ed692d2a81971e6d0b2d8796c2ab673b30b35825ac16d60ad305bd85bec3e0e784aa5a5c7d8c8ce60b2328a582e64e8fa1e95056a9e52c180a1e210eb89152e2b5a68a2bca5c7fc438f217f90b9082544a315514b84cc9becac2972f4f05cc5052e3cda424b0f838221c2cd6096b048382f6cc496161d05f487c8c17320a05053c87d8ac49708c336395092e3cda684b0a9d874ec2e76166b04b582dac2df6784b8e7d82c1cb615684b8600879b43dc65e8b0b0e85a5417d21f23056a82e643c2a0a4131c585d0c14f21f1305029d5cc2fb60b6b04fd58e2e3fe21f6304838541c2cd6096b0f8d8776c8be61e9b0b4382814120a1c790eb89462e3b12618b8a9687d24116a1f92af45c7b8c2c2a08c3043482e64df66166b0f8d8261ca9167d0b062e8541c3afa096b0f899d1cc2976097b05919a5caa9171cfb057d825ac16d6150704ed9deca91171e6d0535879ac2ad6176b0b35825ac3ad61f6b0a7d8241c3df61487047d96c2ee616161d0b0a9f42ae617630b0f7154c2eee521fe2b185dd5cc3e465928be85c7b8c118608690fb1831741646650b8ebe87c4a8a1716e304f18224c12fa46b2a485d8f44e21773492885d5d2413e1610b999b8e4e43e36149b0b35875ac2cb6156b0fbd8b52a8c17492933e492744c41617990f0a858544161620b8600879b4925267c924e887e64f0160ad50b4a87a547ab9780b859d9ed443ad60a290ff59d562a017153b0f9d859ac3ed60a6b05bd8756cef9177f38e5c8f35aafe7095b2f79875ac3fd60bd10ee885c442ca234bca9f9c7de4d5e61edb176a9e5cabbe71d5b2f7987dac2b621f3b3cb99abca8be71e6d0f7182dec2df61f070b0e9d5cc3e25))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e30ac285a14109e1ccf2ee387f8c10861f450f1687a4ad92f17ef0b7a9ac5ae92f4da90b715525e10ee0a6f0f779e45c2b3d5897840082204ce2d4897840085c049e2d5097b78b97c5c3e06162d131e57c5e962e16e2b78bd2ea450794f178f8082f1cf22e14a6b38bc2004290214973c8b8255ad62f14ef200b52c5e862e1e5306298baa418d94317989e85b8afa2f7a291c255745e3dc61f13280288eaaea2f1e6d0b6e9145aca2f14ab22735145e15ba1720bc8bc5bd48ac55917a70b87c84cfce41173f0b87bd44ab941178be489572fc2f09d710ff92484882d4e17a60b85f243dea47e70a4b89f1c3fba521704eb5285e2ba614b339715485eeb265880b10bc9e2c8f02149b19288b7cad82f092518435305ec82e54ed23f38799ac82f1cb93c0b5105e8fce2956bc0bdff9c15ea157d05e4940a4e02a7e9334c95005e8fce17eebff3def9c39ea29570b9697a8c65fe2ecab3f3c5bd48fcf7ae73ef35ef9ebbce63e73ef385fbc15de77a90b7758f9efbce55e73cf35f79e2dea5ea2aef3c7f748bce14f53d739579e15de15f50b775179e8dce79e78bf78275c15de16ef0b14924a4cb4e67c910d09df249322084f0e678741417925034a373c5bd4f5cf6bc1176556b9e3f2a6b930a7a873d415ea1ef5312982f24f6cd5ce7b0b687f8ad9cf08010b7e8f2f49d5208210ec85139e2cda16e329148f28412c66f670ff18770c18a616ed0b8e82c0adecf166d0b7185e0c292616ed0aae82c0af6cf4c670fee87af46b4241c905bd85dec3ef608fb0b35825ac3ad61f6b048d85bac2936176b2e338259c2ace14e7353385c14110a1fa70f539199c2f4d4e678ad28256417b15667bcb189aaacccf1fc529165199e4f1663d139a4920aad4cf16e331338278c12fa5972b133c5b8cd4065c8336f55719e397239393abe5319e2dc6450b3813872e415c27aa7308599a9c111e61a732d385e6412d27ba705a291e9cebd60a43200d91da42cc547a7a8d38227af74f16e305279a6cc2d9e15c528d38227c948e17c3041187f8c66f61cab0b1e9328acb4f165b04ad859ac3ad60a6b0f8d87fac89c551a7937f8775ac34f4ea705279a6cc2d9e17053b5353a9e110a76a78eeb8a394113d66a786009182c3cd97aa78ff79e29c854e0c4f04428575c51ca091ea153dd29c159e17050aeb9c704123d74a786009d3248192393937935e29e1802592705679d32472726f290f879cc9c189e40c93793c596c12b657f30b35875ac14d61feb05e88774429824588b993c2d142dc67927200d87f8c395616ab04e982f4c2e5608cb29149589af24f75eb2b135649eec4e0b4533138247c184679630ad29f20c178a083d0b1e8cdeaec4f46272b13c247ccc4f26ff0aeb5189e1846522704e985cac3cc6083d30a35489e2dc609b30ba5872ac2f5652291e5087f8cf9061f2d2ca39291cbf1260070fd8873a2e04f09670ab38c57493d643fb0fd39151c2f4e5f470b7187a9cdb8e14e705218598c2e5608ab04e982f4c3956160b2cec5771e178a3e2ab6e3c30042e9a47812ae193b1c2d2a1e953ff5827542a761f3b0b3587dac14d60c5b0ead9e76414814ec78600879b43daa153b0e9d85cec3e76166b04b582dac3ed60b7b0f838216c16360b070ead8eb4417e20ae30e719c31c3dda085d23009391ae18f0c010f36858743bba55d105cc57d1e2b860c230f118588c29ce337b0f0e87a9c2e9a5d470f6a85cec49fa0b6b056982c1c39c55d478f3685a543d2a161d3ff58f4a416f54547b8a39c7043d4d59478fb9857cc15720af8b8a3c539c3e1a7846b0a3d791c2c7a0bc519bd5791ea4526b450ba55391effd60ad50a9d87cec2cd61f6b062d8756c70d14a47aa238274c2e5652290fa58532c2ba617d30ef9853cc888d54478fb9857cc888f0ab90e7c5e11e3cda0c2304069bc1c9b0e5b8704349d1f42c3a0b7b0b358596c2f3209e905d385714cb0e7406adc3c30043cda1f990b2d859ac16f6161d0b0a97bcc2d027986a6c3d0e4cfa0e15c532c3c20f4c00e1e62bcc3c79b43b5a161b0f8d8316c39b60b7b0b038261c70d209b90b0e8568c3cb6155b0ead825ac16d61f6b0f6d852ec12f60b1b0b3d87cec15aa09d50a66872c44f1615790bbc827c43cca1da50b6282b14b1120b9d0478874b4bcd61cb4b783c79b414ba1eed0b4a9981cfa0e1f990b2d8756c2cd61f6b2e8387cec3c2a0ad4be83dd01c87255d078600829ac3e361cdb0520826e42fd20b990f2d8556ca336096b05b589e2c3db60a07058d9efec2af217790b6287b0acc0f1ee30fd49d01c174e43930efe857a42f32165b0b358581c619e6ae90fa98268ae80f15c53003948a43cc61f4b0b1e8280c900f15d319bd87eacc34560078b7185cac115609d305e985d2c395617ab0b158f284a2d97bfb8ff887a9cbc021cf10458956a412a21d88a1fdc79b43b5a501b2aed99aec3dd21de905d39fface8fa587b0a7398bec2cb6155b0ead92cacbde6166b05b587dac16f6167b0f9d8587415aa09d5054a853342b6216c3357958bee18021ff10f36903243aca0a652cbd82b542a761d3b0b9d859ac12d60b6b053587c6c13761fbb05bd87b6c1636167b052085874b4f617f522bd94decd8fa17710f5887622a6f75d7b332496224155a0c4caebdc7fc43af21f7905fc87ac4510e0c4ca2bddf1ecbc021ea6acbdc30043cda0a95253d859ac14d60b7b0520858743c3a39e90f5396bac39621fc525658cdeab4f715b10b6194fca94f7153b0e3d82754f8f61d4d0f535f1ee3b5a14cd3af59346c107a5aeb0f319a80c164a4e02ac3dc30043fe21ee30ffe876b4819640c904068759416ca17a505329222c82960a4105bd85dec3ef6166b04b5875ac11d616db0a9d822ec3cf60bfb28a59892c3b3615870a4d8521c15aa09d50eb185d0c3e26697305be9b1f43d8214910ec4874b4c3e566bbb39d9032c7e86179905cc820343aca0b650bd282994e8fa488b20a587a543e1a0b7b0bbd87dec2cd6096b0eb585a6c2a760907054385bac17b61d7b0a4d87b54a196) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x656f8fca82ce43cda0bc93137854142e0a088505738585c182e6c130f7a85a9c397216291de3827c412360b1b0b3582dac16f6155b17a3589becd6e54af05739a6bc3fba3ca10ba587d2c13a615d30b39875cce0de0af532875c1be2d2e52fd0a7a873d43dea1e0305018265c2d4e1cb90b14827c43a360b1b0eb582dac3fd6155b246c8774417a232a90bcc87f9c15220c110e54825a410720b250e6c5a6be2dc66ca3380a873d43dea169704cb85a9c3972162904f88746c3ad61feb246c87f9cd55f5c83379785cac115609d305e985d2c2f56162b33339d2bee0ee1fe2aa57c5e1415cd64af859c98cba895f5c83379785cac3e5609d30ae985eac2b5652533af59868c3fc56f2f8b718798c12c60bc32d9159cbebd4640611e505ecbe116e09af3c8b858ba965f4e612f515ccbe134e79170f3358cbe2cda16e33f9b87e54b29e14ed0e768520c39060a830b4187a0c3bc60b27062b87dbc173e156d0bb687e7cc69e08370bc282f24f9e21fdd276787d9c9b9e17250a5285c143b9e43cf045c85a3cbf9e3f690f258252c3a9609d30ae985f4c3da614b30e8587e2c1666616306168ea9abf9f1efd0f488fda43c961d4b04e985f4c136615730599878ac8f8617510aac85c0a879f75cf3a6485c7c4f1658cea6e7d50c42cc575cf8ff885c14110a1dcf0aa79d324589e40c913c58596cbdd2166b053582bace6926c3ca767c72e42c5258cf0b8f877d49162161f112887f341296154b0ae982f4c3f1608ab04868598c2a62170504428773cbd86154eac67c7fc4a86216630b82822143b9e154f3a648b13c46ea172d0f258d4ec13a617b10f998292c13e23c9304588960c10e1634f8a7a873d415ea1ef50b8f8587c3ece6ad10e5c99a9c2f0a0836aca7c2004c96e5a8f23479513c989e524f0f8085c9c889e14f50e7a82bd43dea0c270fe382e1cd5a21cb910d999a9aa49f0801050493c3c29020a57334796b9a989f16470b7393c3aa89f09c70b8b93c3a889f08013747827842bc21de1058485c9c188e17853609877242f9208a5055287a94170e5ab70e5c97a8c3fba3ca10ba587d2c13a615d30b3987a2c3ae63da128c78309cbf5239b11fdf85d1c3f9a1fd904018cf0aa31f418f15508fefa831f71e30fe3855f47b956e8f850493c3c14ae6b933347c5e1439cd468f8a9387e5c9e1d5a8f8b7182b342d9a08770537879bc293e169f3a478207c15ea548eba47da23ca91f17ad0f258274c2e963ca12f515a23e29ea1cf50f7a8547c3ace1cb9356899a9c2f0a0bd6a787c28241792660f392b59c3e3cda1ee305de97c8ab61f397d2a8793e24fa2d730f8b718a51c14da263d0aa58220c17a6149328115d43ed0826b92aa87de43cca1f3ca12287ce6a45079790f8400859b429ca1ce50b72855bc2ede560ea087c752c975217d32f8b878ac3e05760f8b7e93aa2ac1f1fdd395c5983e29ea1cf5057a87bd4a81e08e50ab785dbc14ce17af04379ab44397266a70bc285b5aa81f0c010f36976e4a36e6a773d3b854142e4a14a50b8282214eaee1ee504f2857943dae16670fd7831bc299e16293c0582b543fba677728fb820b43f06097d292989c4c2b560b030ae987df412961fad0596875d4171240f6a8fbc20042dc61fe30e5582aac2d5609d30ae982f4c11661e4b0615875cc3ba60b89061687eb4165a40f70eba82dd43efa0a910f2882c0c161e08390fec855642cfa1e4919bd874c411d20a80a07bc7fc439760abb0b35825ac17d6089b1f4359dde3e5a0bc329bb8754c2f564b7784e98792c82c153778fbe85bf4161e0a25246c87ba459a230cebabbded9c11ce0c370f0f87c7c179e1d4f33e4858a443420beb0bf587fac2cd6096b0eb582bac3e3614eb0e8d9242af4ef5ab7335b971dad4ef09650e5c8599c11ce7b66b13bc20043e5a0bc31aef571de9bd616e3383b87f8c395616ab04e982f4c2e5608cb3af5948a2e0ef08010b36820b43f0608090e6285694d36e09630b9587cac13a615d30f6987fcc2e961ecb0a598742c3f1615ab0f499d68c180616ed1d1387f0c3a620a810a4a88d0ad36f1e031e508af2ca4a551b78b5b855dc3aae09a70edb85edcd5a217852b5bc72e4cd4d66b786058582ce56e1e0aad5bc792c2a961d4b395bc274c17a617d30ba5872ac11561e2b2273532de3e5a1facba5bc20043a820c14b25bc5ddc29de09af0acf8529c39de179f042f96b9c2f0a0a36bf9bdc15c912e5497050499cdc2eee6c96b39bc59b4926e1fdd2ce4854f4107a163d04db857bc17de0baf05e485bb42e9608cb04e982f4c18161e4b04d585aacab2d4937ad2b826dc2bde0bef05d7876bc179270150577876b4101a5ea30a7a873d4a9da16ef0e5c92744925267c92feb854142e0a088504eb8733c109e162910d082fac3fd6166b0eb587c6c3a360a7b31e89ac8c3e995fd78b3685b8c97ae0c2b0b158274c17a6174b0e55822ac9db14bd78b719775c13c6082d0fc1911a412c55dd7a6eb85e1413ad4dd78b3685b8c8eae565728ab93b5c2e5608ab04e982f4c2e96160b0b76859f416060953135553b5e3cda16e304b18798cdb2e0a4306219b68c2f8616530ba587d2c109e0b030e678274c2ba630650605856cc3ae615a504ac91f0c2e1e1ee905128766410d21fa90b0e8fa0429ba166b1d6782facefe547578f36829742c3a73573af58798ae6af1e6d0b7185cac115609d305e9872ac2c161fe3374b8770c3b3a56673a4b87664178a5e610b875455e2cda1cab0b558274c17a6172b04659fc8c12c556578b7187f8c66f64ca30e555695e2dea0bc9392b5295e2d267596b92bdbaa4fd5152578b719e45ce9520bc90a458722c13a60bd30e558552c2c560a6d06368220c15264f22b82bc59b42dc614ed0e768520c39060a830b4187a0c3bc60b27062b87dbc173e156d0bb68578c3f3e1def0b7a854f417924570b6cbc26dc3b5e44e6bacbc25f46bc15597a43c873d415ea54ed0f0185bbc15de1cb9249492744cf926e970a829ea5add2f2d4b24c89df242e1e1ccf366c8213af52f) (ReplayFast.packedGroup 6 0x7cf10fca873d415ea08011aef82eb46835cb818400859b5c10208e50a7285b9415da1f17048082c043eda1ef70b9c874f4290a85810ed785bd4e952148b0e458274c17a6154b05e48b01b0b031f954cc07e6062dc61cab115e9aae33303d1810bd782bd47a4eb18105e49425b63030bc92d87746061792e180c8c0c3144ef11e181df4087e0c105a096333b4858337d031ff10b71bc2043fc61cab04e9828cc3b66178b0f2585cac3cc609630ae182e0c1486178f1fb4873d43dea086f05338308c119e0a8520b082eb43c1a0b890a9885b5c3b4216290f4c85a6439520969387e859ac3e363f4f3c487520676023cd70ab287c6c2936166b0eb585b6c15b626c2cc40c58a43c9a1571214f87854f43df08185e187cb4551e278f0f31782061002166d7380824a42a5216370b9c874f4290a5d830ed987ecc13a617d30e55852acde5de7018604a6c034e031cfd05b485f630e031ea90b3e8236376031d852f0076c06ae66166ccd80c20050a021fd10418828c43bce1d3d0a42a3403260316330ed078c062cda162b05e985ecc11561e990b4c8258c3cc61c9d0bae881eb1a0316e310279720c3fc66f2f041687e0c51d61f2ac280c2f25b201f901850a82934b9ddd901d48082bd4ca1e5ea2d480d20fdc20262ef201185bd43dea559f0ed37840616a29e0105f385ce43a7a14856f00d03e4847d9e01b51f87e54c57e15050b5285c94294a170504428521480465db904fb8283c2eae1df70e7b853dc29ea1cf50b148793417eedc011e50820f42c7a0a0334db87e8c900e1f4aee00d8dfd200269a3047b9e02c9da24de51d808794528030beb0bf58206c2cd6096b05b587c6c2b3608db0e6d8776c2c0e1f070a75858ec18b2633ec800c2e24d7fde0018bd28219476020beb0bf58206c2cd6096b05b587c6c2b361f070f4d858ec99696bff8ff8995fcfbfe17a50b128abc476017dff8ff8879b4c1fe16510628930b43b1253890f8d8226c29360a9b0f0a859ac12d61d6b0fb5823ac17d6153b0ac387dec390e1ec11d80829a416ca161d052e85a5415aa1cdd0a6e830b43dc61fad059687cb429a61f1304498cdec2cfa0c4313899e3f4160560ff860087fc43da20beb0ff5859ac3ad60a6b0f8d8746c3b120a7104f8854c4396279e12dba58dfe18221f110448958fcff3266bf273f919fccaff16e30f258252c3a9609d30ae985f4c2e961cab0bd5856ac3c5666672e73539fe3fe217a50b1290e243b11467f8ff8901fc3b1233890f8d8226c13821e950b35825ac123616eb055d827c42e42153104b482024e6b2500d045982cb413a671bf047a501fe180208c9061687eb4165a29070ae4859ac3b360b9b0bcd8246c12d61d6b05b5827c43cd61eeb0f5d854c41482735904e087a5411661721047a8274c12d271bf8fbe878cc2ae66fa2a0dfd9f24871262d905f5859ac520e0c2d304f59afe180269a3047b99f249bca0a41062c87fa4bf8962bfb39f8f284107a174b0fa58232c13a615d305e99808c18161e4b0b958222c2c9616ab0e7a8540cefde62770f9682f0c3f5a0c0d0b3159cfe847e16e30f9287294d82609030b01912baa67f1ea919a258cfe18021e6d0f71828947d020c390f1c85a043e221e15040c82ff440e2161d0f899b464f87e0ad50b3a890e2bc7f0b690e7e88aa4d399763fa31f879b2ac7f165106288ce228c7f1695056a8537411e96a3fbc8b857dc2e721d3d0a42908fe8b3e4022be1fc7b8c172609930fb2530fe3b661fb304e985f4c2e961cab328b560fe29727cef0b87520fed8260c010f36853d439ea16f50f7a9d67c13ee080f050782f9c2bee17570efb82fdc3b4e162932af85a043c2a1f113eaf9eb7c12ca0ba52d4c93b4476022e210b4a8587417d617eb0ece87a742cd6096b121c853ac3cea0a750f60853c43e627490bd6fc7fc43cda7f1f0bd89bd7c3fba5f5f0a9c874e4b5324ed11d809cc7c4af608f70b4a8587417d659690f2887a742cd61ec9121c859d459f55f5fb35b95d7adebf55c304ea87cc4f131575fa1af85454b9066f2f3bf785cac3e5a0bc304e98292c3b19435fb6cf9ca62fabf15050442853dcba3e1cb10b4a9fa62cabf0c013d0f9797c2a0a17050442873dc29ee7f990f38822c456655e5f84069597c167266b7282f5597e18021ff104b28319429e2599f3c0599f2476024389052082fac2fd61e950638859ac12d61cd50ec4872ec2af655fd0f4d822449791505fa5cf87f74794271e30ba58232cd34609d305e985cac2d567b9fbbf787f1417865e46a5cfc3004bb3e0a410f4a825c4db3e551eaecfd9f24db3f69a326cfdaabc2dc5759f8b9c9567e3a7a148522cfd6adccd6e6feeaccfc30043cda1ee31d8099f24f5b20beb052087a142cd60b950628825c413761fbb0b03956a42fea79890fc6877742ea61ea2a14fc30046e0e74690a9d85cec12ca166b05b5886ecf4b20a6b058d9607ca31217f0a84fc5f34c13f0b2d0fd65027e3d3a21b0bf8fc7fc4b7de601f05f887cc42cd61d1b0f8d875ac3b121feb0b2887b42e63f267b0b28831446712596912bd5747e79021cb10534886c4ab85551f8600879b43b5a7bb933e48ec0414820beb0628831c45312166b052e853743976157b28ab823d480b277eebd0fc30043cda57ef052087a5418a2601f0b3582bac16f6581f04b29eee4f01675170e6a856742c39581f85f882c6c16d6173b377787b52c03f0beb048d8ec0412ca0bf0b7f7d720c9bd677efba5785b8aafdf0a6b33e4859ac12ca2570adf7c30043cda15f1048d8546c3a360b1b0b35825ac3ad60b6b053582dec29d61feb0b9d8ec046dfa0965377785a543d2a161d052087c44da316eef8600879b439aa159d0f0a85874148216dd06288b62295df0af50b9c874f4f6d162ef8b9c87ce43b4d7cefb63c98f32b9df0c010ff88dc1c2a761d3b059d9e02c2cd6096b0eb5875942f4a0a65053587c6c3d361feb35dc5bdbe18021ff10a8c992bc108217d10b18878c412621f8704f38545c3e2e0b97042b8595c3cae155732b79e45c392d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb396f08674462e0a088504e7bd4443c9d8d11bc8b827bbea231ffd3609853d439ea0af50f7a8747c183e0b670e5c858a5e22240c91ad085af42eaa6c58f888c30042cb6095b0b35875ac14d61feb0ee882f4418a250d0ef08e08443fba1d3d1e50854f43fee174b0465827bc13a60bd306058792c2e5616ab05e4921e439ea0af50f7a8747c16ce1cb9490885f5ba4230b9d05be648462f0a162937949ee7c391d821185e49c054b56e66b7289185bd4dfddac118a8c82f24e02ade00fa08dbdbc2c12e010ea08c5f243dea3dfb0436690462e9608cb0a658732c13a60bd30be9820cc3b6616730e79831cc29e61fd32e7c64047afc21c98f008c2825908217770a7787e7c12ae14a70e7785e7c10be15570b0785ce41792dbe0ebf0c20042cda1d1905e087da43b4216ed04a09558bb7c399a10a8285c94294a0b050f828efec146e0b4f7f708fbf45ff61f190b8c85d2c3e9608cb04e98574c17a616730f25875cc2d56a5e1048f82bd59881a5e1fcf08227c39ea75c2fcf0c27d4771e1ef50f018280c29ce16297000be38595421cd904c78304543c30839054882e24c1fdfee1ecd094a0c29ce162913e3853d439ea16f5044f85fbdc002080d6e70b6b84185abae0c370c25ac3af6454add70d32dd89c1dae18b3685b8c3c961d4b32bf8274c2fa6098f0ba5872ac2f561e2b59e087f8c3efa1f2d3e16773862dc609e30416825f589c21d4b32bf85f4c131e1e2b59e087df41605c4e18fd682cb571c1f8e1854aa620371c31dad05c4a6d841126097d4fd0a6f042e961ccb0b358274c10660beb048d85b6c3cf60c2b04d587f4c760266590e9682c0c80d20a6504c787df41706fda12616958fc13e20b790bfc8cd3b36c308010f3685b8c3fc61cab055585aac13a615d305e9822cc3b6616730eb982cac3ba6ce4105408270552c2098f59e0852e473621dfd2768906fc2fd67feb0b0e87c443962096b05348a28352c31d6970b0983fc18221f1119c49fe6480fde161840087fc42cda1e6d0548930b42ca2563f041c87624a7121f7d06018e7a439fa1f1b044d8526c3c2a1e1d299f87aa41246166b04b5875ac2f120a990475854ec17b60abb0fbd8797c2f821ec10b0e85f7c2d2a0c3f056a875d416be163f0e6e85b7415be0a0504af87ffc14f2093f0bff874fc2bfe1f3f0f7f852fc29fe16bf0bbf856fc2f7e087f0e3f859fc861a1d7f0faf87dfc2e6a408ccfd0c79b43ffa1dad0449825f53782166b047582fac123608bb0f3d82fecccb21d2d04c7be68413a61ed37ed0930b42ca20c512b1f94e243c2a09b50f6085e7416f9fda1840087b4418221f113fcc827c480fe15311ccd8792413821cb3054085f4c2d5209730e6c7e686185609ab30b676686e02a091eccd0f12851342091f057aab103134391a10a7387bd47bf60c6cc8d0c2d453d42089f0e7aafa83034317ef17fd903e37d4332ff1f7e89f1b3d4315f55b508fbf496ee174ac750c762411222c78db50d03e42fde0a370b14b0285794208c5515082f143f8a17cf04c787a15954314b90f2892364f0164ed126f2a50044cf5a2a18ad28242c10660b4b20b06f28682c216e30f258752c169609d30be9820cc2e961cab0f158242d7e421fe2e250c2cb4115a9c410a7a873d415ea16f50f7a82eb4113e091f0bf78539d25820a370b14bfc8381430a957c80a3103fe431f2d5b906fc86298a097d0ad282c0c138a1f7d38d6acf04131db7218b7182e24118af3210f698774c13a60bd30605830ac2d5615a50ff1827157042779cf990c5b8d078209c55c10bb4843b6617b304e982f4c3956162b3bce87f8bda4308010b71a388412fa167d0ff18cdec39560aab0b5587aac13a615d305e985f4c2ce61cf30499875cc3be6080b0479829cc5d865cf90b4c8e4ac39320ab927ac82a043cb2a7011aa18788c18498e21840085b8c16060c2b051589c4c13a615d305c1821cc3ee61ff30ba587b2c39561e7305798742c3f165cf90ff182d3cabd208934e1085a643d3224f31715670861002166d5d608e4ac39320a810e5487aa5b60217c144a085bb43c1a148d046e6e0862dc61f7d0601acf04131e15c50aec9c6b413b217cf0ba58232c3d0a09d305e9876cc2ce609ab0b55872645c6614d90ff1872a4169e0c11044987a4c17069bc10b3582face1fa4c2d0f6866f063fe21f1b0acd87c1c3b12165157206cf0629721e51246c9379417d60c593d2460f062cda16e30ad28302c1416160b0f058242cde0a09d30ae982f4c2fa6083305a7957a43c661f730af985d2c3f961cab0f3985ecc3c560b4b055c87f8c1126097d0581b2b049eb2bac132428ada42f9e1ea9700085bb4bc7e098f0a5c8794491b241bf05f5872c42cd61f1b31316eb0610021d1905e0873642a220a80e560c59b42d32484905ae827f3a58340510b7664b063fba3efd049e8780c2e961f4b04658732c13a615d305e9820cc11661db30b398302c2a16178b04d5830cc1266080b063985aac3fa60b890b7187c343e5a1fe30449873142b4a1e9304e282e0c146e16290f2182d3cabd2fc41040087ff59c820c1505408270449e6ed41044c885dc448a08590ae285f3dfa82166b05f5854ec11760bfb0f68930b42ca270fd29c4829a416fa40fcfea0c7c6c520e35390e589898bda8314990e54a2504e6b21e0d060882235ec820a91432087b4417d61feb0b35875ac39762907059d87854ec7d89418ff8854c42f1270fd0a6c859ac10b21f1b0acd87c1c2b8a1d891a9c85f3d5c830a712e8b739063a62151139ac7d90610020a0d0e469cd642a220a811279858830c830a9105c8857143db217cf0a6c830443da20beb0b3587c6c2b361cdb0eed8581c520e207131317f106f132bc418f6a8dd04ba8d9c4193e3951e47df9ac41bdb4b31068a1e3efcc620c539c2c521e4d4c4090a7c2f9e1e152ccf9e87c12ca14b904b88263c8a321fdd3e77721062cda16e365c0853b439060a830b4182c9c2ada176d060785ce43a7a1485053185cac3e5609d30ae987c2c14961d0b0fc582f249f72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1553275987f8b65e30a330ed9873ccfdcafcf16178c563cc79a1e0efe78c2d1548220aa90e4c9cd15afc2090ee678c5b8c159a16cd0bf18589c2b2e0877053782a7c2fee173942b887f746b820b7b0fbd823ec2cd61d6b0fb582fac123609070a4d85dac17ae174d13c5aec0417e217f131e88593c2f6215311cfd87b3da8221d676eb8853d4498214b905a282aa4291e15c50ab4872643b660bb304e98574c3ee615f3057995b8c8dc60b830ae19d423bae317ad0f258252c2a9609d30ae982f4c3da608730fb9879cc15e617b34a38615c7ece2d4110eb3a59c429ea1cf5057a8547c103e0bd758b8c30042e9a16297e20af1049d126f992ae1822442a760bf10f9887b442cd61e2114f97d9c63e0a0bd730a48593b2ce38a71055287a9417ae174d25e08593c2f5a1e4b04e985d2c68d24534c538cc2843c96094b0aa58274c2ba60bd30f69821cc3ee6174b0f3982bcc2f66346905eb85d349782164f0f82a51c6168a5cf8f238c5b8c2a321f850f5eaf645ea6217d575d882b342d9a1ecd053782a7d20e20b397fd8641c629ea1cf50f7a8547cad6e1d66ffd8c5eb412961d4b0ae985f4c3a161f8b0599878ac1792166d436885d34c42e49e3319c8759cf5c60c151e13888f3d76308010b71accc59d6215390e5c822e58b6209e10af08778416120b2705c385d1c2f924bc30a99874cc13a615d30ab9872ac3ce6e5b19e5e9f3643fc5c5b18504b2cc42f92166d0b71bc6c429da1c830b41855b47435f1b18400859b5f06209290e9482db411da093715778fda48d52154b25d482f4cd051ceb18b36a12c416a20bf532d399a9c43fa610b0bcc825a5a5620a0941a882ce56562156d0bb69f3c546a2171ed958c735d7ea1d2b1840085c043e0215e10ef082f84164e83310ba382ce43dfa17d90ab9875cc2ee609d30ae9820cc18561f4b05c58daf30963a8b1058482c9c170e17c90f9c9968b5163166d059c82825966217c96058855b42eda6d393e78702c61002ab3157989ae4c12020b011f7b7bcc613a6f980d798c59b416da08ed7fc89885c97821d371fb48552c17a617cb0b9e9c7649fc6ed313ef185cdb5663174d7fc872cc63ece09a705339ae4b666314f50e7a87bd59a628331059caf4c306630b872b5b8309b7a630a09769895adde0a1ed318bdb821bcb5cdcd318fb395adc2e3df531c018854e4397208b95418be4c415ea1ef504b37e4c7126217c90fb38269c14ce0b8704339ae4b1263a631040085b8c13c215e10ef082c24164e1fc705c385d1c2ea2157d0a99874cc13a615d30ab9872ac3ce63cbd1f02853634c63166d0b7182825a86214ed0e768720c150616830f418315c2ada176d0af18587c8ae21f670abe90ae42e7a09113dd482f2c13a615d305458262c17aa1fcd0f1a750c61002166d7c18824a43a52b1d10edb7e0c610026b93048082c047dee0a66d418c5b8c159a09cd040f8759c15ea17c90abe8244443ba30a0c018f6b4429ea0b39536898ec503a286d1310b82fc42fe217b10a9882f241002e3d10b8087c0413c215e105f082c242e121fc76fc887f343bea0a6d15eeb5d44184de3d18b71b97442d9a1ecd043b829bc103e30a17b288792c2a3e09d313e58c6a414960a7d78c8797461412b9d10bd782a5c3b6e4812dce8c20042cda91d135c9824a43a5294d10efaac74655de6d8304d3647461002166d0a7285b9540a181d18b3685b8c390616830b0f820dcc42e17f10a9887f34121a1f8b0ae98252c6479a6d18ba6820dd0da30c4705eb8735dff21dad18504aa545eaa2835173a8bdd4501a20b394a68b3d453ea208010b3689f2c3cfaacd135c98739415ca2c8ad668c20042bc20be105c392f0c750e2f4aca68c59b42dc60b6d047685edc3b6e645113e58792c2a961d4b0f3e8274c17a617d30e5585f2c3c561fe30b9e93e2301a30b511472afd46188e0b3966a867d462f5e1fc7054b9204b9ea3086f06139ae4beea31cf5057a87fbbaea3172d0b8a8d21bcea3166d0b71853b439da1c83054185a0c3d060b27062b855b42eda15e30b8f873d41672457151a8c5cf4585617cac1a8c77242f9209a56828b3544106e28e50fb373547ff2228e578287d5462dc60acd0b668273410ee0a9f0a8f8207c39eae1510be482f5c51ca1d66d4a8c5b8d14a216cd0f668207c15eaf65105eb7854610da094b0ea58574c2fa6098b0f1582ce42afa3f4123889964cdb91f651860085d34c42e28ab31d88759c17e217f10be485ec46a7615c31b988b60c60c21f98c528c59b42dc6b8510a76873b439060a830b4187a0c164e0c570ab68587c15ea0b39041b85d34c42e4bc114558553c3ece1fcd0be4829b4af6222eadc28e01443b9217c904d2b4145ff2228ab7828c299c134e5ae6e828ca1dc170e20e5062368146a8261fcd0f06601461672b790ffc8c5b5c3aae5ae6efc8c200413c215e10fe382e1c15ea63c30ba86de4777221fc7057a889443f9a157d04a5881a46785bb918b36b4e4416da08ed0edb82bd42afa24a7269c9aea3a72308010b3696b9c29ca0ae50bd782bd4e7b1bd918ff8873343c4e1d970a3b85cbc2cde1e9f0e44aa6442e9a17d6f2c8c79b4ffd6161d062885dec12d668a2ecc8c79b43ffa6c590b0e6a6462fae0bc9059cac643e323366718216c646101a9190e8c8d8e4c63f99191e54882d9c3dea8190e0c8fba44f8018191f7488bd5c4f8e5029120b67a46c5c63f68f748c7f342dc60a6d28149eda43c961d4b3f498274c2fa61e330e5582ccc3fc64c9331c9820243c2274e8e548c72e42c5282910a7a877d417ea1d1f060f855f4709582918600879b4784227210520829ac2cd6165b0a9d95664608217990f6a82f74e8f9a4918ff887b8de8221ccd0ae682f343c4e1d970bcb851dc2e5e166f04b78727c3d3e099f05098767d1a22e3110ffba4c44179217d70bc282ce5bc22170504428273c3c9e6c130a7a873d415ea1ef50e8f8307c16ce1cb90b148b985e2220bd1206487c44b0b1931185e4a0c43c62317390e9e85215582183118beb85e153a22) (ReplayFast.packedGroup 6 0x1fad058282cb429ae0b230f128821b98d30c010f3685b8c73d21fe30f0e87aa439560aab0b0e8274c2ba616950f2582b2c1116164b056a877943c2a169d052082e0c138291810fb187254165a15c30fd6830342d19afa9840085b8da552a9a91cf487f8c3c3a1ea90e5585aac13a60bd30ed9859cc3ba6e3a90a529a7343d3237cb0b6c8d0243c8208d8f1d4c2004a67e1f59060885b6415321e410540827041712b5a90b28820a43da1b5a98ff8879b4beba1d8929c4859ac29361e150a9d875ac15aa1f7b130d6a6a6112614c50416a46a411ae1f052f82646a617121ff10b3693474cafe1fad058282cb429ae7b095d5485bb42e9609d30459859cc13561e935354fe324170616514b448762375531e1d0f549d24c2c861dab138982f4dc55216cb556474aa616ca176510d078aa63cda4cad33d9859ac2c3a153b39e4772a7e392147d04be859f5615216e30b9285f143f8a1fe319bd872ac15560b6904e98574c3b6609330eb9872642d321e5927aca9c036153166d4be4aeca42dda337b0ba587d2c29961ccb04e98574c2fa608330459876cc39e609330eb987eac29e61fd34c24b2b243cb26ce6dd94c5b8c14ba0b6976e48235d5f9214a505828535db05208c932bf822b5c452d5290ab9875cc16e609d30ae985f4c18561f4b0555831aca2d9d5298b7187b8c10720bd90548826443cb281290ff18214c3e2617430f86995fc14461fad0ea985f3410d60bd30ae5b30a3025308010f36872ac155616ab04e98574c17a61db30a8585e2c3c96152b04e58774c1532154305409d2dc12820b0d0be687c35c452cc290461858743ef621016dc4788a63e0e14870e43859ac3ad61f6b0b4d855ac153639395b04730a675a2b4291a1eb6e2368531ee30ed68570c164608dd0f89854542d8a86e13c51760a62dc60c2d32bf87eb43e5a1fe30e5582aac2d5609d30ae982f4c11661db30499875cc3ba6cac90f2c82f635f9369cd04e9855cc17b24e670f2c8ada32f930c010f3682fac2fd61feb0b35825ac3ad60a6b05bd87c1c39f60b3b0e838eb451b920a5d05b4858742c2a0ad50f4a829055b9208d776e4c7c145ed1adc98461829a418b98dc98b3687b8c2dda337b0fa58214c3e5a15d30f8987eac3aa615c30fb185d0c11ae1f0505a2a9043e393166d0581830ac1456162b0f158274c2ba60bd30be987b4c3c6615730fb985d2c3d961cab0bd5852cc3ce60af30ad585ecc3c16f749716485bb43d52080965646ab263bca169ce564c20059c820a810eb4820e49eb20a98f164c20042dc60a5d05b4820e417b20a9147a485294160a1f050a6b8235d9192f8c90ff1a61243b220c21051182373f1930893041687a4c170696891c9caba2391931e6d05f587fac2cd61d6b05bd87c1c16761d070b0e8eb442c2a08c30fb182b542b861515046e63d26599615a4fba4c20042cda16e3059285c942b8a1fc50616b7fc429ae1fe313898235d9c8208933ad182e0c150216ed4b44875a4727235390b4caba242f820beb0ff5823742cd61d6b0ae187c1c3a0e4f10eaa4c780c14060a3d049eaea253292f9498f4b82a5d62e21ce6cca4c59b42dc6c1490bd78575c2dda174d25e085d2c119692890627705261792aa490b36821bc3bae16ed0ba692f042c52174b0a659be64149e09d30be985fc43e0a0b4505549b1e439e614f30a988d8f35493166d58b885b5c2dda174b0fa58274c2ba608b30b398302c2a16178b0f25854ac13561d7342c4bae25d09208c50616b39042b4a0c150f8287c642a861cd90bc482c33309308c977c47a126112614c5041687a4c2b4a0b83058287c642e3214d70e6c820e52d120c1105488e4e43da1ef898f718214c395a1d530ae1b6e243e360a9b0b3587dac120e1c871d68a4e243e25db898ff88e4e51d41eb8985f587fac2cd61d6b0f838741c75a2dd88c9c4c588c3ec616b905c185d0c11ae1f051add776263dc608c50616856943f5a0b050f968535c66f608930f4987c4c17064c90c2c4c7b8c164a15c50fe2830b429ae337b044992b8c3d2608d705c1a5a2472723539574482fac3fd6166b0eb587c1c3a0eac88d744c7b441822224539ac872a42a62cc88cb44c7b8c3e360a9b0b3587dac120eec88dd44c59b42dc61ea7053385d34978216ed0bd385d2c119692898f8282d1413a60bd30605826ac2d564ae305e494c2bd9131c875644ceb4498e5cc898f718e4e479ae70fd05b2829942cd61f790f8387b6c3e26096b05918541c3ec5e8898edb8269d911317b758b88755be113154d31b18b193a11308010b3687f746b820b7b0bbd87dec11f6166b04b5875ac3ed60beb048d8766c293614870bb5bd424125215290e94822dc3b6e09a70bdb93b44727214b9049bb0c2439320b050eab85cdc2e9a63d0e184c5b8c3b660bb304e98574c2ae61cab0f39885dcec1e1fe2fa84e9fc42dae0a090e73ae423ca13166d0b7185694bc7e14c535e66e42618021ff10eeb8575c3d4e4ed11c9c85e9429721f5705e4a6824294a0b0532bf8535c17120c2d0ec487eb42ca20b2d0f68bffc42b91b609860087fc4119208ad0ec487eb4112217cd0f68b9fc4c3f99a09be778535ca25a08010b3685b8c164a1fc56ff8aa0243fc6542d0e5582aac2d5609d30ae982f4c3b6616730615875cc3ba608cb202ea5fc42dda1d3105b482a04393216990ae0879654e01a809860087fc43dc608930f8982e243b1216510f5687b4499b2fff18f88875c41481dff18b7182aa5482265450ff1825f4105a1e431389a5fc6e35a0b02f3f8c3144ac91a7f18ba689e2d76020bf10bf898f442f6215311cfdab7c414ce086f0bc78233cccb21d0f05a282aa42b8a15690e4c85ecc17a6160b1db46b7c62dc6a1f10bd387e9c154e086705e482d141552a411378288c2d73e30bc558f88274c10e61cab0ff19a654db264ae2d8f8c28cc3b661cf3480892a2343e308010504893042972d6f106188285c2fce081705a2857142ad25b93236c75bc61792b2f104e9872ac2dc6c2f105a282aa48a6a6f050ad2830b43f5a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e390b1ba02e43e42226f2910702e661863730c05ce924417461f85589c82ce59e726b1104d373ce616a21cb91253820247ed21e4b0aa58274c17a61e330ab982a2c3b1616330e4585685fa727da30441879542f6ef13925d4824dc8b460be50edb7f4e63fba0c2d7c9c85edc3b22b5390edb82f942afa47a2da9cd168c93a267c92768824dc932242d90eec7e4e62e5a1d15052a82f943baa34870bda87bf42b21f139a52b85b8b6273e47104db744e629ea1cf5057a85bd43dea17b70edb826dc134e9e39857096b4549221f852b5b638e62a321739751c85bd43dea09b704d3be8e439c21d56fd1ce92441746b0d904228755bd4731d57601c85414294a1485058287c142eee17370e9b91fa4136e0b3d37e49d65c2dc62aef125387c0dc0721e4b04a58274c2ba61f330525872ac3f161d2b0ff18550c3ca60c530bac82024185a1789043882c3410aa1d8cf01cc29b414921758e01ceb9643a7a3bb3059e85ddc136eb5d90f909f4a45a8e17b2fbecc2f5c2eae08d717598735c39ce16d7062385ce597b2ebd911fd87a9bd7b30b5136349745397b31ef50f5397454147a093d1a348780c2e9609d30f25826ad7bb30c2d0fd687cb466f61f450f2187a4b1bb3174b23ca8232b6bb3ccf1586c87bdc2c6e1d470ef382bdc181e247705e4b3b6416723f6917ab8abbc494e1e4b04a58274c2ba61f730e5585eac29660af31d749ad8c3fba65810bab73b6629ea1cf5057a87bd417ee1df70ed39be641672f8d90eb29a68df9b217576a2cac5c429ee35c10e8287dec11f61cf70eb587dac2936176b31e87f3662eaed45958b8853dc3fba35c105a287dec11f64d1d0eb587dac2b8a149b0bb598f4439edf8d9bc0599f249da26a88cc6cc241cef320b06d46cc20b480d1c8d9b33387f8c298a616cd86cc59b42dc6173972ac853b439060a830b4187a0c2ada176d51ac853d439ea0af50f7a8587c3ecec35937cc820dda8b216290aa787c146b761cf30f79827cc13a617d3041987c2c1496170b06258a26b46b3835961acc5d34106d8359eeac82f247435bd5996cd8d6ebbab30bc9041bb51642a9e1fcd05368252c2ba61f8b059882433cab3c05942ac69566a8f23468e2acc2cc43b7185598400859b59cb209290a94878043a020bc90eab85d35a8b21d370f828fda41296154b0ae982f4c296616330bd99cb8c7585ae59a778872639cb398590400859b4141244830f638240416021f6d0b6b85d35a8b2178f05a282aa4f21e0bc91fb4a89642a964ef105e9a4c043d31a2599fb48792c9de23d7b38ec9b76413a61c990f8193f8c2b4a09b30aec85ba3a8b34bc13cf88d70416f61f7b0b35875ac1236149b3de0661663d4a0b050f82a41644cca174f0e6b91fa43b1d90598b6b85e3c8fd208cee02cc200429ea1cf5057a87bd5753217010f80827842bc21de1058487f1c170e0c2772cc87f746b820b7b0fbd823ec9da2166b0eb587dac3aca14b9048d8526c2ed617476ecc87c1450ee0c475d8087d1bbb33a59905528a1dc188ebb0131e887d1c118e0aa90ab48e5c3cb33b1710623696662dc6f1990ba587d2c119609d30ae982f4c2ce61d730b55b96c3e33316e31a34b3a64164a1fc5774c825f42cfa1fe319bd82aac4962a700f74cc536473c297f0e74cc59b4bc7e16ed4380859cc3ce609d30ae9872ac14160a2b72846ea67a112d29904978219c3a5eb1710e6b62a6613aa1ed50b0a9751ba533a8e905e4a1ba54e32156704b38269c14ce0ba70f53a63a42e9a4bc10f8282d141552f0990fd382894663663091d68abc644f161f1b0b35854ec120e1ed512449751be13390990ad28b9a4f129909985e2a7c64147a093d1a348cdec2e9633cb257167c66de0aa411738c6bc6666360bf10f389e98c2d2a1f23040c9998bce33b9f10b7169c678dd2ae196d8c8775d1c32088eed8cc79b43dc6f61958b8827143eae14b90f289e02c9da2c919332cacf04faaa0beb0bf58206c17fa1dfd0b35825ac16d6161d0f838fa042976163b0b0a8eb443e261f11056a87d94f87e16750bc987ad392331e6d1c9c820a43e36089b0e4d859ac12d60b6b05f58536c3eb609d1062c9e0546711ae198aeb87c3d1c3314b914727d8662dc6f08958b887d5c2dae14b90f2893b457832cfe91a3485d2c3e9608cb04e98574c17a60c0b0fd585aac2b4a0b450a628235d0bd21fe2de0cc79b43dc60b050f828535c11ae0a25440c9996567820beb0bf582ff43bfa166b04b5858743e0e3e810e7d85854ca16adc8c40cce4e410521f1b044d8726c2cd6096b05b582fac29b61f5b04e88316467121fe92d4873fa6118a166d0b718569418160a0b0b058782cde0a09d30ae982f4c2fa608d70f6987dcc2be6174b0e5585eac2b5617b30f1582ae50bd21fe30449825f4105a75a3203482c0c2dda0b830fbe82d74c90a14d70512a5a247272b3c0c2f4c7b8c10a61f2d7d7487e942cca39390414828a43e36089b0e4d82a6c2cd6096b05b587dac17d60c1b0a6d87d6c390e09d1062c87c4c3e2233892d4885d0c3b621fe96a4071ba791121db6c374fe524154dfae9d8b88235c3eae66590a5c8794417d61feb040d93794b572166b0eb582dac18b208db0b0387c1c3a0e163b1d68879b43dc608530f8985d0c2d8a1f630fb28570c144a1d530ed187df43bba1638cc74c7a9cc29217a6d474c2b65d112d5497fb482a9c14ce0bc90f5385d349782eb690bd37fda7f292a7690bd78575c2e9a4bc1062787c14168a6f0505e485694f9def368d3b4c2f2566d2086f0eeb9c35497820a4f75b4c7c14168a6c7945b4d3475e6d31fc56ff86cda63fe216e358b885b5db9521f7d0b7e8300c39fae66904e282c942e4a15c504ec9c6b5bfe214d70ba58232c11ae0b8906168274c17a608b30ed9859cc2a16178b0f25830ac135616ab0a6c901743fc61fad0bc48e89c11260b2d05c1a5a243b1216517c6482fac2cd61f071d68932b3ccd31ee357d482fac3fd6166b0eb5829ac39760b7b0f8382cec3a0e3ad166348224c298a082d0f8993474cafe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174d416285d9cbb721ce113e387f75300a1519260c82c7cc152384ac162e9a15398a3bd5173eb4313398b080f0f5ea23148522d1911fb48792c12961d4b04e98574c2fa60a8b04c5878ac17aa157d23888c10c2c5a6592c462cfda4c6d25a6922f474316e83268193387783179a8a8f450be88765dbe8ad5455ca277d162a3209a10e738525c108ab5d8c7a2eb5142a3209a11dea87b4c3fa609d304198302c3996ab450a8b8595c68d227c6d5a2c59b42dc6c3450e4185a0c3d3e156d0ef78bacd46b1c3459a34af5142e5e36f4dea2c9f1c2c5e20230a82ad7635a8b73d15ca2735162e2e0897041787dbd4109d545b9e885f442a121d97062bbda1439cdf945a5b48e90b728b894548a28595c3ede1def565c8303b128b17d10b8b8525d59721de6c8a2f0514112e082f5042705163fe29a450f448725c17ce68d10fc282b9c2e9a3a43113f8fa6c96d223470b0b822e43fce0b450ae285694942e0a0acd22c2825a6f21f857238827bda509f2458b04b891416120b272ad1789162cda16e369c2853b439da14830e4182a0c2d061e830f938315c2cae1d770b5787dbc3d3e0b9f3e78a81142a320b3d0e9e877bc3f3e0837042285d3561b231a53cf88553c3e0abd58d022c303dbf0aa491382b85b84106ddf8585d1820dde70a22550400b1e1415020c2d1c7582844185a1d31354871e16162a0c2d05368792c3a9609d30be98292c166643110ac67ce163bde16e1723874e161002166d4ac2872043c5209290a94874a4128e16e704f3822dc296e16b70a3b859ddab0b1577494265616141208015342852042fa208470f738245c2e2e1d970fcb8295c39cef6850a8cb861480460956f0c2c2e8c108afe850ba6a5213fd0bf6790a4bad764634a79f117ab8205c68d27122fb42c779c2f0a5ae7694282e8cb12da685dd42a1a138d0b1f85437c61a168fceb284fd42f4a142c1dba8584728571c3e2e1eb70617859bc2adef2858bb7aa9e3650bc191112374a16b5ce5916c942c78043a020b6d585c70a17f90a0bc9553c7f21629ea1cf5057a85bd43dea086f0bd7876bd3c720a66da42c76bc39c2b0d8ca42fd9e4292de4858af79645c2bedc485852382b9c186e1fd70bab8275ce3c286d10fc2a9243110b08e50ee385c5c112e0a2f05e4a82170df20ba34b82b3c142ccedb797b3c87b5c39c20baee782c7b5deff247e7540285b84175d9705cc02854643f0a47e740c889f1c18021e6d0feea04143dca09e504b7875bc11de0bed0b3382ebc3972dcf9163b87c342c5216d50a9d82cec2e761f3b0b35875ac16d61f6b0f8d8581c3e0e1feb058d82c1c3ab63ad105f885fc42f321ce31260820143b461df505fa8214c18de7d170fd7604163fe2bb7965bc85d351c0a1c9f04cf8722563218e05cd029fa4d0c0ab9b90bb393064163e60a91425618163cda1ee304c18560d06f19a05967f9d43bd40b0c010ff887e042fc21fe104c48749c114e1e81044485f1c148e174d4e02b0644af459c058bc3872e42c52080d0b6892da417d617eb0ff58f8042fe2166b04b5875ac14361d0720c4660164f8ea5595402d1f9c168e0a0f04fb8203c17ce1ff74ddc780163fe21ee30ac485b1c3a2e0a2f0a5787abc291216134bfc899942dedf7f9a5f48d1a45cfa33c4cbfcc54643f0a47e70f1787af5e7f216e1056b76fe6e0264d9128058543d97f31f4f366c82e3be7f30ad70ba689f1c3cda1dad0406bdbe4d802152f28e0856e53d220b2f04faa3be43a76173b0f9d825ac16d61f6b050d852ec12f617fb050382c1c3ab61d2d48fc85d943aca0ae30fcc82174138591f98600879b43ffa55c305d88785451ea1cc104da87e6416cad211057163be613ea8a98fb7cfba4418cec6f90e5c858a43bea8290e37cd0ae4165d86f9dd7c99cbc2b5dbaf9c97cbabe3b5f31c9705d7bade3d5f340230e538217c2aae179f0ecf873bd6f7192f9f67c99cbc10be15570bcf8767c39deb9b8ee7cc7b5d96f19cf9d248bb3e6ce5e1ca6d67cc30043cda17290aa38579c156e0a777fbcb03e48fce15b740c88569c16ae17850b14b43e5e1f252fd0fbb7c3e63d7a174d3a3c743e617ea1df505db90ae43f6dc0f98f1ba95644f8dff798f90b1de43c6e79091a349bf2416ae174b0e65856dc39c209d30419a96e42b4dc779a3f3856dc2dc20b56ddbcc725dd6f1db7984fb92cbc5db9eb798af782fbd86f1cb79861b82b9c3fae17d75cdc74de6141e080f05f387fdd6f71c37984f7aa9e306f3fa7905d1821156cf22665050791f9c17de174d0f5e8538c83e209070b83859ac3ed60a6b0f8d85c6d760263d10ea782f3c4f8e3f690f258252c3a9609d30ae985f4c3da617ab0a5982ccd9cf25219167f92d44fa2dce79f74891d8c9fc5f679859e97a8b6cf31f21753c908a4f2120bef0fee85d34d841fa79fa088217c80461519753cd1f9c8101aa798400859b57372b7b90a728739415ca16e5048082c043ada1f6d0f7b85ce5ef721daf723c852143a7a730f1fb48792dde62410ef23cc53bd177216d704228c6942e9a0a6b0ab585dac2cd61d6b0fb59504c7ed209070a43823ec3c963ad11ae08274c6e620ae305258570c17062a8f131385833ef73cab90b716dee6965ebbb90b9c87ce42bee6c130b07927851771bbb9cddc82e8c80459bb9fedcb8ee5177226650afb62ee76bb215050ab282e14108af7d8f1dcc7c85077275110afb60ee74ab27908fedcfd0442c1e17ef0f909e42468d20a370ba58732c39c209d304198539d4b7315330f2587f4c80520a6cdcdcc54641672eeb97a08ac6e4a5fa6c970b70828db637308010b36873942dca09010580875b43eda14ef1eb7bb2e4a4adeeb985d187e152d721f9535c9ab2e42dc216d6cb5cc20042cda16e32c8b873942dca09010580875b43eda1daf655cfb2e4e952148b0e458274c17a61cab0aa5858ac18da0a6d044187c0c3ca6341cf65cc7f74ea71acb98fcab91c3997308010b36872043c5209290a94874a4128e16e704f3852dc2d6e14770b3b855dc3c021d0105b682ce56173) (ReplayFast.packedGroup 6 0x1ef50f90a5613772b0ba37380874f43e427909057a9167b172b0c010f36878a42e521f290454852a43c8e15470f738579c396e1eb7053b82ddd9a2a1e374b8aa3c543f2af9950e9e8521495de459f13e37e6563eee4ee50fee8d1a42e961f4b04658532c13a615d305e985f4c2ce61cf30605875cc18e616ab0a79ab3e429ea1cf50f7a8780c14061fb70ad3a125416ae25573fbc858a59b8afc95059b90be4bf8a15376ef287cdcfbf276f94e4a859ac2d8a091b04839709417e1fc95b4ca82aa4168acf64ce4af371485f2dde50f9b9dbe42cd6091b0b6d8241c17e21d790ba197093092bcdc50b92852943e0a0b050f8c85c6416ae2557059b87cdcfef21629217c9f7e4edf25fc50b35854dc17d60839054887b4418221cd8c78ac56dcf22e0b3d277287ddb2e2b150504b285594174aacf90f7a8569c29ea1cf5057a87edc176e83150fbb93b94170a09851a3482cdd1bb21f36c18ac74f416ae1e850ec287cdc166e7cef2dbc734577c2a1f956a8a85e1416add515f28a87bd559f1e5158ff88569c77061cb90ecc8596c12b6166b0eb587c6c3fd63939567c853d439ea0af50ee887edc176e16513aac876237c2b67e70adb77856f22e17c6cf0af37159449ee15e6e287e555972b5d8c70affd95beca67e70be382fbc13dea49105d1b92130c2b15190b9ca6855aeca1e2ecd0af371521ca14f50e7a82bd42dea1ef52a7685bbc15de17c705f7827bc178e149705d7a92441746eae50fee8d1a4147a093d0f018280c2e961f4b04658732c13a615d305e9820cc1166167306058792c13561d73063985aac3fa6a7e50b92852943e0a0b050f8c85c6413ae084f0e67873643eb2162970008304543c20858d3f2c7fc42dc6cdc504eb858a57bb2084f4cf285e942972170f76f2b7794399e9de50ad287f143fc60b890449a9aa551b1dde58ae289aab3bcb14c53a4b7b7963fe20beb0b3587c6c171208c50616876242b4a1fad0b2885714165a1ccf05389d24333cb08010ff8b371443420beb0bf58206c2cd6096b05b587c6c2b360c5b05ad8236c3e0e1e9b0b1d82e24118ace41062c8eb44996a1d890ad282a04399e165104e2827042b8a71e50b877ab9785ca1f056872bc394168a6f050a5c856942e1e15c547b270b96109ed0e566e2a5394160a09d70e67995d5c0020b650532852e4c39a170eca72f3715e1ca0b650bd2829942972170f31e68275c399e54ad20b682314af39f0e5e6e2995d413add0e58b148275b21cbf0250be382f1c292edaf8c072f5d94178dff6585d785bd51109df658f1785bd4f22eaf65f092856bb9ecb16b962ac63d96168a8b68fbb2e924417468ba4ebb2c5bd5ecf197658b7abc093cecb1ff10fcabde95df4a8fa50a7a873d415ea1ef54ab285f443d121f8704f38545c17ce17394eb2b37146b820b7b0b358246c74859d65e6e28e90c44fe23471f4d82d141552f0990b0b655963fe21ee366e2ad7642b9a1dcd05e68284c12260b670e8f8307d31b24e896e328759416ca14b95132a3be439c6153b0e9d859ac12d61ffb0a5d85f5d2cca7999147a87854156996658f3687ff59b8a1edd0bfe619962dc63469050185d2c3e9608cb04e98574c17a609ab0fd585aad51b25d930ff1689979b8a1f3d0e5eb66442aaae590ee32c30059b8ad0650f9e872f46b820b7b0bbd823ec2cd6096b0fb5822ec1576176b643287c45b3220a410aaa9866390cbcdc504e882ad418a27feae832f37151df2153b0b35829adbf4a17d6ffd2c3004770e70d0efd2c30042c522fa0f7d2f3714399a0b97667863e972f4aa7a4fbd2f37143e2e166f5aec65e962c8e08b7665c69e97f74a0be70b9cbce93f74bcdc55aec8789c3b2e172f0ffb85ce530098ba5e6e2b6693e74b17d10fc38279c2a2e1f1705cba6013874b0c010ff8b37142a32c4a50b4487a243f0e09e70f8b82e5c13021d81524882e8d334af1250a9c872e42d4ed9a5f062a5613334b1e6d66e2853d439ea0af50b7a87bd4132e16970e4b85a9cd1a21cb95352854ec2e761f3b0b3582dac3ed60b7b0f8382c1c3ab63ad138d89c7c34d4b1e6d0f71b37143daa37410b4a8587416f6177b0fbd859ac12d61d6b0fcd8596c120e0a5b0a6d85d6c290e17990fcc8316475a21e6905718738c2e861f130fa982c8c16a635e9048c712963fe21ee34e9283114128a15450e638245c296e0c2f0f978584c2a2693250ad7b4c9439ea0af50b7a87bd4165e152f0f178319c39720b3966e2a1c951df2500b26c8b6fe4b6a666b6c392c7ff43b5acdc51ad082dec2cd60c3b0ec385b4c3eca1629056b74c96167286f8c992c2e8dc24a0af50b7a87bd43c5e1ebd360082b5b3a4bcdc5524882e8d5972c5250b7ab6f141412a125259787b1d1c49c525e6e2827bd62720bc70f77858bc3b5e0b392c8b724963f0a08450bab7c4963fe2cdc50f44be51417cde125859cb8013424b1647665c70496188ee6250a8c85ce5110a8e250e73babe417469804c712f37142b8e0b170f8b859bde509e625e6e2aa89411ca15c7058b87c5c2cde176f5cdc87bdb544b0b3959127289615c2a49105d1ab2e3644b0c014442ad095984a1781042382d1d75f2c685750287c8415c2f2450bc373097e84a1ce76e7c7d0963bced378da12c5f1c292ebb78ca12c7e55c84bdbc56412a6095d78a1ef70b1b82bdc965d98258f14872dc3d6e47e6e412c5ce416aef0258400859b5df8a1ce50b7282bb4162e1fcf048082c043ada1f6d7bdc7bf161002166d66e2bd9e4125215290e948591c128e16e704f3822dc2d6ebbc58a3bb5613b78b08770537ab713d78b0a090b36b3715fb8a08e5057687b1c2b8e0b170f8b859bd078b176f61427f71610029dc50b8091f9b3b8bccb923f37b716153e5496d6e2df484bd45cdc58f3687b8c3fda081d060e82ef42f7a1fbd043e82c4c2e2615270e9387e5c10ae16770457855bc293e0b9f0af68304c3c26e6c50a7a873d415ea16f50f7a8db14163e0a1f0af785d9c2a721739149c82b84101de6c5859c82f248fce15ef5d7c82e8c3fae))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe90cec86c7d5c2972f2b4f486c79b43dc6cdc5056c995fd0eeadf750fb2830b43ac608c30ba1851e43f5a161d0f8982814165a09dd0a69638363cda1ee30b148738556aa174d0ac18760c7f920bcf0f389cc7cc03e17a50b358776c2c098a0de6e2a18543e4295350b148558410c247c10535879ac2ad6166b04b5875ac2d360c3b0ecd8526c290e90e50b7a8733c109e0bef1d68932d42f4a14b90e6885c3ddfea34690f0187c6498d2174b0b788274c2ce61e4b0e6c8292417121fad32b894e23dfeb657f05c4830b4a7127f9932b887eb3afebcdc552488217c146e1f217d4287384df9217eeedfac2e8c290aa4913c8b887fd89098bf585e4bd3d549221f2140fa87e5439c230cb0f35855ac12d61d6b0a6d85d6c39ae0bd7062385b5c106e1ce70eab9c784146e1d3d7180930fc3d32169904b4b371418b21ea90b54b5ad44a121f570a6b852e43ca20a25061c607d61002166d76e2a1bd439ca16e5057682c5c3f9e0b6f048082c043ada1f6d0ed7b1bd62deaf7b8c37afabd42a3214e1382bb94d44ab9eaf5d97a82c9c3bde0c0f059e93ee365eb5897244ba0b54f65efcf50b079e45c2bedfcf597fd9bf250342790904eb858a523aaf2d537f77d3d61746ee354f9a87e54188e84f5061bb02d309eb08370b6b820042cdacdc55fba824a42a521d290b73822dc10ee15770e8082db52f4ad139471c858db7eebd575624277dd63cda1ee366e287d8c16461f230f89858742d8a1d7d0fb287e4c42e27e08c3bac79b43dc6cdc50e6882b4586ea1f63059187c8c3e26161d3451875f4165a30c504da70dd63cda1ee30ffeb3714118617430b0e82df43e2615fd04da9427c11e9d5758b7187b8d9b8a1519643a82d9412ca14b90e6b82f5c39ce0c370fabbb8543e4230cb0e68829ac3cd6156b0bb5859ac12d61d6b0fb58241c290e08fb1ae0b61d468d245110ba587d2c119614cb224182d5413a615d305e985f4c140616730e798302c13561fab063985aac29e6fc956ef28235c29ae8c750fb182e0c2e86a8d925f087c4b18eb16e30f71b37142b860b230f9187c4cd146089305968c5dc3fc5d875e6e29f3bc29aedeb5605c721d69bca0bd7645a8735c186ecdc5770a87c8461960a610535879ac2ad6176b0b35825ac3ad61f6b05f5830ec120e0a5b0a6d8521c11f63ad11ae0a12d5824afcb566e2831659b8a1ce760da828f4127a34690f0185d2c119614cb04e982f4c2fa616730e798302c3c9609ab063985aac29e6fc95046bbcad5736a1f6504e2b7623736b16e30f71b37143a8a16c50ad287c4c3f8a0c2d059187f8c80d20b830fb1706d7bd6a1f57795a9779411addeb590dcb9ad42e9609d30ed987a642d3216a96b5ac75a416d23408f35ac5b8d11aa1db305d985ecc13a615d305e9872ac2f5615ab0b15b2363e56b1ee366e287d5c417a0a250fb2878e42d8a69e4fe5ac739c29aecdc5062cb52d4f9de34690ba58274c1816dde4ea5af37143eae20bd2fe4a3554a3c984b5e6e29e7c581721ce722888535ca72a08d6e45ac2e14130a1cd70e739745468d214d746ec8235b816b15650514820a5dc2a0b6124f267cd7aa6a15650eb28e4e43e36149b0b35875ac2cb6156b0fbdaecd4164ee53505e36ecd62cda16e366e28275c2deae5353e78853b429060a830f4187f74a0f250213a649df248b4617990ee78553c2d1e09690ae2873e46962230aea9ae94d52a6b09d7729ac5bd52849a5358b3685b8c3b5acdc50a768520c15061e830593877bc9f7250790fee87e14397248b10f909408483c20a6b0b35871ec101a5ec8f71ac59b42dc6cdc50b1482115546a1483054187a0c164ec635d5aa93ee43bde1fdd059e8303cd44268b0d51afc8d4161217094faa7c8d63cda1ee3426ab5f5439c2174d55aa8260c2b060a570abb82abc2ede49997aaaa50d43fba1ebd421a8283b286b0c0157aa87b543c2a20aac21af3715806a0beb0ff5859ac3ad61f1b0e8d8741cc7a25e01047182f3c3a9e0b65356a700d7a5526659047187a3c120e17073e77859ac3ed60bcf0f8d85c6cc7a1d7d5de6a8546505aa0a097deaa5d943b5dfbd5c30a87c8410c247c10535879ac2ad6166b04b5875ac2bf609070ecd8296c29b6149b0badb2754d4924c693ef387fc59b8a149748ea823142b4a09c505c4876242ca29ed505388733cb07e15c50b8783164e3c9c9d58b78a43942dea14970462a7b5323ab0c0b0b058274c17a61ed30ba585ecc68d28b54cf6ac7fc417120c2d0ec48594575aa34690ba58274c18161e4b0ad287eb4138a6570dd6afcb543f5a0b2d360b857242e1e09c5268e7cb563c96154b04e982f4c3da6174b0bd9a2d5305ab09b70b7aa5e9379abcdc5666a855dc2c6ed1394bd2733579b8a0a09526aa5354162e83c4ca6af2d542dea4416d26ac57dc3dee67e6c26ac21dc14de169f55aa87bbc2deaadc4d46ad7a8c9a4217acc46af37143e4251e1053085a643d320a6b04b4bfe542cd61f57105ea75533eab172755aaaed535eab1e6d0f718211439c2ab5504ea8260c2b06f554d3aaf249493c2c485167fbb85376ab08010b8087c04cfce0bc6d5aac7385dc29cb5585f7b921316abcdc50f90821848f8216990f4c829ac12d2ff950b3585c3c787a9d5585f5852e4f1525fc946aac24946711f5558b9d9e02c16d60b6505838238b4aab0c010f36823943dca09e504e385c5c2d6e082f0f3787dbc17920b395042bfd9429ea1cf5057a831bc3f5e1ed70e70858a5492208450ba6873542e76780b05b582d94397214b9058d82c1c13ee0b0f05f8b0955a4aa1fdd0e7182b8c2b860b83433274956f9de14cf0538a3d94e491c255858287c14299e0a7139247715639c2084573b27b1563e42f764d62aeee554f2aef956a2a87bd5eff1d455e6e28599c11ce16a772ac87c843d4e174d18d2855ac2ed679f10eb587dac2f4e1487047d8eb446b82c0b9228890e543f4dff958400859b43ad20b6969607be56108a8f950f5373e579b8a8bb8c7caf37143dea88854ac287c84186e8f44d3cac539d4922) (ReplayFast.packedGroup 6 0x16c70e8b82adc145e1eaf0ba693a25ff4a4829454c723b79b8a8e6d0b638745c296e0ab70617828bc2d5e1eaf0a8c872e415c2c3a551b687f7415ae16290ba69b004de523ca10a8785d2c7cd2cdc5473685b1c3a2e0ab7051787abde222916d0b35829ac16f649913be4b2fe346dbcdc5473683114398e16c7048b8745c296e0ab70617828bc3e5e16af0f5782b5c2c52174d7888856bd22da166b053582dec6b42499116a59df24b6a6150f335b9367b22db1ff10f7187ff43b5a8e6d04a2855142c261513061d8761c2da61f64c736f99b438ee1d77059c82f251729e66d860087fc5d15a17810fc087b842fc21fe1040882624108e094705638571c124e1f27045387a0411120b394c3685e1c2f921ef5792287c85c8da17c77212b2ab4f22e09a12320791b63f2a0a47437c82e8c108a9aad750282d1b30db0b51603687c85e0da1ce105237c1b62f8e16f505e49bf25c84a14e105a3701b72d5a1ca705e4b78543f2a1ee30ed6b3714148e16296ad6a73e429ea1cf5057a87b44144e082705f585fac3fd6166b04b5875ac39760b7b0a5d825ec167635a16ed682ad42d6aadad0ec9875343a59ddad8f36b37142aaa6a58d6d6c79b59b8a1cd50b5a85a54813dd5ade6e2bbab4168e1cb90bc296fa417d617eb0ff58f8042cd6096b0eb5872ec16f614bb04ad85e6539f21e6d66e2853d439ea0af50513a0ab4104deead8e9e852156d5a17d522cfa73e36d5b0827057a9448b2d5b0ba3455682f24148e0845655685d35d55a9aad8a8ca6013d55bcdc54e0282d1b955b8615470a62ab629ea1cf5057a85bd4144e08270be3b32b4148d82adce56858742d2a09dd0bba672b63cda16150bce85ad3995b1e6d66e2858a42e9a1ed105f587facaf12166b0eb585a5416f60b3b20cc85873d15bff2d04e38225c2d6e082f0f37825bc3ede0b39444287bd54aaa1666ff96c59b42dc6cdc56c96853b439da14830e4182a0c2d061de305938595c3d3e0b39659685f243deaf2450f90a92441746e0c4e596c7d9c1792ed2d0b8fa21342c3e0af53e78bf4b59a5a0836fe96c20dcd4421ce1059e877bbda5b1cf56a969f3c39a5ba49105d182115dc2a2aaaea96cbc2c3bde9e150607874f43f3ecf950e70820dbb25b862d059cb04b429ea1cf5057a87bd43d4e0ae70beb8775d271a15d6e096c2f25ca6a9e2d05eb8735d82499e2d8400859b59b8a1c810494854a43a5216470b738279c116e08775de2618b618021ff17be685f442c621e310f4487e1c13ce15170f8b82e5c3cae0b396e1685a9c2f921ef5762ab4e13b85bcdc50b14ac0b429ea0af50b7a85a5c392e1ce15248821142e9a09f1048d82c6c2e36166b05b587dac16f61f070b9d85c1ce4b1b02d85e4a3f342aae08456fe6bff348fce1c96ffe6c5d35874adc54efe6c7c8439c214e10e4b908a417cd8fcd85d1b4c93ef9be4cd524887c84167208010b36b37155b9a1c810494854a43a5216470b73822dc10ee14770abb878043a020b6d41e682f25617183cd8e7a82bd43dea17b70edba2134134dadcdece687b1c3f9e0a6f0b37ae73439ea0af50f7a821bc2f5e884d05336e73617928e24ece6ffb342b3e09af0ecf8255c294ed1cd05e4a1be3a39b1cf5057a87bd4113e091f44268539bfd9bfacd05a88738429c279174688857ddb7ea1d3d4366853d439ea0af50b77a2fd415dd86cd85e499c63f59bdacd6a668759bb59bc2cd0b7a87bd4a9da255d10ff8219c154e0b8705b3b6fd41792ac54e166ed33410ce0aa705c382d9db7ea732f05e487e542dc2ac551d696d3362f92f244ea66c5f243deaf244f266c7b8c174608454fa68744c2e4e0a570abb82abc2ede169f059cbfd3416a280cd0e7a82bd43e3e884d0f0f6033617928604ffa6c239c2f921ef5430267d37fc9a0b396ba6821dc134e17c90f7aa5e93ae9b894d53a6858255699a74d8533a11342f921ef57922826843e42ee150ed76ad379b8acd4d0b7a87bd4a9da0867055382e1c2e9aee1518d28957443fe79f10bd387c141792d454e6a6f153416120b870be4bc9143e42ee1523f382f1b8a9bd94d0433a6535a89a1da6eca6c5f258299994d85e4a4395dc2a1f2141dc62536399a1e270b3782d9c167217c90f7ab05372b0a1f2145d27f93616a216294926873343c4e1d970a3b85cbc2cde0b39452685465749a16f504f785d341792dc54dd26c2f25d49a174d6e2a7a93613de86150f90908a3149b1ff74f0a8538417928e14c926ead55d09af38d0b7a82ce5389a087705e4a5e93389b844d462682bdc2fee67e6c626f9135a89a0b0923f3751379b8a0a096942791362dc60acd0b66aa353089bcdc50f6382c5c3f9e0a6f69c67a1362a32173905e4ac133109b15b50afaa4e33609b84d566e2a0b55af1a14a57fc6a5d956909ff8dc07282825aeca149745c6853d439ea0af50b77bb23415ddd78d8400a9e343e0280e4d3c6e5d942c5e1daf0a4ba2e3429ea1cf5057a85bbd546a0aeec5c6f37153771f38d90ffb14942bedd38de14287bdb271b17d545fa854143d4a14a572c6821dc14de0a9f0b4fb6fd42b3e0bd755aa87bbc2dea6e613a3179636141208010b36b3715bd1a1ce50b7282bb43d8e0b1705b785dbc12020b010eb687db5850a1ef70a4285b5c29dec6f55a4277a361002b68d0b8082c9db7ea14a74faa8311b6d1bcdc56546a72342aee97a5416ab44e42c6e0b050f82852143aae8e0d0bbb72a362cda16e366e28520c15061e837e4682e8c106e1629631a7f23749221f9f0a429a883391bdbf57646f5fd5891aa48d5a4699f9d96a9b48d8fcaaad554eaa1ebd050769237ca6ac484e246f37142a320b050f82a28343f2a8e0d061b8535c11aeee15605a82d8461960a6b0f35855ac2ed679f10b35825ac3ad61f6b0aa6823543eaa0b5505f58306c2db60c3b045d879ec17f6090705438536c17b60abb0ac38526c2eb61487047db8ee475a20c596c8682b65aa1a34690f0187c642e9609d30b398792c448a87751a9c85743aa1b1ee366e2995fd0eeadf750ba187c4c3c4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc67698ea1c742deea71de99282e8d2ff1871dc73683114398e09170a5b82adc185e1f2f0b5789f1c3a7aaf64e98ee39b429ea1cf5057a82cbc2a5ec8ed0b7bbb47439c20ad6f68ec30059b8a8e6d0b638745c156e0a2f0f57aa0743fbafe1d0a4282c143e0a15af056b87d3c171e35c10b1485d34cee21cb1047d9be643ed60bf10bb58c1ebfc3b8e6d06228731c122e14b7061787cbc2d5e0ad70b14b98742e9ae81cf30ec30059b8a8e6d06228731c2d8e09170e8b852dc156e0c2f051787cbc2d5e1eaf720e856bc6b824e8937cc99dc411f6665905f887dac2a1e176b3e7787d3d1eca1e711a4982e3bc83b8e6d06228731c122e14b7061787cbc2d5e459ef40ed167c2b5da81dc736a0bb43aca0b650a5c8543c15aecbed0f36b37151cda16c70e8b82adc145e1eaf0a4282c143e0a15af0fa782e3c2e9a98d937cc82b8c39c61f23046182fc4ba8e161d0f389dd6397db8e6d06228731c122e14b7061787cbc2d5efded0ba6a7bb3fbdbcdc5473685b1c3a2e0ab7051787abd153255c30a9d85cec2cd60b6b0535872ec2af61ffb058387fc43dc61dad473685624188a1cc7048b852dc185e1f2f0b5782a242a261f0d0ad6abbb53ddb15af0e9e9167b5ddb0c010f71a39b4188a1cc70b638245c3a2e14b7055b830bc145e1f2f0b578544c15c61ce305c18570d2cca866548c09f3bc14828f650e5882e3b05db8e6d06228731c122e14b7061787cbc2d5e0ad70b14a53b4ab3e15aeca76f37151cda) (ReplayFast.packedGroup 3 0xb395d4e8541417928e6d06228731c122e14b7055b830bc3e5e16af6fb287e55333a16f70bc282b5b333b8e6d64ce8211415adc99dc736856bc3a7a8e6d0622852dc185e1f2f0b5792bbd2d3a66b72d5ba39b4188a1cc7048b852dc185e1f2f0b579bfbb2d3b8e6d0622852dc185e1f2f0b579448b753b8e6d06228731c122e14b7055b830bc3e5e16af05e4b7d943f2ac89d0f7abc915393a16f7173e89f1b393b1ff10f71b37151cda158906228731c2d8e09170e8b852dc156e0c2f051787cbc2d5e1eaf0a448584d4e39c89d8ff887b8d9b8a8e6d0ac483114398e16c7048b8745c296e0ab70617828bc3e5e16af0f57852242c26))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 12 ||| neg 13 ||| neg 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 12 ||| neg 13 ||| neg 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scStep1C 3 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 2 (by decide)), (sz.scIncC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 2 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scIncC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 18 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scPropC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 12 ||| neg 13 ||| neg 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96)) (b12 : f 12 = false) (b13 : f 13 = true) (b14 : f 14 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [24, 27, 29, 45, 65, 85, 87, 88, 97, 106, 113, 128, 172, 193] := by
    by_contra hno
    have : (pos 12 ||| neg 13 ||| neg 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 24 : Nat) ||| 2 ^ 27 ||| 2 ^ 29 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 172 ||| 2 ^ 193).testBit k = false
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h29 : (2 ^ 29 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h24, h27, h29, h45, h65, h85, h87, h88, h97, h106, h113, h128, h172, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 29/2=14 by decide, show 29%2=1 by decide] at ek; simp [b14] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b13 b14 b22 b32 b42 b43 b44 b48 b53 b56 b64 b86 b96
