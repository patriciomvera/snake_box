import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43432789794823) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))))) (.fork (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 31339638464533)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 57730333745161))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 130306155323589))) (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887))))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 100948774286038799349235726)) (.fork (leaf 131405666967751) (.fork (leaf 122609573945487) (leaf 131405666967695)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 64327403610133) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134704738771093))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804250415303) (leaf 122609976631495)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051105) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913457) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300021)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 141303956283609))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315739)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 154147487882384119948886206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227385))) (.fork (leaf 4276537) (.fork (leaf 4325689) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4555189) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4424137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4424145)) (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x637b42a401dc81e340f5f03d881f800fcc07ea31d1228bc0a300519028d028d815ae056602b4015a8c768849605bf16e9d177605debec5637b42a401dc81dce0f1a07af81ec40fc007e103f301fa81fac63a2456b984ec0f4485463095608d854718ded0a900772078d03d7c0f6207e003f301fa8c70860946ecb18ded0a900772077383c680f1c0f5f03d881f800fc207e603f503f5816fc04483046a176ae08d8ded0a90077207af81ec40fc207e603f502dfae7e41005180ee3474268826a80ed20ed6078381e140f600f6607b781ee00f78621a30ff21328132c09970266015a42dea8f3b46b521ad91ade8d46035301aa01bec0de6070782a3c111c635542df01700b7941ed2147c635046338cc38c69c1ed22dda461da8fd387426323870c0b88547e47b5b5da630ec1005128ce3294208010480894096a03b301da81dcc0eeb077b83bfc0f00621a3199211201dde85c02e7e0223af31419d016fc5cfc2fb483b3d151e60e645e71765ab68d8c990f220fdfc41d0c06468338b59195e0659065b01df81e6e07fe317018c55099404cc03d42e6c8151e5d96b9db0b7e207d2319cc62061441fdf05940547028f8c5cce2e2317f17658988605e01807130e40f8aba191e188e61c0a00b015310b0fbb8603b765814f40a7e21ffa3eed0fac86722128108d12ef8072a472baec690e180e1e067d819a40e720752075f039ec185c84f184db5d9603d42e6c809a1681e086205e074975d960517814600a320ad707cf21f15c288613b05475a39b13d18b4515ae621a710862cc85bf179a8c420628b3164a3cb81ff661441fd70400425138a6908120816025601d941dec0efe076723bb9bd4285da02ef183b1bb2c2fdd4443821f81c2e8e1a438721c450e180e1b070f01c481c6c0e7f03a283a5c1d6e0e3703a701d100ec0075509fe8421c7032854505439745c0ef0e29b2ccc3276aecb5f64833a189fcc52a87e930a207e2b14898a3dc51a84480f250f362fb487a9b146b83b03c957da41e9d885e08008c066ecb0206809a409a7026a01da01e0c078407af01edaf2dc23980eca0f1b079717da43c141005128ce251423b023b812ce076503c203c6c0f200f2e03ce18868bb2c04d0312ba16f816fe05c003ca23c99111e0a8f05e7024ed0e38871e471f21c300e20071203a903af80e84075e93b35cfc054782238c4a4622a1e4d0bcec11b0c074683a19d0151e6229468f83bf81e6c0f7703f483f981ff60610310d0134016fc5cfc2e28a1768111c04017073231fc79d68eb7475da1d790e18071003890385c1c7e07280396038f80940c09b0250a1246bee58866d2fc1340c4308bcf077b01e581edc07e503f71886813d65d1970a2022380b805cfcc1cd0ad7c36f05dac11b5d96c41f6210b94707d647cf213a4156e0a664a94ae9a82e05e6b84475ced857783ba81e3e07b207df83f781fce07f43100a133015ae0f476e3de091aecb186dc16fd71f608028c074268826a8135604d603b483b581e0e078503d803d980f7061c142ca02a38c39e0f56451d8112013f6872a472b2395d0e58cf1103860386c1c3c071003d6238fc1cbe0719038f05df07bf80f6b45bf96fdd0bb461d12fb498719170f7efa0bbc4e071e771ff6051f027ed0e54870c071f85df016fc61c3033a17da4b7943cee0b8858561ed707b442e01697dbcc485da0547028f809a0088e295089fb8200a301d145e0518028c828d80acc056802b518679135409ab026b03b580f0a07b803d623d599e22619f03da21700bcc48546a8fd0448b751040144a33861d104e08e6025901d940f080f1b03c801e70c31e844805470178b046c3c990b805e626de0a12580a8c088e02ed5fde825123419bb2c616f454b02a5c0ee20ee603c603d781f7c0fbf03f281fa4094c068803df385100fc485c00547112b8bcc484969e51616d45bf5ea2b0b521dd016fd7d6a0802894670a6210480894089b0227025a80ecc0780076da1db1151c615367852112009a00ecf6ecb019d0bed28c7f02df43c9aecb03bbd0b805e626de0a12580bb55b46c2788eea077b03bf81db48ed770a202a3b0a1d765af44576581ddc85c02f2a2fb94895c088eb46f613a4218ddfd833a02a38180e8d077094218500cb80f36309581fe10b805bc16fb481768c00a7e9abd6e85da05bf5bc18200a301dbb2c60fc457b02bdc1e3e0fdf03e0384010b280c7f2dcf03f6916fe5bc16fb4817681e8ecce2548ea13401cfe87424743372490e180710038901b291d7c071e075d839681a8c13fd0250214011b2e4d6f0d0307ec42e017951bed3495abb2c60f443cb181fdb468601b42ed01702de0d7658c1d860eb43c921e19895c529b02e05e54aecb5a34aecb181fdb47a85da02e0601db04898250c1c00eef03fc01fdae5342519bb2c05c02c4118075bcb485da05db1835512d40780ada360d347ff6075aecb0235c09a060c870649316994f40c672429028fa59042d9f05a4195017f40b67303aa1f19147c369a6c5201c711c748e3b43860386c1c3c0e3f072381c641d2c48616c3f85c58200a301d1a0e8cb7032e032e80c1c0610068b81a38147c369a653d01c711c748e3e43860386c0e240e7e074d81d400e7c074c074f81d78733abceb42070319c733eab67bed90fc67047a1702c4141fb10b8172721f8c85c0bfab0946703fa239812cc076503c203c6c1e5c0674304097da4147d7f7a16fe05c0be85607542a401dc81e340f5f03f001f980ce80b7e2fb4dfd5aecb019d0b468606d567eb81b90b81806ebfad806e11ae5d96300da1700bcd684963032a2f3eccb412891a0cdd96302c215240a940a96054b81dc40f180f5e07df01f96c63d7658bd44605243ba01fb8ba0b7a66147c09464683b7658c0388bd702f603bd80f2c04d01c7eb29a40fb88a773020a14600a338042080284a26ecb12b25661c8c6e0378a37991a8c06a60362836980d6c0d8703831808594e08a9f263582adc12b68f9b4503104b4af0c0a0f4250a1281135c09070248860a0829d8041156e056c42a8972cade0d853aecb5a08aecb01fd8b3320eee07f581f881fae0a3e2c4ea14600a3368f6bb2c5a34300601fdad1ed7658bcd6dfd62067213401f0ed27e1f370c074683b7f8d196e065c065d0347c0f00079c03070345c0f5287c647cfb7adc821e535a42d20da690e388e3a471da1c301c360e1e071f8389c1c8e073e03a603a7c0e320e9621a3399f84a337658bfbc5fdb44b556d184a33765812cf747abb2c5a34167eb7f58766968f6bf8579ae128c8d0744b58153015340ee703c701f841fac04b0068f01e89151e5f2b42ed17f05111c5d96167ea134253d57e410b485f9dbf772fa652e7a323a2b4c223809a00a3e253d16158180e8bfa2ecb03df995488e17470d21c301c36071c0395039e85a06874e03a881285b82e05004577233dc17340c2e43190175916ce17f2bb2c0a2f028c014640f928f7e444701340567c872a43860385c0ea52a92bb2c07e46fb583f19bf048a2f028c014640f928f7e4447013403e48846995ab5c1645db17dd8111c4dff0268129e8bef28a3ebed95d9607bf2147a56fd7658165e3ad11cdf81340147c4a7a2fb603df9b99f2b520a0b2fca0b280449719b049604f597658bebe5f59bec50b1f05c3c3d285471769c16cf7d6ebcd68bbb2f2f81f82f95c28fafa8d765815de0eeb03c803d980fc007ee07f31743af4cd7c60be705f3a42ed1216cbe845f3c246c2319cbe8cc5b21ddf0d076f9fa347c8b501fe2128cdd9604b3c813aecb17cf0b93974760a300519be1f5ea16de0dbf784a323b9c0f1c07b103f083f5809600fc643f2231fc0b885f2a42ed16f06e0b41005bb2c41912f8da287c2f7a8e7f474336ffd0e18071202bb01c581cb44b7608e35d9603e4b5e35e13d7b710a3005192de0a1768be0c5f0f477383f5af7b4301dbe125f01430a01854bd6e1fe20802841102095edb8200a2519104c082704b35edb84a32341dbb2c5ef62f7622f5817ae05ec03dc03f7cbd701fda128c8d076ecb015300a9c07b103f083f191efcdb8d0f9304014603b7b8cbdb689aa04d5813581eaccf120f5904014603b765815ec0af703f6231fe0cfd65be46c42519180edd962f66a259c0f380f2643c4269f01e1c8c7f0547130e4601c45f6bb2c5ec6077781fe00fec5da605475a3d84a32341dbb2c5eb72f5822f5817ae05ec03be01e581e9c85de022402a38766965d2180e8d07432e01e0008900a8e063f9fa68200a2519bb2c06740547031fcbd465a34422701db13fbcd9902e0bb7cfaecb57d083b45a32aecb17a6908940765077503bf8bd103bba13d77a62bb2d7a56bb2c5e90457783bac1e3c079003f703f9ad3057658bd0cdbc1447301d981e3e0f3603c9211200ce968d2b9385e6d6f3fa1d98151c067402245c38aecb179e911cc0796079b5c9eadfc321410ce80a8e063f979c51e5e0ffe02245ad6822401788bb2c5c398bd70eef03c95b7c82ca5e62826602b5c1d9c0f47079d01e840f4c0f3bb9f95e582f2d1795109a2076903d803d9af1143dbad1242eec1e7779520f6c0fdb1ce81746c3d357658147c5e1b2f1f21dc41dcc078c078d83d781f7c0fbf03f281fa40f42d7686d9022a380a32456503df37794895c4f7a0800dd962f1321028102c044a03b283ba81dec0efe2d903697d151c0c67028c014641db48ed75f72912b8bc508431bbcb5d961c3dda36aecb168c8bc448aefbc075b206d2fa31a818dc056a2de0ae2743c0d76580bb40bbb076703b3c0f520f47079d03d180f42078207a702a387d48589d5d0d014600a320f3e43cf2fb9486785a330f7152ae877583c780f2007ee07f316922e88d769d0b805def2ef2a13440ed20f0703d803d981ede07bc2de0a223817763cee0a900772078d03d7c0fc007e603f516f05111c0bbb0f45043e044302238bb9a5dde47f381ffaee25775515de0eea078f81ec81f7e0fde07a3a2eeed94d7711179e0ef603cb03db80fca07ee2ed48f4e822501d980ed40ee6077583bdc1dfe0ecf45dddbc1aed8976e911cc076503c203c6c0f200f2e079b976a43c14100508288e174388a1c300e240eb703aa81782ed4432bc1dfc0f3607bb81fa41fcc0ffb03d4a2eeed935765a318d0cc8bb2c04480d5a869f03fec0eee07f583f181dde07f803f101fd80f240f6705bf16262dbe4301d1a0e861206130309c0c8006410321032180d220692077d03bec0f30079903dc83f380fe007fc07ff8307c0d180b7e04a33753d145e0518028c82b5cb78287ce43e221768baa60a8e2eab03fb918fe1ee12eb2a1ca91cac8e5743860386c1c3c0732072f81c66eac41005128c973d02802277836940414470ba38690e180e1b072f03998ba681112b1d90bbb07a7a1342c804223808900f4f45dd8feeae7e174b90b2808d72c4103d3d111c0496054781340ba5e5b2042ed02ed86d34ca7a2c5201c711c748e3b43860386c1c3c0e3f072381c6456cf74ce117506960ff48a3e2c3f92fb43e24690a5d643fb90ce85d28646c315d913d770e61e9e8bce046b915d9111e4c6c42d20319c91b206555f4d46224237599403fb5d1a85dddb20abe7589d83fb2e47ed6b42c380b885a69459d217d0121ef77aba1c0b7e2e7e5a6082ed174141e8c85de05dd83f5d151c2e1917d4da3482a3019d0ba000fd74224da34a6182b3f5a5aa588f6d2504ca04cb0265c099805692e7623bac0f2007e003f701fc01fcc0f46444702a3c147d681eb9c288e603b303c680f2c0798079b01e050a8c088e2be758818b7aa35a90d6c8d6f46a301a980d500df606f30383cb99c87a242a30223830ec8c67198715da5c66d0cf2c85572f90ef80f2f07fd03ff81e9c8a3e0447015180ce85a3403fb2cc3898ee461d0b76d33dae4e9728d34e8040144a3219d0151e5cad2e55211d811dc07990793224ed18fe0a3e05e740c583fc231fcb264e2a2b94e8efb2e0c0eefac995ca587f7589da2ce168d2c4ec3b3c0f0407a907a781e91151d5f3a661cddaa15de0776078f81e440fc20fdf03f881fd0b8fa84ccada507ec5c3e031fc99c4b944473fa1d091d0c870c038801c481d7c071e075d8396827fa04a143412584508f2065e766b5c7342ed5c7a8447d8aaae3c2125ab6943d1d91b0c5a1063390ee83f6419d0b8da84312d94b697c08921fb213d60a8e2d2f971a091b15b4a18ce5c6247ef81fc40fe843d30fd909464683b6df1b8985b1f45e71715917ac0bd702f603fe81ffd6512b89a85a42644971445f196982180e8d07465b81972d3ace2a2c55c301d1a0edc3922ce16651196e065c068f83fdd374a0a3e02e210ff11d6e8eba4386038781c2e0e3faf9f0b67b2df040144a3210481136044e04b503bec0f000eef64219706591b08a3e2e1322efc98b2047045c3d96f83bca171008e08e2f438ca1c301c3c0752072b81d040a0085e21c5a8c078767a2f3ab68c28ecef743b9c0f1c07e107e783f58151c5a5f07e3231fc08905c0742f1170207b121f92af6c973e0f44b8cd42d2132244b9ed85622b4828fad6a4301d1cfe8742438601c400ea40ebb989d0f47b63f04014603a26a813560ed603c281ec40f7007ba07bd16f08b4be07b4451f16f6591b08c6704ff21ca90e58870c038803af81d760a8e09fe817883f9086825e650d07879da151809a009fb43952395d0e58870c070f01c401c7e0719038f16f20178c41e218fe0bce98c905c407b5a973d9912585622b4d47ead2f9ff68200a301d145e0518028c81468146c056602b4015a8b74e89aa04d5813581dac078503d881ee00f588f56678896ea13fec888e2d980f3b854709fbad8c96cbcb7388fdf03f881fd01e8edb3021ea07ec82e20f8502cf425191a0edb4b2dc1215300a9c078e07e783f580f448f7e43e4b6cc01f8c8a8e0200a31fc3e48c4e0159f211980e54870c070b8105109c4527e0ce85b1f6d9816df1b63e8a8eb6f70f26b6450c074683a31fcb6e8865c03ce01788fd341005128cdb5a2db2a11d811dc08ef03cc83c390f10d9092c8203c5d0f14d8ea8f030c074683b66510c820c8603e221f3931fe1ee107dd25df2dac43cbc1ff566220bc45b5003fd363a81f56866a02708ec40b08c17102b10c909059fa1644da541005128c889b0227022780968096a077d81e001d9e8edb43b636cc01ddecf0a42b9015d09de68c7f0fd9811c10b8807796c7501dc10bc85990485b45a1b64104312d8d96ca4b64c84482d8b8eef87a3a6ad586e36c820cac5b200d3e011201fdc07f8b5b30594ad5107a903c103d3c1e9d698208905b161f8d04962d8aa16500cad5aa208029a742d87210480f000eef42684f0a833a02a3cb6025b042d8316b6d0ff08c7fb4f90fdf2d6b87ec84a32259cb5ae3c9a0f1c07e107eb01005128c8c074683a19500ce80a8f2d6da15300a9c0fcf068d83f191efc87c945e7031fc09a046d3159f27c9189c057860250a1ca91cac846603860386c3fce8e1703ac8306808288c972e855ad807f701fdad3056b5818ff6aea1ff43b34b311040144a32341d0a98054e03c701f841f9e0fd607e323df90f928546026815e18567c872a43860385c3e488bce0233012850828841e02101fe08547969f0ada4040144a336ab508ec08ee03cc83c9909a00bce2311093b8200a301d1a0eda604320019040c840c86060f81a301fdc87c443e7263fc179c1f501387a13401f74929b03fd226b809c204e20280286351f5684e904ef0376d0ddc84144bb5a35180d480e1742440363c1b2e0d960386029a90e380eb7066b812850d008479032f577f8603a341d0c28065c03ce01fe1179c7e9a151e5a6a2d2f81fe1179c0c7f03403043c0ebc8712071f369aad2fb91e84a321710161c39a1059d22d1c7bbc85b144bd090fad245a5e82ca5853833a02a38b4b28c7f2bd85a348683362751faeda492202a36d90db88d46035301c101bbc06fc0300a1809195c8d3b336d0c6798930a2f028c014640ad40674054715018b4685a3b2d1ea195aa8ac1f05b4723e5e1efe87ca5f72912b8867852cd2d19d9f782ca5994a9e80946820023019103404d102690269c09a8076a078301e101ebe07b207b701ee41eee5a1442ed1686c0ce80a8e2ccca2eec819c3ceab42a0f3a45dd82a381eceae195f530546a5ab566c033a02a38b33285942d01167bc1e74da09457502f1db4ec2f1cb11e473645e38da48b11aacfd84a109464517814600a320f5743d530cf07dca44ae296694f400ca80bfa0238a23793dc408b702e2a7f6e95ec28f8b3d059db453f029e81eb4d64b1eb705760bbe238fd0e4287224386038780e240eb7075381d8459fa05e091db05e0170c966f4b3aa43af2ce48f5a8633967391bbe8d4e06fd032b9b33563161a0c86014301234ec6e575df298863c3117108c0380f548f5b580a963251eae8d46055b8369974d412891a0c894704b7166a81eb488f602a8014910d948d9646a301a901b4e06ee02b6218050c048d3e30db094661d7a19a859fa87524753ab3f10e180e1e035082ab81cf407210577212d90ac48de6b152341ab3283d9e0c8a0c8e941f379f17aeb68284f582a3818fe5988af650d07439521cb13f7cd7cd438601c400cdd5eea128c8d0745e782f5817ae05ec05ed03bd80f2c0f6e03f281fb80ffc04b1068d01788b2c20f4e426602df816ce596e62baa28f8b2d83c3b8a6d48d84517814600a320f9b47c3aacf91cac8e1b03a607d0c3e5285893fe104962c9c16511145e0518028c83e6d1f0ed786159f3138009a004a04250a1ca90e58870c038803aec08028c074fa181244936a9f2949800107808421ff59e33594245bfc575a2baa28f809a005a405b38be990c900f876c98a1642be242658132e0569056b8f1e916fe576998ef592c4386126d50b145911167d0c07438e01ca81cfe0b3e42c481628b23c0c2e6c8b15f550a008484057504a18200a3a990eaa8e1b038901d380e223376175d04014603a13c80c621aba08290e7f43a021c301c3649b543a60241c5cfc147a63542afc485a84ee0395270d4537c13840aaa0a5a522c850184a323d3d0a8c58a41b4d21c711c748e3b43860386c1c3c0e3f03990397c0e3248616c762233c08dc41a5096d09464ff1c19eac73086351bbcc3da2fa904004251286351bb686ee46ef235180d4806a60351035a80d7406b906b3963450914092e02128256dafb684559c8504004251224dd105c08f6040da256d084915aa1ad40d9762e704a60344560e86eda1bb91bbc86f046a301a900d4c06a806b50365c1b760dc706ff81c1030080d57035c81b181b2c0dae037081c241ace06dc0703036ae2b1ce28abe753bb47a3c1a6070ce58a54647921aa3f887aa870ba1c390e180e1e038e01c845ebada6ab11484312c4ba1700b0a685da743507922c4a02dfac49c1330d3a54b540f48c8d84633c39a97aeb032dcb84da4859fa1aab983f588142660178016fc588203c91236118cef5961777614e147c585ab0ef040144a3304a408bc1ee26340212d9120ef85e16fc58552c33b198c0f3cc33c1f72912b8b0b8acfd431e0b8640ea4870c039511032c0fd617159fa87524753a1c301c3c0e2f039085df08c2652ae0f3d4c282621879e8282961110b480b7f03243a9882ed0e145ad508c670635031b8661c86f146f3235180d4c06c5036b036d81bae0ddb035b570785bf15ff918ce48520b768616494368df646a301c10b050acfd43a923a991d4e875443860386c1c3c0710073b839e80e74072103b0039ac2ef813fdb04b07920b7a81782bd5d5aa10bb4461303c08e6a0b03c06511e7d04a2468336031156c0aee6c0801e811574055c068b2256d0d28096e26332cfca65b213b80ce4066a5f550d076c00a19a8199c0f3f42908349d5d340ac603d0213ba625c341959f886942e6557dd6bfc921482dda57eaad510c6a06370cc390de28de646a301a980d8a0da6036b036d81bae0ddb035b15c1d0bb457b10b7a930a05c32300e21d7930e478620f3f580a81e8196423cfa98501e92981e10520800881b4351235180d520d6664810e4e03950140113fe8a3b09d105da3569071997d30c7faf670c07439521cb10e18071003a903aec185c8668822904014603b5ef40a02850044e30532098041ca93ff0870caf5f0ebe075d8349d199d04525de08c8e05b3c536abd80178abbed30a03c0c1789d6ec385c0ea44857482317e68200212892dda5791650dadfbd1bec8df746fda35180d4806a8036101bc40d8c0d5e2bc9a1148105e046c446382318140c389f12b718504c459eab84a33324193a684ae990d0e7f474321c300e240e1703a90396980ac1c710e3c870c03880385c0ea4072c602b0a4f631d0528851f577a82512605068350d0408028c07661c8c038aee4850042c543ca8200a301d9872300e0280a1401833e8590042f9a80832ab3388251234190a90054902a502a5c1dcc078c07af01ec01f7c0fce03f401fa416fc0a8e2ba7a319c18fe07e26b5421768177607a1574ead47ab9f01f89ae8e85da05dd86aac0f42a42c985156a846370cc390de286f446a301aa01b4c0d4fae490a3e02f106aac5f524c7f07d7b079c867e07a14266015b11b4c8da746a301a900d8c4c3918071310c0a02b01503df226b80f908a0f43231492ab8c2266881343ad0051f01e85178e39ef0d55931fc72e03692983f0a3e2b872e7d9736a056c453d029f81f5e87d16285911da63f9318d1f5e84ca0268015b114f41e860944d6ea44cb0265c099856eb2b7a8256d11cc0766078383c680f2c0798079b01e05151c088e9851044a03b281da40ee40ef6077d03bf855a00ece5cd74c28ab7304a2830121805adc88bdeadad0eea078f895b8200212891a0c9a422b6c22258089804a505f3343c41a5e0509ad6b56d542f902fbdb6fc2f990d2805f8ad990791ac190ecf4268028f8111c47192049040042512256d16de0651047301d981e0e0f1a078f81e580f300f36040383c3d0b0c0a8e02f007c280b32cc390d55810c580ac11280eca076903b903ba81dec0efa077f03b5d0bc00a8e051f0e86a621c10010944d515453b015a815ac0565056795995089408960226022680958095a03b281da40ee40eea077b03be81dfc08060252959b0ace8d2132b3d8e0580c04d67e46fba1a900d8c06ec05f3219100a120ed7428f112b80ca34ef2195c86441b783720857f8e0580c02d1411b90235181b6cdc32acda38160301359bd17bd283ea04e566b195d52cc941f05e074350d066b24234bc0c048dde4956d07e820021289ac5888e60473811d012ac095703b303c1c1e340f1f03cb01e601e6c08072b2481e0514f40a7e078b21e25ac9a8431ac97563863d7093683350178265b4223ab23d3d8e7b7530a10bcc2cfd570c81d491d4e870c070f01c700e422f5d1b069026c0f128a771e2d0c064683232b96f9451822b17a181082021bb0a3170c065be034499c14557dcac52864e866d04a24683358110862560d42a402a58152e0ee6078d81ec01f7e07e507e701fa4094c068603441584914f40faf451f10cbe63fc30190f42d60e4b98409a82684f28aafcd60ba92b0f47a8952df298c380df64dd6a18051a8d552a180cd5fa0300a376d1bbc8d46035301bc40db838280c193831a61516ed0be74a0d8251230191a0cd5a02080827ac21e406024300b57750c8c54b8465722a5c1bec8df7437e2df841a8c06a40353110041aae06c6036e155b059bc1289180c8d066ad121520152c0a97077303c6c0f600fbf03f283f380fd204a6034301a200f7c8a3b2ad4832b9375e0c87030e032681f8e8b3746db236dd0db88dba46a301a900d4c0d4e0351037fc1aae0d96037601be81ab60d9e070382f998c7205b8210d30cf8845607a142684f278200237d90df88d46035301a880db953aeaa948d46825109464683210c4ab0e896b02a403b9c0f1c07b103f081f981f9e0fd6246c01e89ab18512a5be53187037606ede90a40a3e1c310134094f52c8209448d066ab121918195c8df646fd235181a9c06a206b50377c7e3a10f22ab412835152c0a97077303c6c0f6007e507e701fa4094c0688051f422e861f016040a14897608b104014603a2bd80c2c079107dfd1388200a301daab28af6030b01e441f7e0fde246c5138aa9fa37d91bf48d4606a701a881bbe10f2030121805aa948ee6078d81ec00fcb5526880344aa09448d06454b02a5c1f9c07e9025301a200f7c8a3b845d0c06465726ebc0c3855322a9a944a9179e0f2e07b7d530878d81ec00fcb54c21dcc0ef7a25504a2468335480a2548a96054b83f380fd204a60344028f8845c86a246a3036d81bb72fa2094487fc07fd82538095210f246eda35180d440d6a0378d4e28251234190ce854da45e7817a00bd2077a077b81e541e5c0f6f03f303f780ff80ffb04a7012a417fe8ddb46ef2377d1a8c06a606a701a881ad406f1036e037e8a9d08a2f028c84075151c44ae0b98b53b108623f1d239e87a6820022cd9166e8581834f0c06465722a38a9c40b366080912382188fc740f4c84d0051f1536c8e7a40762368301a09448c0646833525d0a90054902a502a58152e0771077301e301e3607b007df81f941f9c07e9025301a20a96285192a5401e85a974056c46d3236a91a8c0d4e0378837e88dac132813353ca2180c86460657248690df88c3e03533b1b83df35270a95007a1454782f1c1476361717aed2818266015b11b4c86d446a301a980d440d67036e0fc741274cf2509390a2f051b02a38895c540698c7524d4517814600a320ad702b414ea5a9048772077383c680f1c07b103f083f3c1fac0f7e43e4a2a38a50854350f455442424b02a3ca8e684014603a26a8135604d6076b01e140f700f5643d62223a78941005128c888e026815124a4ac54432a352112a92d551390b48064504a321780a8c2896a077d81e0238dc341916ce218d464f949f11bb686ee47fd03ff81a8c06a4253d01c100e122cfd068b2e3f50be006620d35040144a32223809a0535a4413811d811dc096703cc81e7289641d9a94dd50e0a874543c2a1a83d1c0f0550d20eca0eeaa86908e6078fd43483b483c1c1e76d41ba7c1541542d2150b01e9e0f4e03d481e791d9f4ad2080084a2468335068a83688e7023a13c5d651a8d6646b3a17c01a8c06a60382037783760345a881d4b4e08940ef6077d03bf8a5683b5e151c53f52a0703d3c0f52079e4767d408aa0294f8108940efa077f03b5d895c53f269c0b9a282002128908e8076603cc03cd80f0ccf17625701ad1a7e48d4e0218836e8166c8b6f6dbb0ef603cb14f807a742519a7d20f4f03d483cf90f3c87a55f7290cf29e8d4f991dfc0f36a7c153bc29f021e600f0cbee5219e53d4825134b4da79c8d4606db0376c0c04860145b7817c80bf010208f0109464787a3c9d3dc4d3c14467b739868334b4d1a8c0d6606eb8376c0c0486014c2382fbc17cc8d164c2143378200a251908cc08cf29d704b68200a25191df40eda476ba1de108bc3ee5219e0237908cc08cf025b22abca75684e2098452bda39794e260bf41005128cd254696814de10894076503b481dc81dd40ef6077d03bf81db48ed743bc22a38895c3ee5022f14e047344433c046f21198119e0414425b21388155e472f0286214480a2209fb472bae1bd1c3c06a0073db732870ba1c390e22870c070f01c481d6e076003aad2d784a322d9ca5f05327424b02a3ca6ce896b077381e380f6207e107e783f580fc884d005e3cad5826801005128cd35a44130209c08ec08ee04b381e640f38093b42f046228200a2519a4ac53514208825a81df607801c31c71b8200a301da69689aa04d581ee2951c341da67a8d1f07fba1f191f3e85e0022f11a010904090724951243508cc237a0bc0533847fd03e1da5003e6e8d0e84014603a341d8e7a8c8603fd21f3908bc369a634021c710904090703860385c34dd31a209448946460334c14a6120f4f07a703d1c0f520f3e43cf23cec0f4a878103c103b3c151c3ee5219e07b89119e04b644b714c291a8c0ddb0300a17e0a5a8256e2b14301aa5c28438297014c02969c3c680f44d2da6969a10e07e3a8d4606a7a609c0dac0db6035401bd2791c10c4a5e8888e297087a2844714b7ca5c20f4e07a383cec0f040ecf05470e6891c2e870e4388a1c301c3c0712075b81d800eab4b76a5b4864e713b0f36296d07a9a96c34b690f314b5e180cd2d49e350f4f167e81780d5142f1d70341939bcac1a881ad43f1d9e350c0642f80a0ac301411a6964c17c0191c1ab70c050946619e10cf411bc84b6445b81588a57a872a5c37a1c300ca51cd20802ab3e567ea18f00c7c0755620fa1c4813bce46e151c3ee52257017807434433c032a02fe80bc02e192621b32d09492acfd42e2a1d490e181d2613f685e0039521cb10e180710071f81c7a65bc10050f2c0798079b03c3d0f0cc35c5b0b90cf059fa863c031f01d490eaa870c0389038981c8c072a03a481c44868c1a6e883f0bc702680223a9404ba7639ed29e859fa4aa44912ab3e8603a341da4dc8640064301f110f9c8bc71b4d238e96c968e1b045d0397cb1542f1ca4cc3692094d81f181ef6acfd0d55b01584a32195017f40bc7239ea3e7d6d348e3b5b25a3878095c34b494910ef6077d03bf88e7a3b5e0eec0fdf9e494a0e6927a35181bb636f20c030c0643789b12820021289a2868cd72908a1024089408960226022680eca076903b903ba81dec0efa077f02018080c04a5291894761180c8d064342018a40c18d2140de50c06468321810a4265218434201a500c880cae46fba37e90d480d4e03848377ca1e251422813213280998099a076722a3c0bcc5047a0cf0d06434e034590e0a86a46639064502bf37a1820021289a2c688e60473811d011d408eb03b303c1c1e340f1f03cb01e601e6c0807040701290129e519e42650133013340ace02b481e05151e51d628ec347b10b481baf4322837d91a8c0d6a05b3b4a3a8f283419195c8646034e13dd96e7518c21a0c8df646fba37e91a8c06a406a701c100dd80ddf068b234e86d802ffe180ccf2a1a0d0c06468321a10a05c51ab46fb237dd0df88dfa46a301a900d4c0d4e06cb81bc41bfe0d57036301b840d540ddf28dd23238a190060c462b82cd913d621da08b051af432201798a3640786428f0223a331c30190a1484d99f8b0c064306218b00a64336a180c8d064657232381a5e06440314818310de28d4606ed944a4a0562ffe180c8d0668be032b96f94069c0314946490c880c8f030624aae3cd434191a2cb6df4382219181a8c46309ea30c064683346081a2cb6df4382218701a8c0db6166f0d064697940b80c8806025c02d07e8683237d91bee86fc46fd235180d4806a606a701c101b2c0d6706ef93c7c9e2e86014547834e81a2cd0f10293017980f12866a2087b60da8a8945691bec8dfa4dd6a35181a9c380a1c1496108603232b96f940629289525f380c8c0c8f24760601860323419132c16f5435b235bd0d380629035301aa038f20de607078602865742e3a891c2f79c38c34191bec8d460ef6a1a1017bc50f103308191141541005180e8af702be02be80eec0fdf03f881fd0103c0c1e27010f47849da2f1e311523627a0437d88c708c8f195d0c0646832dd886db4100109448d0667cf21a100d2850a844730239c08e808ea03b303c1c1e340f1f03cb01e601e6c080728171430c195c8df646fba1bf11bf48d46035201a981a9c0d970378836581ace0ddf0b98a30bca1e250d2434b014980f128545287901805099404cc02f01324c3c0c2fba877434190ad206990c050d06686922f6c0d2c05fe029313c5d0f128a8f02f3012100cd450da059ba2bec0ba48e9743860d8351c7ebd76086239884603ab3f0185c8670062d8e24e649c1809505484cc0567019880f028a6703c4a2a3c98da3c5a0be0057e05ffa16a50b6816620c880c8e060323419a174507e0301234bc2b1832ba1a0c84ca0266015a40f028a8f02f3140b0a1028d0646fba37e90d480d4e06cb0377c17fe86969ef15026426502658132e04cc04cd02b380ad2371e4200212891a0c844a044b011301134076503b481dc81dd40ef6077d03bf8100c0406076722a3c0bcc4c8828239419ca10686dc4353037780df8370517ff0d06683c032b91a5e0bff46eda1bb91a8c06a40378836ba791c30191bec8df746a301a900d620d970378836b80c188586064f01661166e8eda462d010c67cec30191a0c86440657237dd0df88dfa435201a981a9c06b00363036580d5406dc06ef823f80a120bff476ba1a58a09a0b37461f014a06c1a1dba0862087667cf81db90908066aa0630c0642ff140bd0c880cae46fba1bf1505486a40353019780cc40c3b030f01b180db8076e624002cdd09080ed742188128598db312aa0588db660c386dca8138dc811a8c06d602c3370c8ac60c06a81231870b8e5407c91b0380a27a025f38301410010944844a044b011300eca076903b903ba81dec0efa077f02018080c04a5025401de19ffc060146eda1bb91bbc8ddf46a301a900d4c0d4e0378836b80db80dfa065721912791c301917dc4ff346eda377d1a8c0d4e0378837e80c9c41b3195d0c064683218091a5e0696034c832b91bec8df7437e237e91bf68d46035201a981a9c06a8035881bc40d6006c606cb01aa81ace06dc06d5035780a12056c664183b5d156c051e03270183116ce05e027e183b3911fc0a8f02681324c0edc852844db030f810ec2cde1a0e865427d3a10c4151c3ee522570e8645a1ecc43619e019f019f4063c167ea1d491d4c8ea743860386c1c3c072a075b01d900ec0440c0693a329c69fc3019166e893a424e230f811fe891b4298852584db052897044f97876721230151e04d01b4d829a876fc100109448cae679d93d6d099409970266015a49eeccc774dd78239811ce08ea03b303c1c1e340f1f03cb01e601e6c078145478179822d486f146a301b280dfc0cc702931324c3c4d3d8c9ee6227b2deb0400440393db99ed0c1a81bb74c854b63a1c111a8c06d606db4f2386032187083500db606ebcf2d868321bc51bcc8d4603530375c1bb607066e2d37ca27a921bc51bcc8d460353036981bb607066ed91876425121c110e0c8e0f46a301a980d500d6606eb8376c0d4a0d6f030122f9909484337250691cd490108f47079d81e0a3f8c12891a0c84a5064f834590e088d4606db0375c1bb64a0e460326ebc0c380be602cc22dbc5ffc1a700c52db7e147c39f602a3149aa1d9840084474eed8603218310b0c062a0b310d064301218050d2c0d3a1a2d436686ef2b3e548a8b3e82002128911ce0474049b878184fda1ca91cac870c070d931a11cbe0aaf82fd040144a32226c089c089e077d81db11db68448046f238bd0e30870c070d81cc80ea40e5f08a907ecd15b605700513a13f02864e5e51dbc9152427081d496dcc143208028c07457782bd815ee057c057d018581dd40f1f03d901fc40fe8081e060f02df89c048a2f028c0146415ae056602b4015a81f2c87c042a3013400bc204a244a32341917f40674271a9240892544ce21b4d81f699d120fda422f1384c11bc88bf0467812d91c7e8720439121c301c360712038e01ca81cf40745075b81d380ea2076102502128527fa4e3a424402fb8175405fc467fa34dc158c065e02e702bb916cc8a170643827ed09d24e900300219389d2686a6035b035dc0e0c04c530d30d9a0380819b05354376d0ddc8d46035201ae83bda87099c7904a2432a02fe80b484e41422813914996e84a04250a38fd0e4087224244011e40e180e1b038901d241d2e074e03b082d9c0b8a0471445f9395c9cc8060046eda1bb91a8c06a406b501ae80d7204c59c8d0d064683a2f6c0be00b9e46670349d1a6e1a72468b213150e0a86a41aed04a246832341d17dc0bef02fc0175919bc0d27434a034590e088e0f46a301aa00d700d6f2721095b838e2d92d0e1938520be212f2128c88de42348233c2b607a82098a186d0d350d0742eb3343d19bc0c961a4f0aaf045d138bc9c0c065405fd4e2d863f9388c59f412080942871c471da1c301c3c0e3f038c83a58867a7a721cfe8741474321c301c3c0712071f83af80e320e7b072d07e7127fa050045130aee871fce048683b29fd170c4cef4717a1c619254865203860386c1d7c07469bed2f5d996f048202fa46b084a32ddee69bc2a3c178e04d09bef38161bff1026881c28d4606b501bc430f90ce216fd37d21a4e8beb0b630c0666b62319c6ccc07da66c5136709bce85a41a59a973d0c30456b1bb704a2468323f69833e07ec5987330380de28de646a301a98551006ca06d30375c1bb606b6038303e9914ee0a3e26da0180117de05f8068b2256d0d28055104b7015b19b4a8ab7038603e590e380e4e039501285996e9611423c81c89135c04e8429421c4808bc065e03b084ff58fdc341917b646b0423c812089b4a870c039503a5c2c228b9e44d7019780a50b792747709464683a38fc1d7c4d37425b332dd17ee1ee354c50d0760cf81fb1661c86f146a30376c99988e3f439021c890e180e1b038903adc0e9c07612660a4ed856702b582dea8d6b435b21a900d4c06cc06f30cc380fd88a3e059f239fd0e848e86438601c400e240ebe038f03aec1cb413fd025021a050a008488066b813a45354dec81fb4b78326760e0589a528df646fba37e91a8c06a406a701bc40e0806b906d51353517b646b0424203e993bda8d06434201a6430da865107cb2da6c0fb48a7754eb0d06432a01801586e8bee05f7825b894d20d16434a02a9c9a664d37438601c700eb004a1665ba193008f24d0f422804bc84a3238fc1d36494b096d0c064327018310c88282a432f019881f4c848402aac6ed8683a32b994360c87064f819440f80c72847cb2da6c0fb4cd02030022fb808bc4d0f265ba1c711c74870c070d83a6c1d7c074c02eb332fcfecc341d1c7e8720439121c301c36071203a281d380ec20b6642eb22f9cfecc1289180c8d0645ed834bc17f646b06642a3459835684790242030e8186e070444bb83e991a8c0a7735df046905c31316e6354e05899c28bde030122ed80fd8ccd5561ba25b892040c7f167d0d06464f834590e088d4606fb032b9190e4cd4030122ed80fd8ca1b83610bdb266781fb1176c4c028c1105c4059da5ff02d84341d996e871c471d21c301c360e9b075f01d30997e0d2742fd033782eb42519199c0b9e45ed82fa80c0084b645f7494b886e894683391325de18c2a387432433c1f729310d90c2863c167ea1d491d4c8ea743860386c1c3c0748075b01cb80e880b46264d2233808d00469023704c000a084ea6128c88de4fce4863967eab3f10ea486a1826504840335104220e9c1e911d9e078103c103cec1e8e1a7494c90c8e98f10c8e02f837a284cf4a46a098a326dbc4c100109448896044b846c825123419152c0a9703c6012980d110b6616cebe9a2dea8d6a435b235bd1a8c06a60354037d81bcc0e0f98d305e68211385194b7055c5d350b862b0f0b7f90a70946471f93ff8335033382ad428fa471c12891a0c854902a502a58152e04a60344149aa4d60b7a826837968717a4b6c180e8e2f438ca1c690e180e1e038903af81d74d8d20d02868243381edc8339053882aac1d982ca02a3898564c30261c130fe613d30e40bc0300e0d55c8578517814600a3207ca47bfaacf90bc0b8860862439e46db235181ad44c2642b510d99cd1c176817760f4666142e865216413301e8cb9a302f340c7a612210c40bc117ba0bc01aab17108c038602b2fba08028c0760601184d094284a0471fa1c814044849103860386c18340414439501ca40840592e1a0c8bb6198721bc51bccb8ae46a301a9817de0ddb03830e1cc68b412891a0cb7f7065732fd0191e0c9f068b21c111a8c0ddb03012180517be5942195c8c8f44f74bed43f001fc01fcd2b9a0ca21f2a97ce8f5f03dc83dde5734f888200cdc30300c1005180e8d0765d4a18480c8006410321032180d240efa03cc0306c183e068c22ce24a6c6d34871c471d238ed0e180e1b070f0385c1c7e0e27072781d300e324bac24291286d97740fab65dd8105109d0104a04fda3ee913bc2e9a455b87ce822e4ae48200a2519090841bc0335012d997620414422e4ae5884f2119411bc85ae05af05d28633818e8347267d2080289464683b2d6918ce4b5f454d02a6c0ee40f1a07eb012c096c40fc65987231b80c7006f146f32379d0de88d460353035380d5038e7036281b281b4c06fe06c381c180d920d4f03e922a7c960c4b74438e238ed0e3ccb2b0386038780e200e17038b01c640e583015046f2140110b4235a080284a14250211e4120e04910249010510fb08e17453b8ba690e183b04455b8414d191e0a06868504015e13a17124d5cda691c7c871203af0f3ad763c301d1a0e8bfa242905f3896704b20432e032e80d200f36030801a386d34ca64038e238ed0e180e1e073f03a6c0ea00719089a8e6759436849106fb22ebd1a8c0bee02fe2180112fede2a080084a2444b0113094368df646fba35180d481ded43630323c154c14260e388e3b4386038780e7207192086129fc0fb087c9455bae9a84a32341d95cc8a9a054d9286d59fa38fc06fb237dd0fa48d46035201b080de20704036312c2c0fb0849220dec10c8603234195d348ab7055d4a838200a114008b84af8020a243051c2e8492038601f6120a6ae9a44d702adcb27410011a0c884702488206d094084dc038e21429141c870c0647828190e720d1642af104305d341f628c44da6a162e58da162e09070423226b80ca3286695ba07e48cc74ad545c312b5d1efc845e219e0472881dadb39b4d529e8128cacfd2331a12c01efc845e255230cf01c2e8e1a655608de84a32341d17ac0bd702f602f681ff40ffe025883d3909a02b6703fca2a3c94d207dc654a83e1d0a3c045e253d12a8d170c433c167e8237995488e17470d21c301c36071c0395038b80940ab3e024888d6a53f04018200a11c91c5e8718438ca1c301c360e1e070b81d181c7605b1425022c5d9bb52148180c8d06653d129c159fa0ab7055d0e3f594368df646fba35180d4806c2037881c100d8c0a06068b3120113744366170c561690ae872c438801c7a539c10050ea48755438601c480e3807110250a1281120ecdda94d207dc574d03ea971fa848408d9acfd83390124809408baf4f9e871c84a32165094bc4a5b44af9282c7a74251912bc4a0b0f454a5503d483d3c56ce07a5451f43dc84a32134093d884ae25230ad9c8b380a8f252512920946c1f0a0b8928e20a3d21860a3c08ba94870505251602a3e51e411c90e328e1e071d81285094084918c054a3055b391670946c0fda07fbc193845d812080be836d24250a15c4dfa41fb00ff00fee24d4b79683da22a3c090404a1471d238ed1c360e1e072381c6456ce0f6b42e2022ec0be8047242b8897e86572191a508c37d91bee8d46035201b080d8c0a0622401ded86572323c193e064e6dbf04a264981bca8200a2519180ec9ec42090226c089c089f077d81e001dde84d024f6a171011be8e2f438c21c650e180e1b070f01d480e8c074124f722c38167685b242c81307a4778c0795b387798200a251993a68827023b023b80f32079c079321340093c871c438f21c300e20075203a11036856ce1e52180ec0e309fe82cfd20de378d0d0309464683b267117ac0bd702f602f681fbe0ffa068d01fd909a02b6703fca1710151e0c07432a02c388d60890724d8926d50e180e7f03a281d600b4085b04310064c8200a385c1d3617dd0829051e0ac4211780e309f190b63135f1d1f10d1084c98298200a28f86c1a2cfd431e018f825360752493baaded0e18040e072704e8a4b121f841f9e0fd607e321340151e499242e20ad9c3f2526200940871c438f21c300e200e1703a901d08210f0f6209220a3e0200a301d92de8590058f8ad9c0fc8c975020a2385d0e22870c0389039fc0eaa0c2e4843906f8603a4345921e845c031004b742394100592ce870c070b81051120e058a1b7884a18200a39fc91d40b3f4b0304148200a2519180e84d024a422bd815ee0afa03f63252816768e7f43a0b24090e180e1e0573838fc1d3607190238a12d90990091f175d05c415b38fdaa47d3248c0ff00fee15b383fa9151e38161b4d21c710e1804a244a3238fc096c897f048f8128191e496ed20bb0256d926086744e2f0c064301304180be40cae50c311b484a3238bd0e32870c070f038fc1c76619691f22b67248821710922845fa4603a341d0cb80cba2486a1518147c059124759084822e02a3c147c09076da50ff791cb045c1f1004728200b23900828c8fb1c2f0e7f43a0a1c301c3c0e17071f81c66430c25191cfe8742438601c401c7e071e30cb0a8f298b48f855b3c59c9bcb21fe156ce0ff75e9d317d5e13c1f050a3c045e6ebb106f0f9d8b3fa06b0d079c290d06838641988200a38bc1cfe0472441f8b3b82a340c88248c5ec8b08a1ca91cae872c4386038780e200e3f038c81c7883c428fa2d54301d1a0e8496242821768177605dc046b91ed8918a8615068f81a400f0007f8451f0112018fe2b678b5109464683a2d9c702c2b6722ce1216c916e8bd603be03f7c151c3b341e194575a43d83c980fd80eef07e303fa974323a1a0547028f87d484888431f0b3f50ea48ea74386038781c5e074503ac01c840e880b47244d81f0508bc37563dc504014251225190ca805050b768256d907c097f0300306ad096c8bdb034a022ec0c980651046f2f8cc5b34f19d8b4443ff17108c038875e07c1580a83e9d1f2e8a9f055b8507cb9cd219d1dce078e03f081f91151c0c7f051f01120784e8e7f474321c300e240e1703a90396890ae3015242f0f7e8547031fc87743c328bd704b645fb3e6484a3211c97c386e5a0f92973957ae458f83da27fd818fe0a3e8bad04014603a14017b7214068c4832ba1b4c97cc1b55484a630e118a070ce060242f8c5a3a41da5f382dda06024300a6164908520fa18fe3bbe7e3a39a0208bb1ed23cbc12890bf047b612b747e622ce120dc147d20b208028c07457b02bdc0af8077603c881f841fbe0fda63fd07c0a41501db2408c1005180ec81844d5026ac09ac0f6b43da27fd818fe0a8e022f027fd3fc08e5742b9038780e325622128cc80744b30259c34f80f26463fc78187c383df80f8c0f0e03e123d580f82be92022443bea39a879e8200a301d8fe28af6057b815f00eec07b203f083f7c1fb4c7fa239a8f47a3f301fb10a3c045e02e206ad418fe059e5e0fc6ba8200a25198f96889b022701da80ef2c7cc428f11f988fa43bbe8c4c47d75f8ea1a890d4a8d4603530376c1bec479a43830180975fe0cae43224595a3da11e698f2e0d460378c11e82240171008e08719470f01d04bdf51cd4767c14788e8a477f23c6b1eb5171c0c0646832e058820c06024300a32b91a7605f805b7819100c3836ec02cc1165512dc3e9187f741012093018090c02c11760ee25f4c37e41e881e9c0f4f23d4217823c643019702c41060300a32b917de05f805b7818700ca236ec02cc01e9118fee2221bb60df623c586028200237d90df89b6946a301a9808040438037881b7089ed1e223bb41ea5d0d43419195c8d2f8e770d0646efadcb51a9c0dfa0657234be31dc17922f5cfc7459b41001180c8f5f07b701ee408080c0e079d31dbc0c04860146833041817de0cae4697b78986832376d0ddc8dde46efa1bc16e5a8d46035201a981a9c06a806b50365c1b760dc70373037fc0e080d57035c81b181b2c0dae037081c241ace06dc0703037e81b564563465721a54094485f805b78171812b6896e1d288dbddf4ac12588e6a8f5f07b701ee41eee05461cd3473c9b0bc73682f0c6639bc4a34190d080d3b1b96860185e3c61382f0c7288200a385c0e64041444ef0a2e872f2397d0e180e1b03a90395859fa140608028946638791c0108220412025a025a81df6078003b62223814764719026810248717a1c650e34870c070f01c480ea40ebe075d0b3f5bca41005128c88260413811d811dc096604b381e640f380f0e454782238127e8a3b8c4546ea2365a1ee01fbe0ffa07ff03e1d0ff28a8f0447013408dd8465420b3a3ea914be05550242019a883b212868da646b10fed09464683a15300a9c07b103f083f3c1fac07e447bf22238151e46d15bfb832b9190e051e022f0286d1cbc870c03a90b3f6270413400a3d06ca09a0465403e9212100942a9918b3704014603b1ab915ec0afa054782238836007ec426811ac4702c4654030123e9917b604848d610472438c2386c0e8c05b242d8a321c17b61bad195d38168c1104a160888b9f8200a301d8d1e89aa04d5813581ed68f56444702a3c128c84d0028f0117813f6872a472b2395d0e58870c070d838780e200e3f072f81c640e3c1ee2428621281098cdce6171c4654044701518147c466c026811a180f89198e8d0807fa8cc7045e2340212101f57198e080289464250a1c711c748e3b43860386c1c3c0e17071f8389c1c8e0719209482379096c8465020a2138a0c1c301d1a0e8cb7065d81f191f5c84d002420a649ccbc1005128cae192311013406f22b62602502128559fa89070753a10511c3c048e5a8104a2460323419702c4106030121805195c8d2f22c827c2d1a7604b904bb8ebfd6f128d460383230e8186e06ca03530293d0a5086c88c7538160c050a770a410a7b70c30d0646e7037d88c608cae45ef01a542e4cb3f5003430191b9c06f906fb032b90c928c37030e05ca82f71187030145fd47e3b1882180cb7a41a0d071c619d40c585db11828700b1822836a32ba180c8d0646eda377d1a8c0d4e037881c101bf4de966d3840c502502128508028946448f812443556da0e0bdc1bad6f950c064300a180917bc0bdf1b8998048200a251908e4907f0717a10510e1804805fbd059402e211670151e40d88be50ae703a1261262f6cda4835561f4c4c2539198633bad59c5084a1848fc19a8200a2519147c45b222eb116a08ba08a8e0413811d808f0079445870f09d0e808e1b03a60f0b90ba28be703341f398200a301d135409ab07b5b16904ff41005180ec5a80547116d915ec0af7040f030781fb48b3e5f0b039fd0e808742474321c301c360710038903af81c9e0ebb072d04ff430fc1a0a7a742e1918070b885ea441005128c889b022701de50b883c274844847082a301342057c301d0c28079c1e9d0ff7948abc2790c6c595854745a085ddc56682f006aac5c42300e7b7b41031a0f09464683a153015360f7e5c1187d2a2c802f990c0286ec435206ee9b78180483d881f841f8c87e4451f017900b880b0e02d0239fd1d0cbc26038601c480fb08e1703a90396814f40ab70b08a14010ad8c0b1054f87d2a0810d0784a32341d0bd80bda079783fe809620d1a03fb21791e3d43518a4e417e0262c34191bb68d4635dd4371598725711f8ec1001180c881a026902698134e04d403b503ddc08080c0e0304912848a4ec553051f454c853b02a180a880f5b47ad2c5cd0aa0c8865c00c48003d5219588a848a7e053d03d691eb6c50b46f345325f728195416ce453607b5216888a6a843102cb07bd070e416e60b48c9da1274849c424443ae87b3a11203dde1ef4032a85df02b100f6a432883d5d2b0ccb961a0cc49f225ab13ec1a2c8d37032803d5d151c450f0683314400f548519223f81a7814cc056c47ada2a7c157e04ee21fc8f5aa284a29f814f40f5a47ada2afc09dd0fe61eaebee50bbe1140c567c84318733072a472bae1bd0e180e1e056f83af81cf7107a1a0c8684224001ea989940a8e03361138089d6856a053f032b970ce0f5a4643908887b54341989b00cae5c338321c0d2a069807b52149408bc42211eb50e5e472fa1c301c360e1703a9039587344f6f60a30056607aba29981eb68abf0277019c887f22fac619881c307344072a567d0d0642a0819e919ec8660032f01a541eb48cae42a201384146c0cdb623f2297c62e6bb100280a10c41274c360868b0d0647b3a327c1a2c86942240112b43d54fb94bbe42a380bc41aab17d49128d8106065e07ad229f80aa21496151c05e25a1f0c67224ba3419145e051c051d832b91eae87aa46479aed8683311b81ed48a8e063f8b3f50c7807524753a1d550e180e1e0389038bc0e54072103889120c0f54c4802e65177c1cd1110311bcc1465c44c1a70683434191a2c8cdb434b01a54197e0d2e18b9a32b90b0c051902b302cdd08b20532449704bc86832341d151c2cfd43a923a9d0eaa870c070f01c481d6e0760038884ff47344445642f8817c062e60d1647ada17801a6e0672656944004200a34190b280c9f032890ef41a2c8f574657214640acc056802b501ea90d34865e2216219e90cc00cdb47ad2297c0a88055502708ec4013f689df04ef04048082888b70487040690e6c8e6e43860386c1c7e07180bbe13cc8547019b059fa863c031f0fb9414cc07524bbe03d6d0e1804ee039504d884fdc25191a0c8d0746b50365c0e080d16469b8349d0ab00aee42b102afc096c8f5b44b7317386a30376d0c6c100508bc1ee2423301051260013cc13f704004603215e00af216620be06e9a18fe3d9e35563c311cc3bae382f13ceb82512251e06bd0fa573448e17438721c301c3c072a073d01c840ec004fe4bbe04ff415dc8556052bbfd88683b08d184a0072a472ba5df00e180e1e039c83af81cf613fd1fe2c26d82e202c3a0c4c1228122d0f2208028b3f42d021645802431fc0bc50eea167489464603af7610b1204ae061721255007c1624a8dc7ecc2384100109448ddb46ef235180d4c06a206b50359c2f00206e0bc8f4ea1a0ca18d464741098200a301d15ec0af703f086ad4151d067e166e8b36420e010a840dc1781cc3c1289147c3fb221d30256d11ec0f5a42f040828245019441eb68f57433902afc09dc1f0d485b04004603215e00af216660bc0eb46166c8b6f0300adb751bb6848806a30365c0e0839a2470d21c391c360e1e039301ce80e42076004a3234191a0e8c9f068b21a501a4e8ac621bc012d912dc317307ada2a1809dcdde6119e4c06180cc371059ba2cd90c540b6f86e10c6e74310400460321805715c36dd46eda183108540d4602c095ef836e236e90d4c0d4e06ef01ad21a041689431a8b6a0b9d0dde8200ae1ec3dde2b3e4395239591cae870c070d838781c2e0e27072383a58868c041442330277811bc9f9c097c228588e341389b76c12890be2096f16af09ae141f05e45e3741da0c0339708187409a75a904693f390e2f4f7a21c300ea4b3f68134eb927e3a61c6180c8fdb0879258c4306411207f7c38695f60387e18fe2cfd43f121d491d4c8ea743aaa17001776070c070d838780e24072a039b039e80ec4073a039081d800e2213fd218a01f45862a177c29350a36851d040144a32341d85e809fb44d70271c09c2041443df2146424348c87032403f1d85ee42fc456d015840ac00d27425b2333c17d634da1a0e8aee45570349d19bf0bd615bc0672024a053a8200a13c013f404ee020a21f21082a0518064f10ba10ae4066a76650c064a4d210e885be855503df25244257ac1eb0c190d074577215840a6c0d2746678a5b8603b0940850207e242e010ac109e004f1027701f210a3042ba215d81e8509984266439521cb10e18071003a903aec185c8c2f0a49235181b4c273e453f10acc3e8cbd7615b41005180e8ebe4d43076089fe817982b8108d627fa066903390cfe8603a341d0a00872a472b2395d0e58870c070d838780e200e17039c81d481d7c0e6e073d81c782ef8149a44cd028d8852493fd2136a337c0ce20d274617305f2138c1f45851c07a142f3409b85dd810e814fc273e46d321b511b548d460353035380d440d6703573fb8a12881e8509984266439521cb10e180710075f03aec27fa05e40ae901a093f7c8cce82810aae02720296d14dc2bba1a0ebb1a46678349d0ac20aee429505388280a90b40a00c23404d701f2109e004f103e8a146026000a7e139f21ef91b4c8da746a301a90292486c603230a0f97aec2468200a301d1c7e87214386038780e54070e07538f030280c301d846c8e17438721c450e180e1e038901ca81d6e076003aa8140109e20c2e45e715d285e70d9de04dc301d0a0285004bdda139009e24bee7e3a409a16a907a1a0f0829e80fa28faf567ea1d490e180e5e2110211780aaa7d120f7c86460a4901f2109dc0abf6a150c064282811780c928c2f061b830e884060faf453d029dc0f4287d142aa81384143c8e5e472fa1c301c360e17072b090b0280c301d14be41f403d0b07840fa285550270828791cbc8e5f43860386c0ea40e5674a104961b0b815095eba0a4f447d8116811b639f6261d114f46a3011840d58eb5214f40a7703d0a1f4508920bce73110a7e047d09cf9127497d30da941da453f38499cca84a2838e238e90e180e1b039a039b931bd072d0e388e3a43860386c0e68417447372638849f21285123e04911cc52110883348e17470fa15580e180710039b039ad31bc77bc250422ec0aac05f40dfba58b97314911b1c8d0c064c060d068322060c8ac4217120c8c1005180e8af6057b906983e0477843bc6a1861b579876858d881ba0d08fda8603a341d0c800c862c4f051e0447be169e760b3e8603a341d0c820c8630dd0401481989468200a385c1d360414424885d884a330609b41438bd0e32870c070f0385c0ea4074108439f4c9f070421de9d435180d4c06f103823778858b88468843b038d1d4e84825a83051e045d050c8603a341d0ea40ebe061723358693c1ba182d81baa1a0e8e17075f104e9731438dd455707f6517d435180d4c06f1038201bf0b63c1005128c8c074683a2f580bd8077c079781ee01fbe0ffa07ff03d391f5487dc47c3a19a80aaa048402e823a5d0e988e9a43860386c0e240e17039c81d480eb80738052f2273809cc0c2e420a219c4092004f482410c074683a1d481d7c0c2e46730d2784a3238fc0e6804b657ae81488123e34b60a5d070c76670c064324a183125561be61a0c8c8f02a905f8868b422f9bc64376c1bed04761ad486b646a301a981bec0de6823d0cff456f853aa08d81809822e18061bb6b6af06033040608543419195c8d2f706b0752075f0421ca50438e91c361d320aec2f5d4dd10cff83390124829ccdf643064dce86edc12486d5cd8461bf48d4e06ef9e9a834881a49d92c30191bbc8ddf4353035380db80dfa705f0c06468321828182c0caf032c01964196c0689034503bfc0f340f3703de01fa81fce07fe07ff81814181e06850687027ae0694421d111e46ce0d580dd706fb0d86411b68cae5c07060082e202c39bbd4da48843c25b9eefc1a090d028cde0d4d2022a04681ea10a8c39b2818d40c75b4e2bd750e428e1e0753acfd9b4911529cb83791a05640ae838e24b6e0604da48355639194603a1c710e3c8e3e553121c300e200712075f01cb00ebc13fd0280a14016ffe1a060802951d180f0b872f9f04d005e3b791967ea18f80c7807524753a1d550e180e1e0389038bc0e380e4e039501c840e222f5d051f40999b6684019be604008200a2519178e390b0250a128124eeab7b42100123808581f9d09d104961fdd229d814f40a7e07dda1f597f8440804218c08182f10e519cc3c19ca032425191a0ec04e44bf819c880c88a3e1cd12385d0e1c87114386038780e240e7a075b81c840ec007550bbe012d927fa2cfd02ab033f915dc8ccf02b08d27851f032680ca20f9e455f813b880b0acfd43a92d4290e1804e122a9242d5dffa395d76349fbe42ab0267c1c3c0cfb073d8aee8251300418052403f04ada35a91a8c0db61b2d83fbd0ca20f9e4224019c80bc490d2128c8d0744b7019a8147c3fd81cd105eed0e548e575d8d21c301c3c0cdf071f83af81cf60d27425b25df027fa0aae30cd0c7f167ea3fbd0ea48ea64753a1d510e180e1b070f01c401d6e073a039081d801cd613fd02513005012b6b8311ad5094644b7012d90bc0f8c6128c8d074300a376d1bbc8ddf46a301a981a9c0d6a036e037e821b08cae44b703268190e066a051f0fa55166e8afb1fec0e6887fc6acfd43a923a991d4e870c070d838781cf40764039081d80096c977c09fe8158015dc8aae0693a337c17ee34fe180e97bb4395239597634870c070d819c40ea407561d938c2e84a32341d1c2e870e4388a1c301c3c0712073d03adc0e42076003aa812d92ef813fd167e8158019fc8aee466f82ab8693c176817760fef463f8b884601c2e1917d4bc109f7f82a39fdb4236d75c2eb52147c3f0a1faf8fec1734485e035573fa442ed02eec1fdebd3a17108b864601c3fa207fb2f6f47e32cb967f188b677f3905e205c382c7c35563c285e133df982fc0d8210c028abb1f90215701bb68f9e47dda3518485a8672035107ef97e3a05e21fdf040042512256d1ad48d6b435b235180d4806a606b301b281b6c0ddb06bf01b300da406a50300a2d9c6c108b6f032882af97ee2049c429a210984ed41001122c081b5fb5afc74105efd9e0800893a459b020dc1fdebf6442f12e199b04215900bc405251cc387d68251231fc59fa8fef43a923a991d4e875545dd81c301c360e1e0389038bc1cf40eb703b201c840ec0071109fe8e6887e7c8d4606db0376c0c0285f804ada1ad90d4c06a51f8eb65b84a321a881ad40d9706dd8371c21b0897f025b2fc601fecbf1c5f8e8fc805fae0fbb44a32341d0bc00672067fa33381a4e85fa02b082bb91a7e84be023922ddc46f41289098804c16dbb148b08011ea05845222e80c901f16080084a242d20fb7c117605a2046f217e06c1088bf0260816e56dba884e291505740bbe238fd0e42870c070f01ca80e1c0ea71cd10b3f580b41289128e096e051f0fa5508008bbb1f7003fd90be21bad0301232b91bb68dde5a64a35180d4c06a206b381b7029160400424e22cdd0854d0420e428e1e038703a9c7344d84a151cfb660ea48ea74386038781c5e07213785040144a3217805c3239a21f520fac559fa8752475323a9d0ea8870c070d838780e200e2f075b839980e740721039701d801cd61135025b24ff47c62360847dda2ad8156e0f9e4467823793dc4045c05038105113bc289e730e2e2118070ee5c602a07d647dda3e7911ec0550029322adc2d54365a180e85760bbe238fd0e40872143860386c1c3c0eb707538b3f40d02b7ba5c0786829eefa319c6aa6fa460b88f8c2128c865405fd031fc0f6807ec03fb03bbc1e4c0fee07e303d9c0ff03e5b07f52f994147c2cfd431e01f050ea48ea64753a1d550e180e1b070f01c481c5e074903a403ad80e4207440388812d92ef80b461cd10f8710b8a846805fb0f99046f45f390d2c10050ca808b7020a28015164c05620563832985bdc25191a0e8a3e167ea2a380ea48ea743aaa1c301c3c07120717838d81cee0e7a074b81d880e4207600388812d92ef813fd1cd1017803c4a1ee20238a237908b80b5f05af016b87c6e866a06673ba7967e217491a6c8aae121f0b170fec0f978543bdfe8200a28f80890115243a923a9d0eaa870c070f01c481c5e0721038885df008e4909e7bff0e2f4bbca1c301d0e2d1e0802851e0239211c5116e0465082905c4059da39fd0e82870c070f038fc0e326f0e080287524753a1d550e180e1e0389038bc1cfe0721038882ced2ef8059102392117020a41580124eda8a08bc158842b9050c8200a301d167e8e7f43a0a1d091d0c870c070f01c400e240e3f039401d481d7c0719075d839682ef8301509fe811c50a008681442d018c44f542a39eeac301d0b20059c0617219a02c5819fa5fba8b1f05c3bcfd9e40a29e87b6e8caf077f83cdc0f7807ea07f381ff81ffe0fef45df8bc6c79d82e2118070eb58784e0ff65845219200f8a851e0200a301d2c22850044e301388a8dc17801a0ebd251ea38f6b10d2206921d92af57c42ce23e9431b04014603af68515ec0af703f081fb11fbe07f41e7606ad459f4f679089007b4786509464683af6407afe8bd602f602f680ef80f2f0258834680fecbc7a5eafaf60877381e380f620fd607e322d9c7888bc27473fa3a190e180712070b81d481cb43015032887c99ebba3de80f68bcec1e1383dad56cebd5f43093d701eb423c9975b83d5f1e138973c3ca41fe179d6bd5f075da1c400e843c2712e78ff79eaf8f5841dde1aab18070b884602a78927a9cbc2f76810d0646eda1bb91bbe8d460352035380e08070906fd0f54030da0d16455386ee9416434190d08bbc235563adc18070b884784e25cf180a9f52826881da80f080f5f03d903db80f720f7707b3a1120147c3d2f1e822f09d0b880e7f43a0a1c301c3c0e3f038c85df008e4845c304706f04354036ac35563b0918070b8840ad8b015055b8f578200230197a0684d10269026980ed4078407af81ec81edc07b907bb83d9d7a1684311e83237790d4c06c1027caeb7078503c2707b52195593b413e10d8286a606ef0eb5875b83c2712e78f6a9da60ed28301c17d81e73a1779e15425191c2e8e1a438721c301c360e1e073f81d200e420744059d212d9161c0bf6023402d182de4f34c683c301d1a0e8cb7032e06809e64a17c40c00bcd84b26a31bc0de28de646a301a980dfc07081e43a1c180aa0ebee1a0cbc910657232381a76ed621cfe8742438601c401d7c0ebb09fe81a050d048cde3dc7040042512f2551a8c0d6606bd035fc0d940da606fb01bf80e103c9e4b26a31bc0de48de646f3a1a900d4c0d4e036901c180d923af5024d224581036bca31e53a159012ee0aa71d7d377382b622ae876b085f275ed0cc74332a2a9c09b43ad30ad90c064683260f06eaa21854657230e86e7086846ea506f103820593430ec8400437e21a980d8209f650c2a275c13ac36ca44db881b8683236980ad88d3e1dac23239e3f41780787c3c4078d30df6038406ee87624a6e60ca807f942e20f09d161c0e7f43a021c301c360e3f03a301d300eb205b142d827fc03790193278cc07f607e33c3a9e2c0f0f10ef80f2f03dc03f7c1ff40ffe03ee26ad0784c3c281e138f10c3fcc1005180e8ee703c701ec40fc20fcf07eb01f6135683c261e140f1110b88106f02d022cfd0b10059002c892fc83f22cb954b9e86552c610f5f07b73c3c83f501ff8193ef07a0c8ae2be1f6c87b403f603bbc1e4c0fee03fc06ad1e18c69f0d5a419c83556f04a75b8f09e08028946423b011e1c11418e47696e63a170ee6260b8861921cfe8e86438601c481c2e0752072d3c108bfc8e7f9db10f0251dfe0f3703de03f9c1ffe0fef47dda6aac5fba06720fdf07f5c08028c07451f058450a0084f102781a808603a341d77f28641064303fb91f748448051f063fcb30425190a00872a4386038fc0e72d7fa601c3bf64ffb3b218200a301d77d48af6057b81fb10fb49ab5059f219c81cfe9eaf0e851aab17108eb7070403b741df086ad077a6bb971eb7040144a32301d08ec0478079323c5d34f80a3e0280213c4185c866802c485d18200a341935683b9707db228f82c2285005cc3826b875c607d0447b0154077480d16434a0eef07770b7cf42c48139476b22cfa0cbc3b9e429424aa8377425191a0e86804dd28c8b81d6e875c475d21c301c360e1e071f83af80e780e7b025b24ff41a4e855a05638aee838221c191a8c06a6036501b20dd741978199c3b3f429422fb80d949c770c010c0743390c00c771a06804340a19a015d60c2e427885008200a2519180e8eb743ae21c301c360e3f039a01ce41cdc04b644938c0750a7284f002788148508288c2e43350e5f5121c09cf02b88a5e8200a301d0820076a0777a1dc135680a3e0b08a140109e20c2e4837827180ef2876c42f88192191042519180e8d07465b819701976078003ce0ecb83ef4217c20a434191a2c87044383235180d4c0df606f3059346eaa0cae5b72b6df8fa717a48c0721a890d4a8d4f46a301a980d500df6038301bd02c9a61da4b9e1de6180e86681be7830b90b202f1e459f21c48172e0e9e0bad09ae0a510c7f0fed0eb719ff040144fd013c0764c297a0d008eb74386038fc0e7204b642b01b9e82720625848704148603a3098184e0efb762704014603a26a8135607ae524f09ff836e0b37839521cb10e180710075f03aec27fa33fa0f32e28a180c8c4e195d072a472b21c301c360734073701489ccbc15400aa40f5a43d5228edcc3c34191a2c8cc7055d01480293434190c04860142f917df83328341917de0d1645538195434d4100109448d06425c823d80970047a1914818010ad8881b469f0aec81a2c84f8434d2323c27047b91d6a429e814fc1f420800849c449d2213dc0446aad7d4c39fd0e84870c038803af81d76e06a3556bf76736aeb460b82236a09f098080a493a4b73eb3a6c1d460eab51bb686ee46ef2377d1a8c06a40353035380d4406f103580359c0d5c08da446daeac875768f5e661d040042512256d73f404c01b6ea24d914fc041911ff0400425121298750e880f709f04004251218050c04baa542530ea1d101ee6fe1a0cba9747af01a18661c86f146a301ab01bae08db45f32e0380b480b67696704a244ada261c11b486ac46ad2356d1a8c06a4035301ac5d27435a91a8c06ac06ed8e01846d41289128e3a780300a180912ec08db4356235691ab68d46035201a980d620d6a749d04a246eda37791bbe8d460353035380d620d6703570236d12dec8d2080084a25d2b23d78101e184746eda37791bbe8d460353035380d620d6a06b381ab811b4ba5844a3823dd91a41289118c256e661c98f84378a35181bb6e01a17bec02a185c84f109fd0dae06b381b71d03ce91d0f7807ea07ffb9f19d21a1da40ee40efa73e33a3f426883d7c0f72e7c674740fee03da03f19d0d41a645f34170018dc0c6a05dd8e74074588f07078d01e60713a8a76053f0e689728c1e26743c854803d803ef81f9c330e5cd122a380de2b94606a301f451b4c0a7e4e7d3a1847b301f800fe039a245472e19998721bc50de48de65c57235180d4806a606b301b581b6c0ddb035901ad80e0c06025cfc810010944b9fa44a3817c409721871449b229e8123684020215016182ccc5940251412891a0c97a42fd3088e0f43088e079d83d3c0f4439a245471aab82a30e7a91e0e0f1a03cc2bc99cf3213441ebe07b9579339d01ce6215200f600fbe07e701f894858b30e438721bc51c3c39460a71a35180ec007d146d304ff44e7c8a7712758faf87ed83fad21e49631661d39c947b30e6fc3da490b11c2e870c075b8e7081fdc0fc6355739bf43f001fc0d5f4cc390de28de6437a235180d4c06a8035601ad81a9e7c96099839a61cd8a22383d44e6b8735a888e0f03088e1d9d39a546f321a980d6c088e03d081e98b7ac223879d469d1661c888e1e8d322b080305c273190bde70bb094645fd399284a322fe8164e05d642ec226382fe4155409c2296e093898710261095b82c602e790ba2897b0bed051a0c1e3827858f82c3859d4cc2c200c2c7c59fce584603c1005180eb97d1c8ea4ff50d420ebe4f8501c300e54e2ce08028c07475bae38475dc1005128c889b044f03b790ed88a3b027081554ff04301d0aec0aea17aea38fd0e42870c070f01ca81d6e0ea70280a14010d02b7ff0d05395642bb0bd751c7e8721439121c301c3c0712075b83a9dc7f4e46027fa39051c878301d0e380eb71c85a1a090e42872243348333c1c3c07120753b627838725709c82c1005128c8c07457b02bdc0eec079103f081fb11fbe07f1040f818441f4cb87c059f239fd0e848e86438601c400e240e3f039403af80e3c0ebb072d0bd7427fa04a04250a1a090902052c025b22478b25c11243fb411243fc41a09700ee46a0e22105271d4301e6cd610061d7c876043b0a1c301c3c0712038e01c380e44e42e0e180e3f03a90e2c408028946425021285120c04812ff50c07470ba1c450e180712075b81d5470561a0a1f548c075c73a2bac71e238dd470ba1c450e180712075b81d55c754301d0e388e3e438601c480ea4075e0340a1a090ce0d99208028c075c6e0e3750e38871e438601c400ea4072c7167337908030c07470ba1c450e180712038e01ca81d6e07550250a140509c8052c0617219c034041005180e8ee703c701f841f9e0fd603f223f19179c0a3e026801710213210d1020a2385d0e22870c038901ca81cfe07550280241bc6f662cfe0a02951d0a010e3e4389382d9c51a0148378a37991a8c06a606ed81ad8dd8c1e000f380ff743fc228f8fa8431386034dddc3fd4241c0904618e0aa408a7141d0400425123019102e040c0473811d00c1889374dcd86f18683a15d815bc2f5d439021c891c36071203b201d84ffbc323cc5c41ea41e9e078203d103d381d9e07a543cf23cf9151c1f4f4f70977c85e70f478717a1c650e180e1e070b81d481caec056179c3cee17bc180a117e7b8a0c8806610d350d0743952395d0e180e1e075f039ec27fad98e1a0c8684064706edc65741784767c17843d1430190c080c37066d8cef860323419700a06014c20a35181b6c0b37459b22bfc0c540d3b6dbf0bc702f107a482002128908a2096f040da213c49b4100109448d065c1aa1a101a5e05f20657237dd0df89c79435201a98098406b006b381b70126c8b37420e08ff8683234ec1a2c870446a3036d9b2dc2cdd0c3832ba180eaa624667819a5b13c1c11b85c18a859b45f600c02b7cb5b791b9982708a5a85cfa2c383ca43a5d0e98870c070d83af80eb813fd0340a1a090cd0df3e1bb68ddf46a3035380de2070406fd1876831237cf82512341912ec05a86f9b0d064342372b820c881b86679f0a82dc060186eda37791a8c06a6037881b70893c189101241a890d4a8d4f46a301a980d500df66ebf0df646fd26eb51a8c0d4e05ef02f7c1bbe60f6080084a24bcf8df842d8e870443832383d1a8c06a6035401ab00d4a0d6f2f2904004251237d91bf68d46035401a881ad45e82180c8d0646572326c0c540d16459b234bc0db8962b0c050c0758071f3c86978be6843718ea9b850602860323419195c9baf06470df011936062a068b2dabda5d430191a0c860c5b6fa1bc51a766e6a180e8e5603ae013f90d04868143189edc83190c2e86032341956ce96f546b521ad91ade8d46035301aa01bec0de60707832b90c8a0c8e2d852b69195d0cae54668b56871fa1c850e44870c070f01c481d6e0ea703b0b7949bc837918c06860c8603a2a3db1a417c9bb642a3db4141005151e2f1b66170630185d0aaf02413784864f986d8683234590c92870446a306f982fa097e8b7aa35a90d6c8d6f46a301a980d500df66e310bf6096d10870b410ce70a7506fc30ed0c074683a19000c8466d6094486d406ed037780ad8860044bb8be686832dda468b4dc70b7ac12891a0c869e069d815b13bc689770c010d46037881c10b6141c180de861da0e388e3b4386038781c7e0719046f222fcf4bc30191afe0c5613ed0c064683219100d300d2f030621bc50de48de6437a235180d4806a6035401ae01afe0da6036901ad81a9e09f744fb25bd46db615b26d5e345a155e12da180c860c5b6501bc5195c8d466ddd0946446782b18096c8aaf15dd06ee5af08ddf8251234191a5e06990657237e938f28d4e06d50377c6d3c15b20de2070430ed16f54e3c81ad91ade86a60354037981c1e61da17cc0d16469d8bff86a3036d80df20df60657219250c380b6f0b3117df1a0d0d065b82235181bec36fc46978cae8382012891a0c86024300adbc81a2cb6f630db0c06437c837d80e041caa195d05860b3104c4034b0dafd2c5a33da1a76341a30942cee17cc8d461baf06f90c93044225a30db6436e235180d4c186d06ef060283860e5e8603230e80c8809f75b5d235186bfc30192e50341a0938b28b0c0304004251218010988095b55d90206d106e041a097905c404478128508e4a98a1c7704a04ad08124020a41001180c8df6437e235180d4c06f103608183109a427de171c2f9a1a0c86d4037e015b10d3032ba180c8d06437881c101a2ca73e584821b51187406a6036089f786a3070482bb02b785eba8e3f439021c850e180e1b070f03adc0e740e6a0339014e519fe866a0a4304c40c032ec75b492cfd855fb65a8200a2519094284a0448381208123e04912067040144a321d491d4e87554386038780e24071c039081c44094284a0448f812446cce12da080289464603abc6c6c6004a142502241c090404144247363e8603a1c711c7c870c038901d481d7c075e09fe81a052ba40671185d04a14250212446cc2848008290492033915cb83348c2e857721560693c1005128c891f0248812d96ca2105216de2cda092406721b08812810e38870c039a01ce40a4214e61c7e8722501121c300e240b1653210946432a02fe80e388e3b4386038781c7e0719074b012d90b8a08cf08e304b6471fa1c850e44870c070f01c481d6e0ea703b084ff40d048668066736278603a1c711c7caa62438601c480cd00cce03a90bc786174301d090404a1438e238f959e6870c0389019a0199c075206172b3f578f41ab00b70236a0e428e1e038703a9c48582cfd3ddf04840335012480ce4b8060908066a170c8b3cc4858128609980a8e1a8183fd96ac235711adf2d7f41fde8c7f6bb9301d096d0400425122eec0c04b5ef44bb815b11b4c86d446a301a980d440d670a4598718200243611ad486b646a301a981b6c0dd7035282f9916de0598459b21601a5dc1a901a9c06fa06fd0192465741788355635d246a30365c5c42065107cf214705f52d0c61b4c06f906fb015b1195c86494328815481f3c90d846b5a28e85fba06a403660d0c51cb4a04b438903a18837c12890c00860145ed817680bb80bbb07f7a2c386aaa1aab1ad7235181b4c1de344bb856c8251225191a0e86a206b501af80d840d97086c225b812ee04b904bb015b11b4e8daa4352035380d8c0d96037d037e80a4c0cae43eb2321c0c928c9a0328819a81f3c8a0605072d5dc1f768672055f8bff95f7aafd644c702fdc1d6e875c43860386c0e720ebe03a603b180a7293fd0693a17490a5234da08008a664533a2458103684d813b50ddb43772377d0de08d460352035380d500d6a037d037e81b5610d84657215b10aa419260944897f04a3817e06aa4b55546eda35181b2e2fd707ddad47daa9c180517760c7f1fdf35430300a17680bb80bbb0ef1a3fbd1a8c0c9a03288365c1f3cafd707dda2afda95c376d1a8c0d9717eb83eed193406511a8f83e791fde8abf02f10d4ad0ddc8ddf4352035380df40dfa0657219250a0a0a3a02243527830022f6c0ce41aab5fad0c9a032883e79686298ff43952281d0e18396e1776060143772377d0d480d4e037d037e8195c8649464d019440a0a0f9e455f8147009dc350a167e817803556c1521d4c8ea7470d838781ccc072e050385148251216906966864803e2ac08117760c9a0328817801f3c8a371a6c2251c0bf0060146eda1bb90de08d46035201aa01b2e06d006d58bf5c0ad88fbb454f01551157e067205230b86409dc305657d62b3f50e180ea7473d038782b822bba0800b4c9458d82dbc0c028ddb46ef235180d4c06a206b50359c103690d8421c177f82002d2e91a8c06a206b5043610be2060246ef21a980db80598459b22bf810d4206e1b6c0ddb02cc22d3c301439b92fb624fa1d2c171665ca84ca04cb0265c0998099a0567015a415ac34920657237d91a8c0d6a1a51a1df93c941001693c840a040b03be9a154d2691e0c0f5e03db16f582002d2511e3c0fbe020281020802cd0b51f9cd0aa09448d0646338d1f50a900a96054b81dc41dcc078c078d83d780f600fbe07df81f941f9c07e803f481a20681e1e8608008c0646832d165103404d204d381da01e0c07b607bb01010181c16f546b5235bd1a8c06a806ab01b140dac06e006ed81c201c1e0a0f04578327c1a2c9a72034d22d5d0b588b6b05ffa2cb8fad4100168988774078f03f6c0fe404050204040151a8c06e013aa2327cd394d1251df4077e68550c0646832d0b50cb20cb6077f81e681e6e07bc03f503f9c0ffc07a8486c2ab3c1ad686a40366019441f3c8a3a04470d0c50bcc4a6e0a00a42d0274829987ddcd0a90f3007fc66713425477f03cd80fd20ffb667104a246832d0150a900a96054b81dc41dcc078c078d81ec01f7e07e5034401e85151e3412444782f18b01c2238147c526a15fc206e18ce0a8f032881f211474340742ca02238a4d41f89179ccdca09448c0646832cd950bb40bfe19ce22f3c0bd4077a077b81e541e5c0f6f03f303f781a1e07a659d7032b918ce0651032703e69147433b805478cf84661c060c47f5a30bc111c149e02802277ca65c1001180c86f14379237991bce86f446a301a900d4c0d4e0354035580d8a06e0037b01b300e000d8703648353c4e2c0b5742d4a2818103688af430d02cb8141e8847063b23fad13dc09af0447828fc0fa8866c1418029987dbc446917740bb7031b01bc550220d46138b016a50dac1616180c8df646fba35180d4806c203788355c0d8c06e1138b02d5d0b5288af432882818141e8c3e21b333710657286a41bec8df746a301a900e0806e1038489c4c667088e603b303c1c1e340f1f03cb01e05151e0d064b9921a500d34865e0603acdd559f81731461781988185c87894447018b96f44128509408906024884148200abc6c6616bb1e111ebb1e18ce334c199c223980ecc0f07078d03c7c0f2c0781454782239763ccd7866c0333843b903bd99abc3c680f2ccd5e09448c064683217a00bd205ea18d00bff999da11280eca0769077503b3955a0088e19a1032b918cecc32180ca713437021b8950228d4606a7018643bda8e160d350df646fba35180d481ded4370817c1389ccce10f028a8f665904a244ada35a90d6c8d6f5179a35180d4c06a80384037981c1e6c6a080084a24473011d011d40766078383c7c0f02b31003c92223c179c3311198da319d763c1c00336432b92c600bff45f78862d50548694032f0b3f0210eb46e0be0bc820b283309661b1f1b180d088e05e3aec78221021ec20a4319c195c959a0b18037d91bee8d46035201c100dc205e6197302ffd17dc0bef17932a0a90d28065e13a721140111c2d194575815b814742d25438601c701d6e04a0467fa124819ae0a671e2d05f03bdb040042512be9961143276440b8103011cc08e7023a023a80954095604ab81d981e0e0f1a078f81e580f300f3604038203809480a8e19592319c195c963006fb21bf11a8c06a602f001c101ace32b7453f01e2518fe2cfd43350bd8d59f88bbb034a2f96849ba2eec18febca21a4e8cce19ff32904567829e814fc0f1643c4aca58653e85f01778018050bc0300e17108bc6c17de218b4d210ca194b9c30190c0486ee54162bbc12c6086a4030c81c2434d417681776079257108bc6c5f528ea265089a4219450792849ba18092c56359e0bc0300e17108bc6c5f5230155a4d0cae4b1801bf15fb406a602f00359c126e8bbb1794286ac0c008bee05f7a70c820021289180cb1f144a381294094c094e02f88c881103404d102690269c09a8076a03c203d7c0f640f6e03dc83ddc0808080f0607018244b9e8ddb4377237791bbeaef046a301a900d4c0d4e055381ac40d7206c606cb037f80e120d6706f7837e8141e069a4657219440f548c6707aba28dd91fc10f049d419d064483227063b2165017763229025e2114064628431049b224e914f4246e3de81eef0bbe2b398200ab43d35560886021f0414847b823d8332c15000c740b8e4ab30a7602a283d6911ec1492642425cf590e2319cb18430194b9eab6b14162bbc12c60861a030c831bc154ea08a180c8d0643040c2544ea8a18d430021b810dc286e245dd82fbc1a8c06a406a7035a80e080dee06fb838581a2c8cae44f598b784a32341d1c5e0eb7046f219f9119e0cde025b27f48693c100109448c06468322a3863508aef02bc015e40af40c1703ba03bac0f200f6607df01f801fb607ee03f803f98080a0408030301820612a309a50c6a2f6c0be005da02ef02eec17f62ee147eba319c35560c9a03288327c0f949a72468b225fc0e0887054383235180d4806a606ab036980dc006f6036601b900e0006c805ab231d90b72866c02a002618118c04c002b6222bd153e0a3f05338bf643ecc1289180c8d0658cd217a00bd407b60879258c10ddca82c4352018680dc216a608008c0658b92134409a409a703b401da80f080f5e07af81ec81edc07b907bb8973d1bb686ee46efabbc11a8c06a406a7035a81b2e06c606fd062e0195c8c9a032881ea918ce0f57451b8c5cc1eb685e00d55b056853d30a48251234196260854802a481528152c0771077303c6c0f600fbf03f283f380fd20688189c827ac62a68a7a1847235180d7c0d9706ff819440c9c066c0533a2999122c276a1f5eb14b064d019440bc007c84d558147182b4319c59fa8cae43a923a9d1bf4870c070f035381d6e076006d5017800ce413fd139f233fd14fcbd020a82056c5847236a91a8c0d4e0378837e8223432ba080084a2460323419619e2b6b12e7a376d0ddc8dde5416258c15de08d46035201a980c080c2f061b018680c320c67031b031bc0d0805f006b501ae80d7c06c206c78365c0de20dff03820355c0d8c06e103848359c5044895b42d4a16b1153c0acf02b202a98193406510fcd0634012fe0b6e022801408115e84c5420b010640914093a433601768128c8a3e186bac36461c430e3186fa259812ce079c0d3e01e21409690b63feca44e180e8d07464319a38603a341d35682085432e01e00fd341fb1356aa4760f5c07da07dd01f780fb80f1707c7a6ad103ac100109448c064225022581134076503b481dc81dd40ef6077d03bf8100c30a917ed017805c3230b242f8077b51a8c06d60370037d816ac8cae5670018682c2c180917760eee463f8bea40ca2300e17108c05476d430195058aef04302017c0d764100109448c0644d3013501ebc07b604ada1570091414ca4ea886004370217e01a8c40160ddcaef04352017c00dc29d524e7c964d2a330da606ed89cf821e4973e180c8d06430503058195e0659034481a280efc0eff03cd03cdc0f7807ea07f381ff81ffe0c0f05470100160408bbb1814832b918ce063a064d019441f3c851c02f00b884601c1aab180aa10c460ac0fbb453d0c11d0be22c394301235181bbc86a203530359c0938893a448b011e840dc2afc09dc04015710819c8485a84fe441d8105109280857029d228b91cec8e1e1ccf3042581d210c45c42300e602b060146eda35181ad406ba035f0365c40d84362080084a242fc02dbc12b68d6a435b235180d4c0d6606db01a940938893a42cca24580838206e1bec8dfa4dd6a35181a9c05f106b50377c379243621fde85e4063fb01a833901580124e14ea5e362e2118070bea4599484014603a14700a02850044ef82778d4041d493e14870c03509fe282ee023dc2f4885c9437721a906e7c162820a4251915be056102b007f4025b41005128c8c074683abef51d6e875c43860386c1c7e0734039c81d481d7c0ec70737012d927fa0d3f04938349d0a74853946670279c13cc0521461721051155c09cf04870a5e871f84b68200a221c10fc10520bdc5e060ce40abf5fad048a14cf040144a32301d5f7a8eb743ae21c301c360e3f03a901d30096cafc244f382798185c8414433401624090a174a5f58a6eb4243019a80b12174a180e86804340a33380cd013fd4f8503afd185c8e1b02c80279c1d5e319a1c360710039d039ad7d541cd00e7205210a71040142230110420a412891a0cade642f4017c00bdc05f117c60be65195e07a855678bbbd7c3cbe405f288a8f5f2b2f260c032eef5ed30781076701e841e8cbbc61dfc0f3603f483f99778c3be80f300fce03f803ffd778cbda50efc0eff03cd03cdc0f7807ea07f381ff81fde85e517a2025195d8e8c670843a32b90ea48ea746fb21c301c3c0d46038e01c841ad42f5d086c2128512fe436a5e982f5b57b2a17943f14bbc00bca0eee07eb81e492e7c3bd80f2c07ee4b9f17e8128d141d1bf5067417aaa15201f7e07e517a407e2977a0bd3c5e7e8ef603cb01fb9778c1dc81e3407e05de30769078381ec01eccbbc65e7e8ee6078d8bd052f6687114b02af1b863faec7833507d1978d0bc945e6a2f3943b303bad778cbbc05d8e88e603c825cf8633832b91bec86fc46fd235180d4c0d4e038201ba81bbe2f2605df060187eb81e491f4c6f6c6834100108140816022501d945d8e8c6743550d0743af01d84f974bbf8603cbc5c5e0e888f1ddd0c07447301d980f2497b3470ba1c390e22870c070f01c481d6e076003aa84ff4210eb836180eaef012e7a3bac0f200fd75770a5ecd18ce0e174388a93d129c6870c038901a800cdc0eb703aa9edd857783ba81e3e25cf573c0d0696f0abb7915de0eeb03c803d981f7c07e003f701fc00fe40fe602f08bb281a0c8cae51848df68603234195cfc8c16065781964196c068a03bf03bfc0f340f3703de01fa81fce07fe07ff8303c0bcc2ea646338b86448580c07575ba266c123e2d1b4250219a0199c071c471f27c280e180712061723af80ebc7d62128c8c075755219a0199c20220f85012d9185c899e0241019c02b941286128cad1b42bb0267953241289195c8df646a3035a80d7c0d9704adaba715c3290b213d606515d310a77054f856c820023e795d140fbb42ae0ba340fac8a7705332299d0852276a0908066a1679a2e88249019c8157e04ee029d21ce50e74870c070d81ca81d4c2cfd485b0d06573ba1da01e0c0f5e12e7a8c246edc12895ce684ac0d2121aa96740b9a05cd42e6d42a401f957334adad1e3407965ccd0f3603f4ab6b83cc03f395b5cb8251dcc0f1b07df81798180c8c07570c890b05c928c670637031a80c1886f146a3036984e7c865103e4214705c422e29028021405231609df0ab18488c617432b91bec8df746fd235180d480d4e0378837ac1b54273e4603ab51c5c422e29168da19a00cd40cce16ffa1f453e140cde0350029dc185c868147d7a3add092404f102b0aad584a322ba81336099e028021405096c95634045072a43962812d0e180710033403af81d765282180e8e17438721c450e180e1e038903adc0ec0075509fe8b3f40d02a4f44341219b8f6e4b3811bec8d463bdb242c4388a6aad0e24075559fb22fa127d17321a0d0c064603a341d0cbc066806670349d1d7c87604386038780e540eb707538b3f4185c86260338018310d02857e061fa2bacb99c121045f412865670859416ed0b7805bbc07a85b3907e003f72dd886032b679182c077e5b032acf0547ad9c86032b7490c140c1603bf0b6043d441289180c8d0656ce2b67915de0c1703ba03bac1e3c079007b303ef81fb607f007f309d510dc086e14371237191a8c06a406a701aa01ad406c2038201bb81bee0e1606c7018010c048cae45f7817e00bb40b2f03288345912b6ad96050301f290d280aa714ec814700d348f7f432f2d0f96c3a1da15b343ce80f020ece03d081e981e8cadae08008c064577815e00af20eeb03c803d984ea886e14352036dc0b32859a42ed2bca8200212895b0288961389aadd5408c12891a0cac3042280b37059d02d3f42a4015240a940a96054b83b980f180f1b07df81f941f9c07e9025301a205ac48dfa46a70377c0c0485da04470b51c5aa81aab5abb0c06465726ebc58728c6a2559040046fb237e91a8c0d4e0351036a81036ad514e7d08a6051f01340a4d41005108e041444838a03c1f5e8a7703e8a19a809a0b46e128cacfd487723a9d1336099e070f01c8425b4341959c08df646fd235181a9c070406ef843c80c00860245f78176859ca8f1a03cb01e601e6c0d16434a0b44c09a0088e168ca28e80ca23c3e180e8d07432a01d681d7c0ec70693a33781a7e8c5b194f2a6208deab6e8683a195017f41ea0438603af9676c19780cd4282a42a887898603a341d59f82cfd1681a1c301d7c13fd0693a33783f7c1f003da70c07439503adc0a02868044e31f3c88318c078683a1d491d4e870c070f03adc0ec013fd15bb0d278603a1c7154c4870c031f018f0d3dc4ff41a4e8cde067fab32075d43c1c0f600f6f56d72ce046fd235381bbe10f256d70cae4dd78a0b021e4690a180c8d06465781960196c0689034503bfc0f340f3703de01fa81fce07fe07ff818140d0a088e599306511f3d2c68598b0e1e038c83a58f4e4128913d62c8e42fc02f1c59728455161b8256d195c8d6a46a32c398200210050944ac9d46fb237dd586e8d460352025bc115c06a206bd836580f8a8a3e04df8206d149e04d00f502211c0fac870c033501554532a0e170829040046572319c5872865106a303e790d440d6a028e0206d21b0884704b7022b95be410010c008ddb4377237791bbe8d46035201a981a9c06a206b501ae80d840dc7036301b840db80dfa06572319c0ca20f9e45030147058d4081b56380436153b2b1a65888855c07dda19c8485a8bc73f7d2a07159e87c5820021289159e0564025d0b0dc195c8c67032883e790a382c3946a301a881ad406ba03610371c12b68a0602fc018010ddc8dde435201a980d8c0d96036801b840db82c44040daa81c08340419431d0400458d811900b7284c542d281094122e059947dda176927f41b801bb6651e09448df646fd235181a9c0d6a06ef965186032341956ea2b71465781964196c0689034503bfc0f340f3703de01fa81fce07fe07ff8303c0bcc2bc8454f02b3c0ac8088e1602a37d91bf48d4606a7035a81bbe060042fc043610aa40550026801f150fac851e03350a65409c241b608008cae4633818e80ca20f9e428e0afcd08040afe02d621b811a8c06be06cb8276814cc24351f77040055f2a17e00c008ddb46a301a880d74081b442381190098a84d0024410c182002128957a686a403770180116d60b5743702351809a006a206b504a6c1036895b4423815495c7c100109448d4706b58206d12b6884704b7015495be4319c355690b2574e060042fc022380802abb0420a82bf80b5886e14352037dc195c8c67064d0194435560f9e420a228f808cc09de407509d602750abe93a721b850d480df706572319c0ca20f9e428e2b8e82002376d0ddc8ddf46a301a901a9c06a2036101b180dc20dfa02d6232b915fc0c6703288206d1f3c8a060423822380a38050953891ad30f8b0400425122dac16ae86e046e3235180d5006a206b501b081b1c081b44ada2818108e096e02848a75c3e2c1005180e906d4280a103893c4337867fc6ebd0afc0df74b1a05ac94160a0444e9c180208029aab153115ad95b40a0b12e7ca3345abc31b82c60973e08008c0646832134409a409a703b503c180f080f5e07af81ec80f6c0f6e03dc83dd81eee25cf46eda1bb91bbe8d460352035380e0806c606fd032b918ce0651064f83d5d1a2c851c0c5c01ea909a0088e02f304a6c22386b4e09a0088e0f7787bd03d94237a080084a244a3230191a0caad4440d0134409a409a604d381da00ed40f0603c203d781ebe07b203db03db80f720f7607bb81010101e0c0e030483d9d1e74a5cf46eda1bb91bbc8ddf46a301a900d4c0d4e06b501b980e080d57035801b181b5c06e106e781c240d5406c106f781ab81bf40cae463381944193e0f57468b22a3c55c6087a063b2147008922aec4228062e00f54aad90f7787bd012b6896e025b2266d0e2c16b10b0a8cbf05db81a69154e0551023f017182e4c2f3855ac8acf029e01a691eb6865e153101340111e563a094489470bdf88af937604f88e1a853a94072319c52140a8e559d05461d9d0a8f0f510c0646832a7050c140caf032c01964196c0689034501df81dfe079a079b81ef00fd40fe703ff03ffc0c0a0c0f034283fbd0f50aa45431c82f3855629aab2f67040045c70a9250d480d4706ab835ac1b0c06c606cb01b401b5c06e1153a043610bf0060046eda37791bbe86f046a301a981a9c06a8035f01b040d5c0dab032882818550a081b42c2811900b58aa460457aa91c09a007d643350121054c412860800840215038a9f40b588419020b0106953cc100110740418020e0293809f0855404eda15702b641001128c896e152e211540b58883a020e029380fac866a02420a9880942857604cd81a09374412da0e388e3e438601c481d7c075e294104004200a1289103685850423816b1115c096f025d01f150a4c07d64268015540cd4048414ca8a434250c1ba40ddc593e135e815a2ffe236a08922a2a063b21bd91bdc8def437c22f381a8c06a40353035380d440d6a06cb01b841b9e0dde06eb018010c0485f805b582ef94e2c0b574228278182002a7e51bb686ee46ef235180d4806a60351035a80d840d97036301b841c0c067942ed019441f3c8a06028e0a80c0f8aa9d9086c2a81c103688470268049ac0a00a42d027483eed0ab8299a080084561011a20e82d647bbc53f4848204cf012850e3ca0b2438802719220ca7804a341289128c86004301217e00bb40bb7032882dac1f3c851c14e821b811b8c8d460354035a80d840d8e04ada281812dc29d903e2a7bbc53ae84b64248827780b22046a04cd95ee82a9022b8284c25193dde1ad3425b21cb11336091f41330400425129c5816aea5f546a301a881ad4081b44ada211c115c07c54d69a1340935ca6890c680639031b0a6cc5058060245db830195022060c531b21bc550249c5a08008c0642bc01dd01e3c0fbe07ed89d510dc086e146a301a900ddc0600430122fbc19d67d5e52b410f203002180917dc0bef02ed0a6155312a7544370a1a900dd29c5e120c04e6052f212852fb639ba1cfe0eb703b082cf927fa0bab0d030e1e0e33164d4378a35180dd09c5e180ca97b14ba29cf91b4e86a403708644d0c9c061a40290c064303018204ea88c764370a1a906f74a5c41ddc07924309040042512a57911cc08e7023a023a809540766078383c681e3e079603cc03cd8100e080e025202e39386410014b9e880605c726e68603234191bb686ee46ef2377d0de08d46035201a981a9c06a80358835a80d7406be06c78365c1bfe070406ab81b840e1206aa0357037e81b56271313aa09cf850588651064f8193818de061a02d4a16b10b420b6e05b58345937748564055381544154c29250200222bd3f3488da4407087a8200212890804080704ed0256d147e290c098b04014603a2bd815ee0f9643ed22cf9485a8e8643890e5a8200a301d135404d607ab269d8ff0460a038e419b014cc246a080084a246032341914ec0acf143ea2018100e0405020a8a33051a28c2f0583831bc0c320c36141121520152e0ee6078d81ec01f7e07e507e701fa40fc487a1422482f3851ba86ee435201b180dc2202302d621ef908a00651051d87bd0406a7c6208029aab10258105132268dc6435403638231620230280228ec3df43019502227164ac59b1c8b1a0df7860323419195e068a077f83cdc0f7807ea07f381ff81ffe0605060783fbd0f50a89705e702e380800a83b4352035ac0d720d86036301b84515606004c89a17e0106c041c025e10d886ef21a981bde0c76429f014f013de065103eb23eed1f3c8a06024202afc4046088f0268028e80f8aa84f0943040144a3229ec1f768449064d019441f3c851c0277090b5157e072a439621c300e200e17071f81cc80e3c0bc6024901051145c84a0423517e7820023019171c283b43520351c1aae06c606d701b840de40705038489c4c4ea8284c465783bfc0f340f3703de01fa81fce07fe07ff81814181e0fef43d42206d0b0a05e504238a14d14f60a7f07dda1f59089204840328893e07cf4644d1bbc86a606f7a83782aa81c71290c38ee09448c06468325cc50c340619061b016b10b52869a02d08327c1a2c8a9702530283c11ae22be0dd206ee0301233b85df431d93556053e029e05ecc0fac8fbb4200a6aac501e890608290c064ac58ddb8683237d91bee8d46035201c100e12069a1a2d281c02d4a1b850d4806ee087921678683216843638a18446a301bb90e0806a4038481a68b9943518d8e430192b161b820924935a080084a2460323419195c8df646fba1bf11bf48dfb46a301a900d4c0d4e035401a881ad40d97037301bc41bfe070406ab81ac00d7206c606cb036b80dc20dcf06f581c240d9c06ea0703036a81bbe0d5e0879018010c048bee05f7817e00bb42713032709cf04ea82791453b01594159e2799454b02a5c1dcc078c078d81ec01f7e0fce03f401fa4094c07e243d0a206d0c1885c60423830bc4f608bb702c1019b00b5885a942db09eec172c8c3f4523847e8200230190c3c0cc60507822bd11b484260bff8109414d6150a08028c0745df229ec14fe0faf43e8a112409240484049fa1c710e3c870c03880385c0ea40742020a24548185c858a02c80b3e860322e38177c8676034d0862d0c0a8ab20f3443624e7c274e42280100109448c06468329d694f020d1652e7a183111ce08eb02c1019845cb41001080284a2460323419195e0658032d032d81dfe079a079b81ef00fd40fe703ff03ffc1fde87a8486c2206d097408ae04b782a3c108e052603e2a2e590fac888f02680147823ea0afb084386aac082884e62b010c06468322ef94ea08658032c86788200230190af0057a0b53040053a684a285b58b5791f4a239811ce0474047501d981e0e0f1a078f81e580f300f360407012904e181e4a0944a7351a0d0400425123419100e0405139409ccd0a92054a0ad904a246032341947d2895b432c0196408aa067802d622c185df4100109448acf13900256d08aa04bc420e05ac8200230190fd0060c4583816b108340c3f433b02e385df410010b52883616af040042512225811342d5e147c04d00a4f1611934909b604db48c8e1373086d0195c959a06fb237dd0df88d46035201a980d7c0dff038481aa80dd40e0605df219384c6c8cbe033c21a6919b6856402992194413b489f7446b88778603a1d481d5c0c2e42c80c668603219384c6c8636030d02ef90dd086e946a301a900e0806e149b70d06508b218b868329b290c90064506470862d1a2c87044383235180d4c0d7a06f3059344dfc30191a0ca6ab13608862d1a2c8c360382235192fac1938180ca636461b01878195c959a06fb237dd0df88d46035201a981bfe07090375038180d348bbe42b2019e10a64336e180ca6754327098d9186c061e061f086a4195c987c06fba1a901aae0d7b037081c240b5885a9434d216d80aa20aa60457a26f909ec236a0bbc262c533aa1a50191c268b530625f88683a99a118ce1087465721d491d4e8df74386038780d480eb703b00365827fa0d27466f099d80f12854503350cff82a8852486032341943168d16431401c110e0c8d46035301b801bcc060c430c1ebd834a03238151c1aab0f8501938080289464603a98d9185e2634101107ce4185c8cae42c8019c01bee86fc435201a981bd60d67024d210c4167c8afb02c5030fd0828865e033101a010f128eb743ae21c301c360734074d87c5c1cdc05d942eb212d9092805cc02ab0148829743019255897d6180c861a06378644d0ca206e044ed2351835f430194be68c8e12fc21810185e260c130aa319c0c340a8e1025898751a8c06e032270d9706ff819b00a680f16432883c3d356890b643680cae427c81bf10d4c06aa06b38126911ae10f2180c8c36030f030f8195c8df7437e21a900d4c0d5706bd81b840e120d6702d621a69093485510553097d84df430192b1697d6087222be0dac06e045590c0646832862d1a2c8c67038221c150e0c8d46035201a981acc0d7a036501b800dfc06cc06f3012692c9a1ebd4218819200c8a0a8e04df81e190c188cc70d55828ec189e0a4e029a01e25493e3c5a08008c0650c6a176847d28c6710c22134409a409a6026a01da80f080f5f03d903db80f720f7702020203c181c060912a5a611c0bbc0bbb12d982a392d6434190a800c76437b235180e081eb64a9f25a342f80327c1a0c8d164382235180dec09eb18ed04a244a32180117de05f812b7235181afe06ca036b01b800dec06fe02c2831d949b684f84382a383d09320498035201aa00d98070006b7819b012b6853404b703d6d0ce419134324032380f54a1b8028f029381eb4866a02aa81a01374a0eb7475d21c301c3c0e3f075f039ec096c93fd30cd04a24683235a81b2e06d106ff81c1012b6866c068b23238154e254f063b295650d4806c006d3813e10ad88498457f04a246cb036b80dc20dfe0384816140d3485ac4b64066586f721a901b5c06e14a5904a2468323ce949ea8bba05db833a819d60cee07b3a151808922515030022fbc0bf0252b46a3035a80e08095b468b23238154e069a4385238590d4c0d4e06d781b880b0a936e09448da6036b01b800b0a24db4382a383d0d4806a8035901b300da40d6f02460256d0a6822be02b6293f10aa004841eb505f002f88327c1a0c8d164d3921c110e0a8d4603520357c0d9406cc047f029381eb48484127e22aec0ab80f5747ada1470485a84d025370651053303d5d1eb684921216a411849fc2a3d2754341d1c2e870e4386038781d6e07600693a4ff4fee419c4ae046aac49aa863a05c702ef90dd086e946a301a900e080dae03708161449b68bfb3d710d06430022fbc1a2c8c8e322715a9127f04a24683290b0497c85ee05db0180118ec8bef02fc01bd91bdc8d460352035a80e0806e103848256d1a2c8c8e055388f3c34d4917c48de0c9f124ea1590496c060042fc24238683217c00be20d16438221c151a8c06a406af81b280dfc06cc0380023f8198e06510336029381eae8a6607ad214701eb697bb43391fbe8683215b149000d16438221c151a8c06a4036501bf80d6406cc03800331c0cd8052507ad2922134e4855c055da4378300217e00918053407ada19c8147c1fbe2f770c8e02f8018010bf00651123aa35180dc006e80d8e05c745df41ac41b2e06d106ff812302c6a2afa1a0c8da646d3a1b511a8c06a4035301c100dc206ea05df22cb8193e0655068b217c0c89c1594159e244042f8017c4193e916247e2395a1a0c8d16438221c151a8c06a4118421b300e000a770328819b01eb48f574535a12100a380488049fa1c7941648710027201cb0280c34190c008bef02fc090cc1a2c8705435208d91218c3d6d1eae86720fdf242d8647090a41eb686720fdf08de50a38825e08028444043f841491b2229dc0d480dfe03848199434d412891a0ca41607ada8d910d480d6b03828256d1a2c8c8e055388fc02b6412891a0c86720fdf08ffc1a2c87044707a35180d500da606b7815b10ca2095b42a8015481eae9a7607ad21ea909dc04e109fd0c8e11f8015b1153c0551055303d690f5484840335013840d008a5e43ae2386c7374369d0da886a4035301b840dd41946177d04004603286d045e623d310d2a134409a409a604d3813500ed4078407af81ec81edc07b907bb81010101e0c0e0304a2e7853b01594159e23ce434b0b8f3227040046032134409a409a6026a01da80f080f5f03d903db80f720f7702020203c181c060911d3a2ee80bbc0a7b053f83d9d1e748f5b47ad2121008920492049fa1c710e3c870c03880385c0ea4072c08a9028f8bddc8de117760a7a053f03d9d1eb68f5a4335031fc0ce40680475ba1d710e180e1b071f81ce41cdc0c9f04a3234194706060042f8069c91a2c897f0382212d91a8c05560243037d814bc9071027087aa8251225190bf0095b44b7012d90ac00927029d213b80ca23d5e09448d06479d28cc1128e05f1030022fbc46bea364435201c141a2c8c8e0657237d91a8c06b106cb837fd1b0c1ac80d9807000246019b0535c3d6d09240672118088d151a8c06ca06cd837d80dfc0cae4328832381eae8abf027708bc50a74865e0663a1ce5176c070c07b3a3adc18fe1a021a0c87040328834591eae8c8e055f813b8195c853a46fba1ce50e7486a403860386c0e120eb7075f81a6927fa7a6e0944895b42fc018010be005ee068328c3d14ee0f5a4242019a8193e0d16438221c151a8c06a406fb01b300e001071033601ea914d6855502708122014bc8e6e470d822381c7424fe1a0c8f5b4249019c84602230846a31dec86af81b281b3606fe047f01509198e293e09f4853e021883d690908066a049fa1c711c7c870c038903af80ebc13fd19ff0d6a50d3a27b82a1213b8149e853a423c81ce50e18071c044701340250c12891a0ca2ab4342032380be00cae4300237d91bee8dfa42fc035180d480d4e0358835a81b2e06d106ff81ae41b2c0dae0370837f80e120daa04ada2a9c0d34856c490d01ea9147622ae033602a38457a8bbb0246014d00ca22afa09448f674f53231fc12de1ab4029207bbc1eb486654bbe01384308e050148888f3a85dd02edc0b0a644e09448d06512422ee80bbc0bb707b3a3ce908920546113d8327c1a2c870446a301b280dac06e006fb0161420e2065103d5269d81eaea27f42fc02fec16d6095b42d5211400974096f0292013401eb49164046f24a6c09c204660b08a49dc8a94180144ee05f111300f5b8683235bd0d500e0f2e6507044382a35180d480df6036c81b9020e20cae458f032680ca21a7602d303d5d0b7284ee055f822fc145c84d00399246c4ac7412891a0c8c9f068b21c110e0a8e0f46a301a900d500df6036601b640dc80d6f065722c7812b685f802ae018010a6485a6026005b985470327c1a0c8d16438221c151c1e8d46035201aa01abe06ca06cf836980dac06e006fb01bf80d640d76036601b480dc8070006b7841c4195c8c9a032881ea91eae9a7610f7018010bdc05f10d3921698198e220307b3a31fc4424856402aa2293911fc892f0262a14c8356808bf07ada13b901d412890ad8852504c3015701eb485b947ada1384163404ee027f211203f7c86713ff10bbb079d223f8149c0f5a42aa019a80aaa04e10242029790ad88736455b015700e180f5b439c819c809dc04920a7504a242fc02fec16d6066c04ada25b8438821d045dd83ce90918053407ada2af80ce404ee055f812480ad8853a454f015400e728f5a4386019a809c20484039b0a5e84a323d9d0b0a0c7f02d52114035681ef40f7085df0096c88cf11bd0bb60c2383d9d1e74848c063f811240a681ee107ada5df02536825e198e866442e401540292434191afe86c146a301a980e0806fc06572327cc60417c0193e862e0de2a18646a30323898541289193e218b4647017c0195c860046fb237dd0bf00d460352035a80de206e103848256d154e069a4603219380c188c3b32270a4e0aa9060145f79b998683286181a2c916a4acd87048f0a8d068c0709f78200212891a0c8c670d210859d2c9a8c6b063781bc51bcc8d46035301b580dc0070803830327c0caa1b99468b217c00c009b1c0c89a634116ae8836025d1a6d86032341919340651064f819380caa1b9942ed084a84028861a030c87d5d1a8c06e00c89a17c034e48bfb068b225fc0e0a86a406bb035f80d98214a054721488d3e07fd900541005128c8c075087226a8135604d6076b01e140f6207b803dd03de80f5889ff4fdf228f80e54872c466b863fc0e18071003d7238fc0e3c206c0bbe012d92f6c3cee08008d06488d21bc51bcc8d46035301b800e0c0d1642f80658d36381913441b1ac88200a251908ec08ee049f8782868b21c110e0c8d46035301ba01bcc111a177d040144a323019180e8d06433a08051185e061a061b018643eae8d46036281b800dd0191345ed817c00bdc1a7245fd8345912fe0705470721a901a9c0d7606bf01b300e0006c4050302a38418a8af6057b82be80eec079103f081fb11fbe07f103fa06ad41f2c8b3e451f039fd0e808742474321c301c3607100389038fc1d7c074c075d83968096c93fd05cfa14010d02848202770335c1e8ea06c0fb5040144a3282a508ec08ee04b30259c0f32079c0d3e01e21147c20b2049f81e090cd8206c10258825c78bc301d0e38871e438601c400ea4072c06172277c2804301d1a0ea00a104b218480c800642064301a440d240efb060f81a301fdc99f4445f9a6b838801c78250413b82804301d1a0e8a3e05df219b040d82085465b8197019760f9f43ef21a01157e04ee075ba70d429c42519180e8d07503c22f5c0bd807f647cda1f713e8604ee061726ca8280481d40f920edb40d320701025881a50a0084ee0ee109464683a153831fe1f620800855c053d20188200a2519355620220bbe012d9409605014280213a440aa205a020a213c0407a3e3e09c409c707bda3e39153e283e180e89df1023230b9144c07524f8521c300d4205593e750c07439527ef90e18067034f704014603a277813be04144617222d80ea4935f11bd055c053d01228535414013da4872c435083338d4cc1005405a04144233021681e7c85004268149e8603a385d0e2294e3438601c480e5407550280218c4617411582844301d1c7e8721439121c301c3c0712075b83a9c0ec27d6609140a6a4262a10a04ed430190c188c764378a351837b416400ce00b3a42ec22e5c33f41120356a0fee05471ab485471abe84a321d491d4c8ea743860386c1c3c0e2f039301c843f3804b6449304c98ff78c07869f8d27822407b485d581a050d008ae606238a1e83340b9e8395239690e18071203a903a18185c8589167d0401498007f8120887d460ac47e76199c0eb70d0505014bed050c8fdf077b8fde4333834143a591c3c395e19bc349e08cc10520ea49f0a438601a841d6e1a060ec287120e450d07471fa1c890e180712075b81d843dc619fa08028c0744d5026ac0f6207b803dd03de813fc8a8e039527abc39641005128c889e077d81e001db68a8e0fd7840910e329eda470f0277cbe94301d0aec0ade0340a3add0e18073203a9045e8513c301d1a0e8cb70d4a23e7d0d0089de075da4114280412d92ef808ba11bd04004251230191a0c8c9f0327019543eea8ddb43772377d1a8c06a406a701a881ad406ba037881c100dc207090357037e80c188d164c74a17c0114c188b022a06ee9103688da44ada63400ac80425098b0c06468327d880c18861a030c87d5d1a8c06ac037007af50be005f10d3923459118c046c4c5f82298c7041bc51bcc8d46035301ad80e0c1f2f0f5a9eb885c78585861724ff4f6dc34190e081911068b217c0cb1c19443e6422dc20a41710be8c7bd0ac44609c301c5f6208028c07483781681167e8c2e42c40164820a4138450f4277c0ce005900280217590e54870c1d370670185d0590185d0e7a15dd0c074683a39fd0e84870c038801d481d7c0ebb0f970c2e8f9584a28693a4ff40cdc1a06118c188712b70c07461726cb93dbe1d4a347063e2128c8d07454d015383de81ba044ef0140130fe289e18dc0c6a0c190e1b0e8d04d011bd04014683a385c1d360ebe020a2349d0b220926066f05d9829d270d439542fbcf81c341d0ea48ea74386038781d6e07603def06014301217e0c36c10050d0294e3075da1c400e580501428021388a8d44ff41a4e8cde0d0307194f6d26d291c3c04f22fa50c07471fa1c853782870c070f01ca81d4e05014280227188a9c622c46dc3338693c1178d3cc38fd3782870c04ef122c8341219a0617419c0340c301d1c5e87194386038780ea40e570ef70c2e8683a14010e54870c039903af8145c8ac61a4f0946432a02fe8119e0466025b26d2835a688ba02392395d0b8a8e1e1d2d0c064d8e016a50c9c061a0c190d064300217c0b9941ab00dc0046c422a019380caa63420e180710075f03aeca6ec37d91bf48d4606a70377cc5941001180c84bc42d621720187663ee0ca80bfa071781d240b8a11ca0cbc33fe0c028bef02fc1c798bbe023790bc01bf10e54a788c3c581e8346a3037d83c7a1e8244a32446830ec851807cba233c096c8aaf39671c99128d04a244a3230191a0c8d074f1e81944193e064e07cba34590c1888cf023301a500c8804b644b702abc12b68d6a46b5a35b91a8c06a406a7035980dac0dea038401b300db206e40380036fc0b441e500c3b2319c151c1ad343952395d0e180e1e075f039ec1a4e93fd05630aee8200234190acc056a032b078e517b60bde05fd81a58151c05b94dfb81e91163c866c0201021380854739a128c8e0f4354035bcf14415a00d348a8e032f019881f4e85f402430138412fc8a5e439223878737c25191bcc86a6035b0435112dc04b64467819447cbc1289128c8d0644bf8251c0bf004b64557877683bd685dc03d222a3c3c248de6435301c18b9941001180c8c07468321944193e064e07cba34590c1884660382a3839185e1277035203538185c8d76036c81b901b7e067002d1016e5163c842a0262a2ad80ab80fb642490279c0940853a4e1a871c84e30501868321c10b99417d037ee07a44ef08778d1a8c06f103821cda86eb8376ceedc37dd1bf486a406a701bb01bbe0be60c010c06468321a103b488df646fba1bf11bf48d46035201a981a9c06ba036c036ec1b8e06f106d7037ac1ace0ddf02d1075180c0085b945ed81a581a5e0651032703e5d0c18846606178100137ee07a4458f2708c0804084e021501610098a8c3f42b281570135c049a47db211e4150e097e42771cdc8200210051a0c9cb30eb321bc50de48de646f3a35180d4806a606a70357c1acc06ca06ed835d80db206e406df01b240c0085a205ed82f780d2c06990697816e50ca2064e0dfb83e5d0f488466058f21008109c042a0262a15940acc055c024d232b91f6c8520023c823fd18ce0a870339025f90a4a94e30392226b808288e1e058b81c5042341001180c8d064ea3074cd0be807044382a38391a8c06a406a70376c1aec06d90372036fc0c0085a20697816e50ca2064e07cba1831163c84660617810a8384604c542b30cae82002301917bc060046eda1bb91a8c06a4032701ae80db00dbb06e381c240c1885a203220198437ba16e61a0c85f40dfb81e9139900600434b034bc39b48d4606b301b581bd40c064328819381f2e860c4233030bc3846187642b3015a8151c1d040e88813151aec86bc4352035380dbc06e522690488024503ed9157e04ee0339014e90e72873a43860386c1cf40ebf285904004200a73c50910042a024502c791f6c86d9455f813b80ce4053a435201ce91a8e0e1b040da3868af841001098a8d774353036680db40701058f219b00804084e042b029a80b08049a47db230fd08f204ee04d7025f913f697d91c8f0c06435d01b601b760dc702d1016e50ca2064e07cba1831163c8466061781224384604c542b3187686032376d1a8c0651032701ae80db00dbb06e383e5d0c1885a202dca1198185e0644058f2708c195c848902b304c582ef01e91090405f404bf2391d1c360e3a02a304a1890186498251234190ce81c1745f7817e038f21c940e45272700c048bde05ef981284a32376d1a8c065106b503e5d21a888cf2edf0d064378a37991a8c06a606ed81ad80e0c06024bbf10d48ded230193902064e030621910180c860c46179c7683822383d1a8c06a806ed835bc0c0485f221a90df64dd6a3518c36c1944080084a244a3234191f2e88cf0233012d912dc0aaf02fa0256d37ee0d6a46b5a1ad90f488d46035201a980d520d66036501b581bb60dea0359035f80d980700035281b200c04866c034b01a6438461876428d015980ad40a8e0e1a212203882081b44ed0246d14cc8a3f423e0137829441001084a0916049d23ed908f20abf0277019c812fc853a472321c3039cc1001126e849c423c820b812fc843c42c20391d084c0c3f470d829a8135c0e5607db213b84fdc100518ce0a8e0d9726b4d0ce00e564a718386c08288e470242897e820021289128c860146eda37791a8c06a60328819381ad406ba036c036ec1b8e0d6707cba16880b7288cf025b225b8155e095b42fa06fdc0f488b1e424482138098a856509390a8f02410128512fc8e3a470d8e47826602b5c2dea87a446b521ad91ade8d46035301aa01bec0de60707861d918ce065107cba2a3c08cc129b35a7069a42b218fa85f78d168251225191a0c8651064f83e5d1a2c88cf03822383d096c8d460354025b81bb60d6f04ada17e0300c251908bc08ba03fc81f9025b45df0ac445df089ac10051c7e87214386038780e54070e350f0c06432206c4c657434191bec9bad46a3017c00e08345a2dea18061a7618060c8a6e860a4014921bec8dfa46a3035381ad40ddf0b7a860282f8980482bb05df119fc9a7a1c7f0c6e195d1b9d42f01a94849385398dca81780d88c35186b345530300c18050c0485f834e508ba096d040144a32301d1a0e8bd705ed034981a341b4c4395239591cae872c4d94a1c301c360e1e03880385c1cb6073207478389c1cbe0e96075d81051116e04e20238223790aec0ade02b9014310a089b5b0d99a6d4536868c47067f23268174c2dee08008c0646fb21bf11a8c06a6035101bc40db8081b4306221a818d4058e166d0c07432502d6c365c884644ef828b918be068145cd8cfe832a02fe8366685c542f11b438d69819447cdc10051c5e87194386038781c2e0e57350f04014603a3068138c10440280a10511cae872c4d94a22dc1c3c0710062381c641d7669e20ca80e564d94a386c0eb2325e180e930006172140524481d4a0802872a472b2395d0e180e1b070f0385c1cbe0719020a222dc09c469fa1bb60b6b0c010c0646832327c0c9c0d164d39018310c321a6a19361832080289464603a341d0ca80bfa0d6f010511c2e8e1a43860386c1c5e072a073f81d241d6e074e03a8814050a0093004318818c829c686814340212c01a3c0576046f211c508bc1ae3273b06ca0a51070403280d1686032376d0ddc8d46035201bc40dc2060c43228b5785fd02e1c167c85fc05cb85d684a32341d116e04e20280a395935a08e1b02a6015381cbe14320a02850044ef93008200a1ca91cae870c070f0385c1c7e0719352f111a431b01bc51a8c06d603700376c0b52860245db8585838721c451c3c071235490e1a42eb2386c3a742d5d2c681bba08901fb20802843e0224022181f8c07f603fc03bbc08288e17438721c450e180e1e038903adc0ec007550603a341d29c693fd0338033780d048c2e43330d27834121c4075dc10512ef808b711bd04014603a341d196e065c03e321a011d6e8ebb438601c401c2e072c0b9a04148386038780e54070e075381405082884e5185d0a1e42b908de82240f2683a90c2e83860eb78bbe08de846f215d83414147014763dee0890088e0f4904a24683217c00be2604a13bc10520b0a8b8f0d3504004200a1289180c8d06432881938193e065502dc02db80f9c8600428e017c00be20d16438221c191c1e8d46035301aa00dc006a506f3035bc0c18895b430d01190151c0b56440da1140082a0456022401f113466188208290c064635031b80c1886f146a30376c193e065532a71a2b0ff5040042310622c1036886e11b70e17470d21c301c360e5e07330286d15b4145a180c865103270327c0b7007ce428e068791bb68d4603788183118dc66d60c0086014cdaa1289180c8d064637018e01776060c47a7a1bc50de48de646f3a2a381a8c06a40353035381b4c0d7e036601c000d6c07060364819b01a2c9887034c8256d08c809860260027680ad8888e0c7f83ee914ee0a3f14d704a244a3230191a0c88d7051f066cc0ff499b54635031b80c1886f1437923799151c0d46035201a980d8a0ddb038401b900d6c0d8706df01c180b440651064f819540f9c8a06068b266e10bf0095b44b7017c8154e0602434d217681776065e07a7a223809a0129b0280a1401135c09de050785dad0f88891f022f012d92318640a0c0285950b730d2f1a2d0fee42e218688cc3a376d0ddc8d46035201af81b1e0d970378837fc0e080d57037081c2422340a8e0200230191a0c865103270327c0caa18e943e7218311a2c8c6e030c817c00d348fee456781590154e0aa602a881120115e8a3f0c7f810081f7489da261f04a24683219440c9c0c9f032a81f3932a60fee4ca28112032c685f002f7017c41a2c87044382a1c191c1e8d46035201a980d5006e00374035d81bcc0d6f0c680446812b686014547063fc322c3eea1a0c860042fc02dac16ae86e04370a1b891a8c06a406a7035a80e080dee070b062dc68b430191a0c8c6e030621bc51bcc8d46035301b800e0c0d1642f801809165c644e09448d0647f721120326486f146f3235180d4c06e0037b01c200e0c0d1642f8018010c0498d0425d18908251230191a0c911a0306218680c320a8e0c7f83ee932228d46037001ba0322685f002f7017c41a2c98d00382a383d0c0286a40354035d81ade095b42ae0131509142efa0c008b6b0b5304a24683235a80e080d1642f8018010bf00b6b04ada16a5097406e2434d2353870b439781d6e161e143704ee055f8140130fe145208381616098a842a163d04004603231a818dc060c4378a1bd11a8c06a803560353c08d888da420b0219c40dc30191a0c864e064f819540c188d16430d017c02d6410011a0c86a9035601b8011b4887a4427063400c0085f005a7034590b728705435206e48251230191a0c85f805b58256d0d6c8d6f435301aa01bcc0e0f0306234590c3405f00b530c8e1a2d07044383235180d4c06ac035285fe046d42a98507c128912b6986d0553862403014100109448c06468321a881ad40dbb06e381c102ff0081b42d1061d9109c05b946fba1bf117de05f8035201a980c9c186d068b2256d0e1206ea030621809154e0644034d21984197c2efa180c8655034d233ac0c3231da080084a2423102318bdac3419193e05b8068b217c8300427780a2a8500491207328280a19a827441ab11abc8d46035401c101bf60c064683232b90c9c0c9f301504a24301212e449d414583e7412891a0c8d6a038205df84adc112030905f7a0ac02bba2b381282161c168208028946473fa1d090e180710070b838fc0e3c116c082906a24352a353d1a8c06a60354037d80e0c06f42d8f0400435101c10103696c74212180783a121c4038f46118c1341770c0d45df11c7e870c073f97be8b9286a582ee05e900c048bde0c0206018603234190a80179046a3035fc1b4c0df604fba27d9195c8c3a062b0323c0a0c060c42b6237990d3c5f861cfe911b082905dc2feb045c051f05ef908028e7f43a0a1c301c3c0e17071f81c64213c105209448d064bd2018090c028bde02fc02fbc12b68d1646b7a1aa0707c5610200440786f3432780ca0060c43220d16829805208236237ed0d50357a09448d0646b501c102f42256e08008866021b081b83a32386c3a0445ac20a44630bbe4100110d60432103704a2468321a890d4a8d4603530376c0d6c07060bd2018090c0297a212b7099b04cf04b68200a12810942885e2b59069e0ad906a603830d16869d8d168be3977d8248816445d74386c71d4397d1c36395a1bb68d46037885934bd8412710d4c359e1cae1402179c04d0084c976e86eda377d1a8c0d4e037881c101bf45b1e0e8a874643860386c1c7e07180bbe028f82394231846d431fc161c05e40b4104014280a1401138e04f0082904820943095b4228881b8200a111408801052180c8dde46efa1a981a9c06c106fd027d913ee8cae462b030e83064177017be180a17bc05f91a2d0d5e2f290400425121bc51bcc86f446a301a980d5006ac035b0353c11b488db42290229cb19c1001180c86a2037881c102d8e86fc435301b0413ee89f6426c01364103684ec0c1905dc0c05095b423d093a82f90d16858705b284a321338133e12da08028e2f438c21c301c360e1703a3010510b10045c0b65096e096d0401483f8434420a410050940871c471d238ed0e3c8e3e43860386c1c3c071003890385c0e2c0e3f039281ca00e6807390713839b80e8c074c074f81c640e58074203af01051082a173d0ba2a16f816fe05c003fd23fb90b101682120e16b30b9d8fee8200a10780840050e42b88a1a851781464b9ac28f8b9b44ab459b432b90c8c0c8f2e5917242e3707c44271050184d70501864f8d16886c8c0686a7a19380d5006f40c190c064683232780ca0060c468b237990d4c1c1a0a00850144e383ead14ee0fba42771660859705a982f806028200a30190a0289ae041f01088138e04e207d5a1f11153e16f24635031b80c1886f146f3235180d4c06c506d30376c0d6c0d87038305bd40ad896fd0507a1440503434190c900c8f03fd2345916cc8d3e05ed8600825122658132e256e094496e444cb0265c12b68d6a435b235bd1a8c06a60354037d81bcc0e0f2d8f0d064b60235181ad406c206c781bc40e0816c746fba37e90d480d4e0363036581b54056c4b682323c0d3c345a0944921a428522819156e0abb02900256d12de1492180c8d06465721918191e060c464d8d168603234191b4c0df602b6232b90d3c06460647834590e0c86a606f310d98b13014881f74964807d5a29dc0b140b3e4b5405a082b621a906d3c2c7c0b8807fa4b4f228bc0a30051903e721f1109c456520944968844cb0265c0ad2095b46b5235b91a8c0d4e036281b102c2284e2051f01401135c07c444f521920143e0a06141f04004251225192cb4165f0423226b8147c08de445f813880a0087c444f522a7c0c900a1f0467812d912dc166a46a301a881ad406ba040da256d0ab805f8048b84c5825121b141b4c0a0f42b6228190ab806c444ada35386b7419443e74251917f408b60237058e825b410050adc1656441f164b84a322379131e08d6451305008300217e04adc2ef8301428185074301918d656be0a0289ff428e09ea8200a25192c6e883f041f02cf90b408a5a456d012f8096c8bfa02e2011b80bec04c945d38b9f82c50271c423419b029a41a90370c256d08c0206e2a981bc61bb6952d1bbf055612fd06a61c0d05d40ba306a61bbd0a2f028c81f11155e286e128c961d025b2583c0a4206720340a2b7c29cc2b98341415802c320521033905398200a25192c1e04b642b005849107c58460b14582a147c14061bbe1806116c058a0b05219a815be1a0a108c8672029ca295834041c450e240755210f04a24683215240a940a96054b83b981e360f5e03d803ef81f7e0fce03f401fa40d1015ae0ae62319caf54105420a41a8840dc12810860871c438607158200a2519147c116408a921d491d4e9277438603878081c071c084221c84231404a042e204478091c0fc7446f212d908a008ba2b130d0749fe81a090d028666066f8d278ad5129c825021c711c7c870c038903af80ebc53760de886a81a9f0e1e03b013fd8603a1c452b76071203aa8c2e8683a385d0e1c94e343860387819be0eb703b00349d0ccc1a0a231812da18de183209d256ae094289070829157b451d111d838e238f90e180712075f01d7827fa06720d030946425021285123c0480096d091f096d0d461bed0d974366235180d480df60379116a838e238e90e180e1b071f8389c88bc1248178c12821bec8d46037890d98ac107be82e20117823942e1c08d211c60868086f1037064809849071848301285108c8e3a470d8e278a86831fc2a1e155c4ab481f452adc05014a4e81e8514f40faf4277111d84d7055950e180e2f05bf1528853f029dc0f4294c41f5f0e170a79a100509ca04e4020a21f4509e00a771f5f0c07491f854e9135c154b4717a1c650e180e1e03a903af81d740c2e49fe818900bc41a0a1a8c376e16fc118b0a5804c000f4287be4266048690ad8864806d3a3f1d0d4805c40363011c908a0283a205e0501482202df8293c151643d0a171009980fc742b6236991b548d4606a701bc41bf445aa2378369a180e84e1027201ef92434864807e3a48fc0b880c2e497d151682720271c185c84f208290daa4657235386fd4100508e28472442d01051116e130d0f7d04014a8489468200a251918ce14f4428c014640f9087be44ef0277c2600102f0280a1ca91cac870c070d8385c1c7e0e5f020a222dc11bc88cf028893038a61111d8200a301d29b807a14a4f02f38298814cb4280a3ebd09e40631053b81f45138e0414470ba1c390e180e1e075b81d8027fa1a0608028c07453d029f81f5e87d14278013c4185c875243aaa1c300e24072a038881405138e105208028c074a58230b9085c075248d884a08278013c4a584301909dc09de04ef83ebd296007a14266029e80ad88da646a30365c0de20dff053324468189e4c4a08028c074a4f02f380a0292770617213940c480414470ba1c390e180e1e075b81d8027fa1a0a116e1432179c4a6e178c4a6e0de20c4e0c1907e242e004c380f4284cc05dd84f78291244762552301a0c8c0cae490d237d913760d46257b086a021c081b89fd050702738520a0e180e1e075f039eca1641001180c8c0743df2514413f6850044d703118243486460324051900ad88da646d3a1b511a8c06a4035301bc41aae06c6036e01831141c862a022c21058106c166608028c07453f01f45138e063c061723a991d4e8755470d838780e240e66039701c44140e0414423314208200a25190ca80bfa03952395d0e180e1e070b838fc1cb60732075f01c641cf60e96050385081223c0469046781938082884b6420a84c3408e485c542d2050ac0ad88a7a053f03ebd0fa28abf02ab04ff4577430191b4c8da746a301a900de20d5703630183108b006460a130c9a0a2b0dfa42b6235386d542519180c8c670635031b80a00860c43952395d0de2870c070f035181c7e0e5b075f039ec1b4c056c453d029f81f5e87d1455f84ff415dc855502ab0281c096c88cf238d0d07435081a80693c100109d204ee07d7a29e80ad88da646d3a1b511a8c06a4035301a881b2e06c606b381b700a648916040da10e012748837020c81070141c0b3749a807be8603a14600a3207c843df24e7113bc09df098004c19116e13cc4717a1c650e180e1e03a90395c81ec2519180e865405fd0237908e484690467814442752870c071f83a1c0ea404b645a3830b9155e050c472fa1cc10e628e1b070f01c481cac074a038a03a380a0285c5431001888108c897b16cd09464603a1ca81cbc0501450d214310c400aaf0617212d920603a9e16ce171626fa139604fda1401138c063c26c5040144a32195017f4072a472ba1c301c3c0e17038a838fc0e640719074b0105108cc08de4238a4b0908bc08ba02e2a12d90b74092608610946432a02fe809c408b704fda1ca91cac8e5743860386c1c3c0e3f07138397c0e320e96046f211c908d208cf02e2a12d9155e0a1e45ad812144234301d185c92dc26bd070c1c5f09464603a30b926008ea64753a11981c360e1e046f239980e4208ba050b11c3820021005180c865405fd0319c18d40c6e031c018310de286f2437a235180d4806a806b30376c0d98070006a78180917b61312028021ca91cac8e5743860386c1c3c0e17038a838fc0e640e47038c83a58263a0414442381198103688de4238a4b090870045e024e2171509104b4a08008946420a822dc103688de44350233c127484b6423c92c38274813b81f5e866c14cd05e125510450022e04b888b4c37d865744860284c489420a418806174100513bc09df209704b64557850c85fb84c98200a301d09c409c6020a230b90e2287120eab040144a32195017f409fb4395239591cae870c070d838781c2e0715071f81cc81c4e0e47038c83a5825a20414423312da87e3a37dd0c9006a4036305098617238bd0e181d4a11bc84714961222e808bc04b642e2a12380b7410c208028946432a02fe8116e1117446f211c908420469046781715096c8b5a0557897e84a322379145c88ba02b104b68200230190d4406f1040da32780c1886460657248690df88c3e035301b700b30884e166f06a60db9060c46a306f183520d96837891a3860324a0918ce0c6a0637018310de28d4606ab01b140d94129a028024638935c462c08008c074935849dc0a0289ae032881f2113be04ee061723ebd138c04e403df21f450a320a0e4507a29dc0c900524420c84588603a4794242c07be428c8496c24d6050144fda31782078840144a321d491d4e87554386038780e240e2f038e01c840e22497e0802894643952395d0e58870c070f01c401c2e0e3f038c81c78082884a04250a10788f4c1005180c8c0744d7048690c8c06480911848f9247e0c2e427281390082887d1470ba1c300e3804a1423c843650de28d460365014910ca20a77089107c884ef911d8200a3019180e922b0617218980c1886f146a3035580d8a0a0e422c2105408288e174386043b80e54140208028c0742728311808288500470ba1c30395410050ea48755438601c480e3807110250a108020a4283d195c86c643520df78200a301d222211f508fd21388138c04e1020a230b90fa28e17438601c70094084a14244011e42404479a186e33da09d204f107d7a29dc0a6490f546cba35183654301d0a0289fb462f047a061741005128c87524753a1d550e180e1e0389038bc0e38072103889104824010ff8603a188887ec18f028042519180e918e08e0047050a30051903e421ef913bc046604fda140111bc89c6045d02858238c870c038e01281091c04b6439021c851c360e1e073303a9c0a2a8c5b185d0946471f81cc8096c8562144f111e23770719470f038ec092212821a8c365e08e288de422804688236010ee0a010cae432310d98250a1d490e181c7208028c064603a10b813bc04f2025021f210e38870c03a9030b9185e0c9e0c1906f146a301b141934065405fd02d9c2316065104fda1f21135c0a0e03df21178142c05c5428aa1d250e181cca0e54906143860e3f84ef111d8200a301d0a30051903e421ef922221179020a21c450e24075508a9014050a0089c604ef8c2e84a32277808cc0500446f24549117407524753a1c301c3c071c039081281091c12da2242301a116e045c03df23f1d0a3241c608028e2f438ca40bd0e180e1e070b81d481c760e5708a901281094285004210010b820a41ca84fdc13c86174301d18fc0c7a185d04004378a1bd11a8c06a80362836d80df20df606a782cdd195c881b441d02bf80b02083605070649820023019166e8b364899818a8103685810c190b86207705a20b730c0643512353d1a8c06a806db037d80de80b364657218a80c381832180c8b37459b22bfc0c54183209dc3ebe195c864e0322860c8233019443e44277828041c3070bc30190c6806360c190946445b8211911bc8480046784b68200a25190e548e57439621c301c3c0710070b838fc0e32071e083081281094284144240022dc096c84c611bd10ee0280a41b51cac88b704838386c1c4e211a135c04e1029207d18251234190bd005e90c0109464603a15201e3607b007df81f940fd2063c031f030b90ea48ea74386038780e380721025021285123e0482096d064e0c1904a2468321a240d14256e09448feb03f1095b8200a431809428e3b438f238780e20071903a1011c9107e16820802841e0210811c921121682080289464603a2fe80940871c471da1c791c7c870c070f01c400e240e17074d81d400ea40719039601d78082885014280220f809ca0472446f230b90c62063202eca1a0509900b76035005fc84a3211c908e288bb023284b68200a423809408e3b438f238780e20071903a1011c510b62cfe0802842c042f011c5167e8719470f07418603a31ec18ee30ba08028e2f038e011c5085812821c2e870e4386038781c5e071c039081281094289464239211c512f404c6096d0b7f03240cae82e202c3c2d041005180e905343860385c1c7e0752020a241840a02863e031e0c2e8200a25191cae872c470f01c400e32071e0250212850858048e046f225e825b410050e38072a02502140513f6863c02170411020a4124009e004a044fda1c790e201cb2180e8e174388a1c300e24072a03aa814050c7c30ba080289464238a11c9119c0468022e022ec082884b6438723878390c301d1c5e87194386038780ea40e570280a27ed18bc0c7e185d040144a32226c089c237a12b686a5435306b6825121ef81f0c256e180e8a5e452d218840a448c2e4735a1c403aa4301d1c2e8e1f4388a1c300e200712039b039ac0eaa052206172188452dc1001094486a206b50206d1fb6256e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21454 25549 == neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21454 25549 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 111, 113, 128, 145, 169, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b64 b72 b84 b96 b106 b107 b124
