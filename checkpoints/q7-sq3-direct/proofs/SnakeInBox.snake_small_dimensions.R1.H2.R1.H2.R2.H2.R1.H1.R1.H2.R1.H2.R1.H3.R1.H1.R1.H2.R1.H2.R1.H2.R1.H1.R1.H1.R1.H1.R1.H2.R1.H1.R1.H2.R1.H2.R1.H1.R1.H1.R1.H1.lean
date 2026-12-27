import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 4496351235)))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 110512261111943) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 113810124955783) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))))) (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44531361898509)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 88859811120682653817520134) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 101716168319113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 1400875)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 25841409253391)))))) (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987297813)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680279) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 8657575993) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56630687948871)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 57729259987013) (leaf 48933703852101)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 119310502125765) (.fork (leaf 128107668906181) (leaf 119310502109321)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 121509793849541)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130306960629957)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 61028331806791)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 131406606491847)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 132505178595533) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 64327403610181)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 65426781003799)) (.fork (leaf 65427317907479) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 136904298930377) (leaf 142661511833270045606740120))))) (.fork (.fork (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025179297)) (.fork (leaf 123709890961569) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 108807751488355205487591464) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630434348)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 140203907735759) (.fork (leaf 149311710744885116767158446) (leaf 132507192107217))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151125025727869210456654004) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554777) (leaf 136905775554745)) (.fork (leaf 136905775456441) (.fork (leaf 136905775325369) (leaf 136905641107641)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607277)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4309255)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4243829) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292993) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424121))))) (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4440541) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 98967589650476) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 13690953804) (leaf 14698512460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7fe07ff03ffcb53864ed680c01fc40fe40fe647f381fd00e740e7603ad03ad80eec0eee07bb81ef00f9807cd03f303f3b263c1ff81ffc64e3326da14180e9c0ed703da81ef1c8101f020ffc0ffe075783b9c0f7407ca07e7390207ebc1ff81ffc0fff2d4e193140fe207f207f323f9c0fe8073a073b01d681d6c0776077703ddc0f9807cd03f301f8197161fd60ffc640e321c992ecc3cc073e073f01d781d7c0feec96f0fff03b8b8fe90afd9222147c87fe07ff98798c5bc8ff6077b83dfc0fa207d207eb01fd81f8ce3fa42bf02c380fb884d82dbc03c5d0a08628345d3815b8c91e6497469b21a710cc80ccf06638339ea85c1001169c855042a8a2a1c0a880a76053b9247833ca33d90cc80ccf0339034d8199d527208008a3e45a721ff81ffe5a9c0497024bc09300499072381c940e880746076b03b5c0edc0771477303b9c0ef00ef6420103bf90ae40b0e02b003b7d0adc6450322881d910a0805e6026e1918c09b167d2147c8b4f438821c450d7c0d7f037c81c140de206fc071f81560b3e42e8442868293c54c81094743104dac8950a3e42980125462b285a1086699b487ff813f812f4a781434221a150d0c84c603330333c0cd206700673833bc08aa88df422f0445ad4e02178c7fe64147203a15f8c858642f477f22c3a7c4c1ff8c6b08572c8515a9c076322c38086a3a9ec8025a9c320f151a50a0c072d07bd01f115eb885e6b1490a3e6d4e01cc00f6a07ce03eb29fe9161c05e6026e4f1987ff81f840eaa077103dc03e3ea2441ff80ec00efa03e103e9c1feed469c3cd63fa442f18ffcc6b88eaf077381ee80f9551a6179e075c03bc03dec1f3d51220ffc63f643bc187987f741001147c8b4e43ff16a70c7ba892e024c012640e4a0746076b81db81dce0ef6477f38d740ae43ff3274d1881433680c67429701362d0f41ff8c3cc62de47fb01cf81cfc075e075f03bdc1efe07c003e881f481fac0fd703fb18d74c792d00e310187dc83ff0ffccc40a638271e1a136b15f428f90ffc639403ee357c8c5540f17715e018c118ce93b7427c8281c0a0406c103d2a1ec10de80dee05a72233c08c005800236357b80cea86764677233bd0cc806660667819a4198e0679066b835180d500d2f034318e61171c54a2c4230b4f42dd2add914f78a12169e8a9631c40319d0c6485cd02dd22f1cc70aae036c593154c6cf428f914bc050409dbb62c90d821b1a147c87fe31b4a13e414bc0504050381408276e8f1743d2a1ec10d8204da0360037b80ffc636d031838aa893501f720ffc062e28c393ccc3ee42d3d0ffc0c67431922e9cc55405cd03ee216e9178e0f17426d620b860be31a83ff18d580ebc0ef607bf81f46a34c15c8c658633b319f18d18c6986349428301d380f6b51a608ac0e9e03a954699ff993a68c40b8d0e14ce075103da5469ad4e15d30c6700ec603e254698723039780e6551a60e8a076c076f5469851f266d0bd0013b7436081b001bdc07152856179fc278284dc9f195a9c049701c940e8c0ed703b703bf97fe662050cda168ccbd001d23153f24d5969ce86c1038ade7f8200228f9169c87fe07ff16a70c5e0892e0497812600932049a039281d181dae076e03bb23bd91dfc857231028ffcc9d3419b42f4001360276eda1e4360814b809b80c66600901d910c3414074d9a81da509f4051804bd244a84efc3ff8c5bce2e270f301fc41fce073a073b01d681d6c0eee07bb81ef00f998b3a0ffc0ff603e881fdb16cc1ff81ffc5a9c03fe387983fac1ff81ffc62cc07f321ce81cec075a075b03bb81eee07bc03e681f9a5c5c1ff8c3cc073e073f01d781d7c0ef707bf81f000fa40fd6315da1ff8c57a620a1e2f04daa8f762af147d0a3e43ff01f71a01c55f231028ffcca94c0f17426d18aa8c55c8a5ec50713b7436081bd01bdd8aa6a0242d3e09fc62a6311f8c66851f21ff8140e050203d2a1ec108c00b4e45a7a233c0b0008d76af7019d50cec8cee4677a19900ccc0ccf03348331c0cf20cd706a301aa01a5e06861fb102d7d171c05ba55bb22e1c92a0d59e0ffc620a078ba1368a8f607dc680702c38c40a3ff32a530319d18cc8c17311fab80d1b3c8d9f4368213f80d7c06c106c381b140dea0701036001c78a30e8b4f431aa1ff81ffe045002c0069610cea86764677233bd0cc806660667819a4198e067903548335c0d340d460354034bc0d0c621102dd22dd80c2c061405c3925400f4a8c8e421c21180195c041505a3229eb10941005169e87fe07ff81140276e86c1036001b181bdc5187427f0160034b08675433b233b919de866403330333c0cd20cc7033c81aa419ae069a06a301aa01a5e06863108816e916ec061605c38170492a007a5421c21180082a0836053d02afd0b2015e2169c87fe05c70311816bebf620f610584a8df07fe30f9957c80fb8856ec405071858a2071a82b6815040b0461fd0d2c21496df4419d519de866403348331c0d3c0d3e0354834e8631d87be0ffc057e0587180b43ee41001169c856e02a0815390aa0c99f053b981f85afc1001147c8b4e43ff03ffcb5385f81425e01370c2d6856d2807015c815be0fbe07df81f840fc40fc703f201cd40e6c075503ab01dc80f7007b907c781f200fca8faf428201798c374857e02a0986ed0a4a1a58433aa33bd0cc80669c1134a8950930b4e70d922e3809b01b2c0d5f82d7d0b089372147c8b4f431ab86650e208712471321af80d8206c206cf01c141c6e071a06ef0b80c0b748c67463321850191c8caf2027a2999148eb00a169e8635426c06afcc3164a8d02dd3861c0e0a8601435f01c60394e864d18cf0b4e70be0180595180b4f431aa16e926a88705436081af81c3e07180633219585ff42d3d0c6a85f505f3816e90e0a8e0e435f01b040dda071806cf838e818ccae030647232be027c11c51ffe5a9c305598570c2a088770241024181c8c0736473d039ec0e8460ca1d0f047147ff96a7008ac0480024081c880eac8eba075d81d88c1943b1e1ffe5a9c30a2184b90e62075103db01f211f2e0f9f03ea983287d7428f9169e863547ff96a7016de0bcf05eb817b00c8a0646039e01d701f3c0b6703f121fe9a03adf3d02820179809b1016608e28a3e431ab6a70c16ee0fa4483814180a140a16050b814300e5c074e03b681ed41eec07be07c303e1c11ee047e063f81f150a0805e6026c184401ede8584c2090b4f613d909680c088c07499e02f7817cc079142dd22e38173f1872169c9b2c02b7015044ed8855045c702e3cc0585fa30f230a3e45a7a18d5b53860dc42dc81814190e074003b001f081f4e07ed07f783fed0a0805e6098e21c611c6c86be0361035ec1b6e0def108f97e311f7684d902c26064851f36a70c1aa60cf43a283abcc1a03b1a147cda9c0392039bc1d0c8504adab5a9c3064a1dd40ef20eff42f3358cad4e183110bcc102243f83ff3851f36a70c17887f06b64a14101c0c93c41c0f0a3e6d4e0d145adaa85040ff30fff07df03efc0fc20fc703f201cd40eaa077203dc01ee41f1e68b208008b4e43ff03ffcb538057e303c03ef81f7e07e103f103f1c0fc80735039b01d540eac077203dc01ee41f1e07c803f2a17983534e07b4292869610cea8cef4332019a40adc0541066381a781a7c0d3a035801541933e054e58c702ed914ee0b8f0407a2258563ca1250adc054195130471431ab6a70c096858a02c702c7c1cde0eaf03dd01f280fd207ee03f821798161c07d9702d181800f2c8b4e53b62aa39171f7e8e0bec133c4388a35fc3ac886fc58f304d9029281e5934b085f6099e233bd0e22866906bf815b80a820d3a037e0b1e42a7411c5b53860424241039e81cf607420743a2c3a798d6a70c06c8bcf039e01d701ef60f9e03f401fe00ff48b0e30168fb7b011a14180e5c074e03da83dd80f7c0f862de221362df542d3d267887104388a1af81afe070506df9529c2dd56a70c0348456039103ae80ec40ec742f302c3a187c100108e08b4e6d4e17ff9101c08ae0457811641d6e0ebf076322c381d4e856e02a0811b10cea8cef4332019a40d4806a9069d02be9933e055042e40b5f8200211c1169cda9c026c17f91080a087a021f039dc1cfe0e8645870399d0adc054108f1a19c919cea52843320333c1a7c069c0563a2e3c2a8428f9b5385f9c2fdb81f580f880fdf07d703fec1ff40eff2fe0a2f38849eb1590917813e40a020a0620100f7ac169eda9c079baf7180bec133c438821c450d7c0d7f038281c280e284f610b750b4e6d4e01f799e58856e0d9606afc174e2a8e089d0551851f22d3d0c6a850402f302c38bf18cf194304818280f840fa703f683eed0c62871a436081c48180e85f90200326700adc1d6442a09265814ee203e169c863443ff16a700b5a063a063b016a416ae07f9458703ed90adc1b2c02a08e86c2a8428f9169e8635428201798861e8609030503cd90c6295bf26790fff2d4e16becbebc89af026d014941d1e078a03c721e301e2c078803a401e341e1c8765072701e141e0e0e4f03c203c180ae4549642bf02c380f0ccf1945d3869610adc05410677a465c2a842d3d0c6a8fff2d4e17c5116dc0b6f05e782f5c0bd80645032301cf01cf6075c075d83dec1f3c07f802d882d9c0c7c064103f121fe91e2c85722f9e97cf90afc0b0e1cd88fb7af8f5f3a851f214c09e30b80e147c84fe2f8f83edd0bca13186a65a1c410e228712435f035fc0d820dff038b01c500e340b3f448f0160034b08cee466797c850a05756ea8e414250f31056e44150a3e6a7204c61a03a8ba702f2826dc1f6e8798427f5ee68200a28f9169e8fff022816a70bdc28827039201c980e8a0e8e03b601db41dbc077243ba81de41df6077e040b010380b6c0eff43b2a15c809fc5ee4274d17ba02678384f4767214c0276e86c1036301bd01bdc043802b00ae940ee0854a0aad05e524cf077082c20e6bef09415f8161c39b00ee10b4f431aa3ffcb5385ec14302818240c14074003b001f081f4e0fef03f223fed0f1a8572027f17b2d0afc0b0e1cd80fbbaf6421794933c3eee826c8630438d21b040e24133c15d28f3687ff97acc1f7e07e107e381cd40e6c075503ab01ee00f720f8f03e406cd87874100108e08b4f6d4e015c8b85e5e77440701158115e0458072301d380ea20eaf075b83afc1d8c8e8f5ff993a683368133c03a4b7a00276e86c1038a81c68bcfe0c664633a186880241407430b06cd40b748e9745c70146009f404b002782349d0d28866403330341c91a286aa8c914024147d0a3e45a7a14b8140e2a7e515ca748c0b60dbda147c8b4f431ab6a70bc928a67039801cc80ea40f6703da81f280f9c0fa603eb21e117fe64e9a0cda0e13d26780530029701e49276e844d036081c6818cc8c67430d10048280e89bf030b06cd40b7487aa43108146009f404b00647251bd26288ccf28330a3e45a7a18d5b5385e2203c501e390f18078803a4039380f0a0f07072783c18a92cbff3274d014c00a5c09b70cda04edd0f0086c1022681c6818cc8c6760090501d0c2c1b3502dd21e090c420c8e498a21601ea456a70bc1c07c403f803a181f5c0e87076381f147fe64e9a027f1784d2098499e0fbd133cbc2108df6e1988dead4e01601342428f9b8dc5e014398839981d4c07b607cb83e7c1f1c85e51bcf34041c27c100108e08b4e43ff16a70bbbe8877043d021ec0e44072e0737839dc1cfe11e34733b3a680ce48ce7427f0179426780664066781ca11a2e06a903428357c296ccf2a02ed22e3c09641356169c863443ff16a70bb8c85e802f482f5818ec0e7a075d01ef80fd205a905ab83ed99d3404fe02f284cf01e5ecf4842ed2357948dc357e08e286356e68a241c0a0c050a050b0285c1cbe0e9f07c3023dc08fc0c7f032103dbd09fc05e52ead376c1171c0580ba315d802e96a2f9814f649de460b818581e7684602ecaa1c410e2486be0360835ec0d9a0dae037281c581bdc071a05573254018cc84690312b5d5427a44cf00f22849e0287013910d2286924693219900ccc0ccf0663819e40d520d6f0673034b819f60d160359049b6a43428f90a5c0a5e02811759108028be6053d818110e2087114389238990d7c0d7f036081b081af60705037e037b81c0e518764a80add90b4a841445674dec85a7a16e90e0a8706435f035fc1c4e0718071701895bb8428f90b005d192ea3a14b8140e05022e7003ced0f52933c023001e45b9f888df424f0259c19de9a6b12f50a3e6e96a2f9814f649de460b818581e768460046fa19d50cec8cef4332019980cd20d1e034901a18ba60dce04298174b899bc4cf00f22850e28e7040145a7a16e90e0a86be06cb01b501b8c06f503880389c0e30133c0633a1865b9c4853e055721070106e13a2171c0b4e6e7e069610cea86764677233bd8d06866403330333c0cd2095f0663819e40d520cd706a301aa01a5e068605afafd307ec407a9462303199a92413d6147c8b4e4503814081e7687a94230157b811be8b5f433aa19d919dc8cef4613019900ccc0ccf03348331c0cf20cd706a301aa01a5e06867ec50462025684e88200a2d3d0e208712435f01b041af606f90382837b80ab005ba68c3a52c514f7598eb98c87ba2b64a1f651c0e84fe02f281b081c4c133c2e5e8796851f37244b976875442f2813f8709e89b703a5211340b009a060b005cb642f2866d10e68ffce147c8b4f431ab6a70709e8530052b814b8136e13b52e490ffcc276e86c106f701c6818ce8c6660090501d366a061602dd21884191c8e37498a21af8123c070102d32531c1e4e8f574226813e8ae449a0c997411c1147c8b4f431a36a70141e0508072f03a781edcbff3274d0ffd50bca05300297026dc276e8790436081c6818ce8c6660090186809fc14074d9a818580f5085ba425802e3813be906c91a30a962e3581612e2bc21dc0e44072e0398839bc1cee0e7f08f1b3a687fe606724673a13f833680664066784cf00d520685236187288238228f90c68da9c2dbca1418141e05080284839781d3c07b403dd03de89d343ff30cda0feb50a60052e022684edd0d82071a0633a31998024061a0a03a6cd40f5084fa02580277d134ea37a0d2b498963648341d2d7352f6b538057e2e11239bc1d5e07ba03e501fa40fdc07f043c422c3873621f66080084706d4e17049101c08ae075b83afc1d8c8e8f458703a9d09fc056e02a089e5046fc2d390c68da9c2e04216b418ec0e7703fca1e29161d51f2b5385bfd443b839780e6407410743a393d161c04fe1cd80734ad4e16fcd14ce073103da01f501f5c878545870e6c47c756a70b7ce078e43c6039380f080f06058701e190adc05412544a76cad4e16f750e440e9e03a901d841d8e8b0e027f0e6c03aa41001b5385b772de5a10141cfe0e8648f1a2c380ce48ce74733a1990199e056e02a081aa40d388b7ab5385b982da6813f8b78287d6458707c6ad4e01f15161c3dbeb5385b9e458701f141ff41a58433aa33b90cc80ccf0663819e41a1e0d1703548339cb742315921e682d39169eda9c134221318267884c40388291a10d7c0bf70382845345afc28f9b53809b74d090a3e6d4e03dbc0fbcbfad44dbdb4f8238218d1152c5b8b47b381f0411cc04740637813f8b614856e02ec3c418200228f9169cda9c2dbca14d00a6a0a6e03da83e9816ac3fad44db815b80f2484fe02a726ca67e0c13fa4cf413fadb656a70174e5b6b428301cb80f6a0f8603e2a2c3809fc0f6f5cd7c61ead4e16d811d0c91e345870339d1cce8ccf02b7015040d381542b68e5b5d027f5b57831a36a700c720ffa4587151f87dd428f9b5385b2944db96d28b69a5b4f27990f37858709a08793d6a700f888b0e1edd06345cd8231bed8541001169cda9c029a014d41ece080605ab01f59161c07c6427f02a7d1a6c8d37434e234e91a76866403330333c0cd20cd6033c81a0419ce0cef068705a3c2f9e6a46b5385b2442f281f1009fc6ac2b5385b2003e2151b43ef418d5336885e005dd01c151c1ccf37035f01b040de00df7038081c401b3e06fa170195024191c8ca6027f16c281edc6ac20adc1a904667834bc1af4546f4238218d10ffc0ffe2d4e02838141e0c6e065d8a4e8238218d11ffe5a9c02c502c5c0b1a0c77073701ce01d5c075803ba03dd80f920f9607e781fa00fd807ed0473811d41f7c8fdf4787a15c809b45ac442bf02c380fb084fe02b701504b594430f45d3815411a6c8d3a469da19900cd20cd6066381aa419de0d0e27404648851f226dc0f2abc41422681762a48c28f9169e86356d4e0ffcc9d3419b41c27a14c00a5c13b74360837b80e340c674633300480c34140744df86cd40c2c07ad42dd213e8096005180310851bd191c8ccf071ba1a800d7c070102d32531c0fb0844d02b75a638238228f90c6887fe07ff03ffc0c4c5a5c42c502c58162e058c02c6831dc1cdc0738075701d601dcc077407bb01f241f2c07e647e781fa01fac87ec03f68239c08ea0fbe6a34833180ae45a7444d7813701e1e85859e955a6242bf169a4873e84f9026c169b07ffc3c3e147c850105033df5826c16995179c4f4a1e1f07d842b73cf182a08ac69ff98ffd4ae9e07d84787a136aa3741001147c8b4e43ff03ff81ffe59d34497024bc09300499072381c940e880746076b03b5c0edc0771477381dd91dde0778077b21df01df40cc602b9168347fe64e9a2d14a2178b4665a3718ac8c4e27c4c408820980764421b0edf851f214c009b813b743b221b04086c06c006f7142b076fc28f9b42a133c03b321360b43c84dc03b2227f812f494960d0b315926aa81811180e9d23153f2de681dbe856eb3e91022082601d911dbe84da04ff02c1c0add67ba0afc5a006d0116821179d3d961dbe856e04ff81360b3dc10e10ec94f8a45e74f89acf083b7d0adc0435026c028f9b3ea84dc04db81d9113fc9e06243c0c0742fc9b8585a7a2c980be825ccb369097a42ec8341d0d0a868643320333c0cd20d6f035b0494818ae860d351909ff2cee01d919f1404da9ec50a3e426e047f82168315909179008d0a020a069ee70a3e45a7218d10ffc0ffe07ff966550b5a0bcf02f482f5818ec0e77073d03adc1d74077903df03e7c0fd207f647f7816a416ae07f143f0b51a4198c057204ff81362cd9562cd9e4f50860b0a2471051f21ff80f1484dc2ccb8c56423fc122f24cf03ed921681a586011a33bd0cf085010503019a419ac0f5e47a3a1ac01adc0c3e03082d5a85e7126787db428f9169c863443ff03ff81ffe593245af018140c0c0c0e0607818200c720e7f03a083afc0ec20efb07c301f500fdc07f802d5018d81fec8fe747e3b51a4198c0572026c027fc147cd958426e026dc0f18879a42c2965ad0bb351ea08e0844d2cb1219900cf2595d451b011e121e50cc60cea069903510353c7e58237e34b095c8433aa166408ca99eeb29e857e0d2c219e119ac0d6e0314a14880a4964ea0800bff31ffa8e13dae9e0fba45d381e310b0c062a46b3a1ad91adc8664033483358198e0686033c04451a94012fa147c857e1eefb3d714e900ba703d3214021cfc11c1147c863443ff03ff81ffe58a0428302838141e0508028481cb41cbc074d074f01db01ece07b403dc21ee81eee8f7b07bfa1f0811cc04740637033180ae458a62c7b9643409b059051c27a15fac84428f909f209fe220321370783428f9b20a58ae880d0400451f21370136e0f0643c821134295a8ccf068b01a340d6409a7539e1049851f218d5174e58aa2c6a03db9179c104c478321c151c1cbff3426d027f80d7c06c102b002a980dda0df706cf81be81c742e0302ac09d207c985421079d21ea1191c8a3a2c6aa26de7aa4faee7aa428f90adc58b6426e0408909b058b745ef017d80f2084004226811510ce48ce64673a19900ccc0ccf068b81a280d3843b944d3a13210aa2855045fb810960034f0a6a6943c1909b409fe4f8b0b269d0904014228021d9081010ea4e903e4c079d214003d4415f87fe6104c05838f6e842f1628ca872bd72086a0f6e45e72f5c8200228f9169c87fe07ff03ffcae908a67029a014d40a6c0a6e039801cc80ea00752076f01ed41f1e87ca03e623e780fa28fa704030201c16ac0cc602b915f0d0afc587c53fd2137065228bce64f50a3e6bf981f1913fe26fc1efcb61640f5485002c3722e9c179c0784426d580f8238228f9862689af029801370136e078443c925241199e0cee046fa237908bc0465023c233dd19ac06b9092958568f002233c187cf2a608e08471451f218d10c6a8529052b814b8136e0792422685241199e0cee03428351c0d6a08df446f2117008bc04650803211e10cc8067a433901a58282a86660221034fc0d7814cb031e2323c0c1a05110314a15d5149c861a02bd016400acc85f90269025e912765815435f036781c6e110b464722ce80908848e4368a1b491afe06c1038881b900e2b604a1b8c07100713813b10c008be6185f57fe466781ae024a44fed435a21ad91adc86660334833580d020686033c012f911bcc8b0094d0470467701ad411be88de422f0119408f08cf7466b01ae6a39c28f9152c09ff2bf40feb5135e04dc04db81e110f2485d9af790ba7054fa34d91a6e8d3a469da19900ccc0669066b035bc0d020cef035b0343824a408df462bb5f440f0884da025f35ef2bc7440890bc40705470721af80d8206f006fb81c041c7c0d9f037d038e85c07500e7fe64e9a2ba615d3c0f0884da04ff57ac854fa34d90d388d3b67e1a1990199e0cd6033c8345c1ade0ce706978343824a44f602229578d42c301764153e8d36469ba1a711a748d3b67e1a19900ccc0ccf0334833580cf20d1706b781a0419ce0d2f067781ad81a1c1252046fa4451097c8c5767b001384253428f90f8c904c1ffaa4cf00a600529052b814b80f2493b74a4821b04199e06c0036c01b901b9c0dee067701a980d6a50ac6baa8161411be88de422e0231808028470431a2780008ca3df943d52117813de9006423c218680cc80cf743390505519ac0442035c849480c528c170306813b10c78841c112fd00a8200a2d3d08500976420a2174898ec28f909b810226b190435021a01f19abe41e1208008470451f21ff81ffc0fff2b6521158115c08af022c039180e8a074e03a881d551d5e075a43ae01d790ec00cc602b915c5510bc572c27c5a10d6b6fc28f90afc4f8b421a827fc09b8046d4753a19d50cf08bce03320335862b2122f08ff1008d1a4e06a906b7835b80a021252adb756f0426d027f8adfa570f6311d70c9ff993a68adf00ea742ec811b9169c86754677a19e14c5086640334833580d520d6f0343035bab51415f87fe64e9a2b7c02c1c753c413026780749446ba19d534ac866403549292851f23a3d09b809ff046ba19d50cf08664066b0349c0d520d6f06b704948adbc857e02c3157c8753c28f9adb28501074bb4c92a86d5b581d4e8bce849f1270a92f3ff3274d0408862b20604499e0748c54fc8bde05c7119322a6c27feb62c11c50c6a858e058f0b4682c28100108e08a3e43ff03ff81ffe5690443b810f010f40722039201cb80e620735473781ce90e78073e43a0151a4198c05722b500399d0adc08a643392339d0cc80ccf0354835bc0d6b395624a454a412f7569d072722f3ab4dc13689eba9b6e147c84dc08ff048bc62b210b42011a28180a02072a5a1e0e5783ff03ff81ffe54b602b015a040fe40fe643fa039d81d6c0eee03de03f389cf01f82147c863543ff03ffcacc48cb70663032f80cc00ff7073f03af81dee07c003e903f5c1fdc0fc64647238e90d8206c00707159a009b1594e0ffc500e1f6303c5da9cb545292a1061e0ffc0fff2af183fdc1cfc0ebe077b81f000fa40fd707f703f19ac8c0f17426d565183ff157cc3ee4fb1411bc88df6748a4a491aac86ac46678335819ec066aa97b0a3e43ff157d9abee07dc6807069610cea86764677219e19cb8866403330333c19ac0ba7033c819f81a3c0d270354835bc1aee0cfa03490339c1a5e0d6e2a8384948a4bc554d03d2a26e8a64807b06b0da12545c0685a12a1a2434085a41ff8ac3055b20f330a3e45a7218d1129c0512026c0113429960452431e21108191e060d0314a187416be8b762afea1af80db20dc603768389c0980bebb461782798274c35ec1b7410b40262826193690265e09b157ce0ffc55f22af787dc8df04f13a8070ffcca9cb53a209b12e320d528d56435621990199e0cd6033a833d80cd408de6aeb88df87ff956740fc407e4039b01d580ee407b903e4069e9174e54c9aba7040042382119008cd3f12147c8fff07d7b40387d8c1a584787219d50cec8cee433c213700cc806660667833580cf20d0f068b834780d520d6f06bb81a481aec0d6e0929155340f408a0607ff956c40f2884d929210470451f218d1098c094e028901310901884d80a658113417bc0be7031e305240c1a0c0742fc81359147e96220ae44f01431aa2e9cab228c862ac981e3509b405d9826d54c92a7e8fbb851f354b1097804dc2ac4a39ec1d7654fa873f0a3e6a98a2a58aa825581472f83a7caa031876147cb58c6abe239981d4d5476aad284d80d2c219d50cec8cee433c219900ccc0ccf066b034780d520d6f0349035b824a4554d0a4823ce8200b5511082404d80d2c219d50cec8cee433c219900ccc0ccf066b034780d520d6f0349035b824a4554d074b228f92920074a42fb04cf10a24094e8f890b4e5a1e0184008c009bb0314a271d0c3a0b7b16bf0a3e61cfb5462780411c5147c863542c702c780e72075922aa33c5d140c050105ef017d80f448796426cc0dbaa970feb5418e1f661ede84d837c1415c2a94b54783c45549daa3c1e16aa4ad51e1e0f55222a90b5478727d54783b2d5478a8f287489da554c8252544064503014041e7cb43c1ead0a06028081da168781daa34f4cfcc03ff049c00fb890b427aad1d9862b230dea4d4115108aa8400658a0470851f21ff8140c050103d2ad0f03d8428180a020f3b5a1e07a9854b02f3809b104da147c8b4e5f63069611e2c8675433c228180a020664066b0f86d1ebe8d1e0693835b80c3a05c9a42f54b943608367d8a0d40d05a7c11c50e208e266a6ca1af80d84059c06cf0381c0908ae0325c90710471321af80d840d9e07038b80c2d2c1c151c1c86be036081c401c7447f6180d131860b2d4a1893821aa51aac86ac43320333c19ac0675067b019a811be88de4200211c108bc08bf866706c006f7042d28c3c1ff81ffc0fff042f151200fe40fe643fa039d81d6c0eee03de01f341f9c4e530fc10bef85f10df74928ce98862ba17287e982d7e3dc0389a11bc88df4423820bc407c11559624115218ae8c56430ecf1e8583bcd7aa3c8e13d7fe619b40f1d291a0e314f3f64c4a333c1a0e8ce7035001990114e8ac6444382a1880342d3916ec0be605afb263c0c0084b202fcca3482b706cb0d9e551a87db42bf9cc14aa393c6c1d200f1a078507838393c1e1f3aba24a53fb6147c89b7202c933c954727668583cf4a82b706cb0357eeeea0afc9156147c87fe07ff82178a8908bcf073d03ae80ef207be07cf81fa40fec8fef03f0a33180ae40a3e67c4210d00f1484dc05e7048bc23fc3159189c3008d0afc0b0e027c828180a033e1e147c843429fc14fe4a85c10ab2a1a87a30a86ecf8c6a1d23318a83a540fa87307fe21890a3e426e543687ff977e82b93268821a8e6786cf2367d0d7c06c1036c81b008f542e9c9f1887fe0862228f91ffe0cc602ef017880bcc542242b9177e95f8541f82fa02c9855d550743d195072086a3edea83484350e690fff0bbf2bbb4169e85ba48559503c7fe6857e021a8399ea07410d47b7c1001086a0fba03ec14bac3ef417d0164c4e844603216910ad015620c688635460b818345d4285f4059313a110ca4a4600ab104350ea90471451f21ff81ffe0a962807146ed0afc0b0e29f1a12000902072203ab23aec1d7c8762192823318a5e404dc64d104004238a28f9169e863543ff03ffca7120fbe07df81f881f8c8fc703f201cd40e6c077203dc81f201e1c87e5466314bc809b80432042f827fc101eb0520663a1995199c8668433533a350f40866403330333c0cd20cd605030359c0d2806b8034801ab024a409ba299201eb1a72611ea436ca1b691b6c86be06bf81b041b3c0dff0382838dc1bfc06ee070301c4832400c074302268d518f4065002f90327c14cc85ba42d22249c17f62cfe169e8d7b46c321af81b0e06d9038401309130c84b823990a3e694ba3318a5e452f6426e14df0a6f2873103db03e5c0fa007d564d1047142410241a85e4100108e08b4f431ab4c68a5ce85b90302818240c140c1603a001fb41ff68432042f827fca1e8080f58290331d0cca8cce4334219a99d1a8f4e433201998199e0669066b019d40d12069606b3833f80d280cf6035c01a400d58125204dd14c900f64d33e46bda1af80db2071004c324cf00c08893b026c03cd917bc4f9625b30401451f34c790db286da435f035fc0dca0dc72995a25bc082884a90274a2759149e045c027b22318236c28f913dc84f544630293c08da845c09d50b4e461f0233c7c0404f142e48b5f8261247a812be52f70f650400451f22d3d16de073c03f401fe0a03a87fa438821c490864085f04ff81af80d82080f5829035ec1b6c0cc74332a19a10f4886640333019a4140c0d67034a01a40098491ea04af83d7d187d485e0f1a0f1603c28393e973c1001174e0bce078781e301c9c078e42190217c13fe4e8d101f0a3e696f81e201e0e0e4e1934226bc136f3fb2147c84dc296ca1c900eda077564d10471451f22d3d0c6ad2b32950a16280b1c0b1e058f839bc0fdc047c047f031f80fe0c13804ff8c1480f448a06295b214b0a56a05ba61a821c151c1e8708435f01b081b0e06d903710361a6a34a9ed171c04d88b430471451f218d50a140a16050b81cb81eec0f86047b811f818fe07c544ff8c1481e768a0622dcc350851f2c6f162b2122f08ff03a1913fe40234503014067c041001147c87fe07fb03fdc0e7c0e7e077b81f000fa40fd607eb83fb81e2e87fc42190217c13fe080f4663a1995199c8668433533a350cc806660667819a419ac0ba7033e01a581ace06ba067f01a5019ec06b8034801ab024a451d9292f0c1480f4a8a06292b212545c0685a106cf2457c21a010cd035f01bd68ee411c1147c863443ff026bc136c079967cb4fd485a722d3d0ffc52452916a1bd51bdc86f8435f01b041b0e0d9e0382838dc0ddc0e06036e523685a722d3d0ffc0d7b4360236190d7c06c106c381b640dda070106cf838e80e10098668fa82d7d171c061d02dd218a5095406100f4b0b4e43ff148590e0a8e0e435f01b040db206ed03808367c1c74107368fa8257c16be861d0314a18400f4a91ea03d82233c8a9c2d39169e8634431aa1ff8a3b886d9436d236d90d7c0d7f0360836781c6e070a037703818a3ea0b5f45c7018740b748629453d8305c0c20060d03d2a18f109540ca602e322fb8647411c5147c8b4e431a218d50ffc0c1e1f0122ddc60a20c3e061b81e950f60863c46478323914740a664286828980c98848442c802ce82d242d39169e87fea38f0a3e45a722d3d0c6a87fe052f814c40cc00cbe0647238dd1c7486be036081b640dea06c00707041cd130cd1bf02dd22e3809700b5f66ce87b08200a29ec12ac2cf60aab0a3e45a7a18d50ffc0fff284b1466d14be0531066301980197c0ff7073f03af81dee07c003e903f5c1fdc0fc6478ba32391c6e8e3a435f01b040db206f5036003838a068847e169e87fe07ff942a8a30c0ff7073f03bdc0f8007d207eb83fb81f8c8f175ff984edd0d8206c006f7140d0a0282d3e147c8fff2897945a41f7c07e207e381f900e6a073603b901ee40f900f0e426e02f38676e319015ec24adc26ac984e027c829580d8206f40707038bc0e34609208008471451f218d5a2388a1603970397c0eda07b607bb03df81f0c0f87023f03c1d09b80bce026c14139247684f90282028180a0206be03e2a3ced1af6070502190217ca158880f46f72331d199c8668436081990199e0669038901a440d2c0d5e06b381ae819ec06b80348018112678125205ef01e450a1c05855fd90471451f22d3d0c6a858e03ba83e5c0fd40fde03c42169909b80bce07032427554f686c105cf037b82ab42d3da178511443e801f540b6a314c5ff9905a8238a28f9169e86356876143250b72060503a001fb40b68064003c6a1370179c1242091da1af81af60d9e287a0847d80c01fe106f7216950b4c86c1059381bb80908892714cd0a3e427c81410140c0ffb47a7218400b0ac146147c8b4f431aa2dbc17ae05ee02d883c5909b80bce280ea49082476871143892389984b486be06bf81b040d840a560503035ec0daa0dbf06f70381c3fa80aae42d3213050a7c055c0267095e851f22d3da170bff309dba14b80d8206c006f7142b10e4805b6082d3268851f221dc1c9e84dca059040145a7affcc276e86c10360036d81bdc50ac449b016d820b446be169e904ca02904014238a28f90ffc0fff02090209809000481039101d590eb00ebb075f21d840ec40748426e02f382484c7b608e28a3e43ff03ffc0a64052a052f014c0092a50834240012040e440756475d83af90ec4074845e7326885a7a1ff81ffe506b07df81f881f8c87e4039b01dc80f7207c8078726481335c0d9f48592cedc632006c118f902ab9130c8e0e862907fe283121ed81f2e07d003e921f540f0a8bce629907fe2827141740e7c0fd7a07f0471682ca21dc120d40b208e28635682821638163c077503c422d19179d0182a0648724a051047145a7a18d50ffc0a17072f81db41efc07c047c383c1d179c425a213d916e553342d3d0ffc503207fb839f81dee0fee078bab80d7fe6406742f202efc2dd540b0a050877a03bf01d95179ccec61cf607420727a2f398de4b80d1b3c8d9f435f01b040e200e0e280e940650f1a8bce80cf0b4f431aa2f5c0bd8301a2098c566147c87fe0331033183fe42ab943c90046177c0bc60b750dee429813b883ff03ffc15cc05701f8d04714653030dc15ec8b2f27f993fe80b488701438121af81afe0da6036881250091c121208e28635459302c9c191c8484489f071c831aa1b4123488d87059301c7864751c0031a4100108e08634478781e300f00878e42190217c13fe080f4663a1995199c866403330333c0cf80696067f033d80d704f96092902939146c0a37023c218f10888045e02c884898354a35590cc80ccf033a833d811bcce5f11bf4979101f0d3662588d3a823833ef5199e0cee4d77047043ff03ffc19f60cff068b034bc0d6406b827cb13e9008f08444022f0237d0912867642c8819980be00d4606b30265915de849e184f0634444b828d808ca0a4e446f212450cec859a0333018f11a8c0648032505758238218d1147e05100288811e10c788897023281668248c10d568ec10d0747c10d03b2410d476fc10d47db41001169ccf8042d6839dc1e8eb02e1ebd04705948a11d811dc0e7f07432395d0e548c3e04678184008c0343808db040045a7224bc0930049a077f23b3d0ed286100230030f8119e09c7493904f1823821d9109b49b0e4d8611c20c30c09e24ba8a36026890f682eacf2685a7218d10c0c0c0e031c83fe90c54909734b1047043e08239808e807904d2b1262511bc88df5e1d8d07831a231de79cd3d109e8a8ccf9e7f4f4108e14f3f451b0225d1bdc33d836373cf208008cce0342bcd38238233d81a2c50521fbe89fe80210e3a5cae21b041c1c66d2934e780634ac696210ee0e460743a393d0bcd3c661d0c0ec69e330b4e45bd82dde284c2e1c3294187423c686724673a1990199e0d6f035a9a5085a7218d10c1a0c1e093d863c9948bfada0b00c06851f30d750c088a5e20fb04004238227fc9d1a4e5c046f2237d117e045e0407a1090118e0478433caf2750cc80574069b0a9f84ff9a7a851f218d59da484dc08ff048bc9aaa315921aeafeb509f20528054b042d009b040201cae13b790d7c071003022301d17cc05f4273da32390e0c86581df1a35fc72fa8ab706d38379d69ac11c51b3c0da606f301be40e0a0558273db04e114f60b2702d03dd7a75a01e1913fe1a58433aa33b90cc80ccf06b78494809b00635675b048bc62b241d061e681c4172b806be037c81c140ab04e7b609c22dd8164c11df7bad0a3e44dbc1cf854b015b8861e89af0d9606afddd8cffcc9d340a3e426c13a90709e933c026e01e0113fecb26174e0b4f674fa16d89718416a2098102203c3227fc0b0c69ea0e20af5220410df7437e21af81afe0d9e03810b80c80cd39709ccc097b67402331d199c866a43320333c19ac0d67035c01ab272a4100515748abe441f0a7f82002237d11bc88bf0423880f85a7a16e9804100561ffc07f107f381ce80eb4077607bb81f300f9a07e625c581fd59ca609ff02c2813609c828ba734f50d074343219900cd206a906b781ada72a411c15184846592f30675433c2199019ac06a906b7835ba72a449c024a4f35e13fe4e50026c4e4187ff12e011ffc0bce03ed32d65198e8cce433521990199e0cd606b381ae00d592e729ace4df5671013514086a0ffe03ed338e09a7d2e021ffc4b804200228f90c688ffe025e028180a020f4643d7216140864085f0407a331d199c866406678359c0d704652031e21839828c1001147c8b4e431a21ff81ffc124d03ed215c49bee0789669f228180a020f4643d7216140864085f0407a331d0cca8cce433201998199e069606af01a500d7012521828a307c0c1c0c4e05dba18f10b92051a04efa138052744a49248a502a1ffc4d9c65cf03ff89b824deb03ed216149ba735ae106c157a160e0ffe26e981e258f7c47e666f1812c888a428f91ffc0d074343219900cd206a906b781ad824a40c57462b21878613607ae42800f46851f218d11ffc0a06028083d190f5ccd64631da14880a340675433c2199019ac0d6f06b706acc31e428f91ffc4db342ec849c10f1286a94503014040cc80f4643d7219d40b0d18ee147c8b4e47ff01f690b0a4d6b4503014041e8c87ae631da19d50cf08664066b01aa41ade0d6e09291367416be85c8229f0c3e7c050a3e662d232dc0a5a47f6471ba38e91c76871e435f01b040d840d8706df01c240d800e0e036f01b409b02cd8226c2816166b743ff80bb24d440f130ffe99eb0b4e47ff016149ae6856d02b881f69357e1b2c0d3e8aa380aa28c5742df0b5f87ff135b99a9407894262cc9587ff01f699a7c0ffe03c4b1ef892f122a2147c853102974c5a831a318ed0cea8cee433c21990199e0cd606b7834bc1adc1252232902939143e18f2169e86f546f721af80d82070503890181117cc05f4231505ba87ff12e781ffc4d3e973b11ea137d0ffe3bed0ffe267ba49340fb48571269d931699a2c9b3e8fed04004238211c5147c8ffe052f82958140c0501268403d190f5c8f2e428c010c810be133c4407a1c410e228cc7466721af81afe06640667836781b740dbf034b033d80d7004c52317049480908c214149d0a3e662d219788fec8e37438e238e90d7c0d7f036081b640dea0e1e07074ca98200228f91ffc0a06028083d190f5c850e028c010c810be080f4663a33390cc80ccf034b4ce287ff133d10ae332aa147c8ffe265d9311d23fc122f052b028180a020f4643d721460999a0f2e428713385199e0d2f035c17a682002333819dc0d26034a9335411be88d743140119809c88946101f0400445d822f8101ec637025a82379189e13ca169e8ffe02fb04cf18f8887104389212a00d7c06c10382837b80dfc05ba665e01f690b10613a0b0d0d4a147c8ffe052f819788fec8e37438e238e90d7c0d7f036081b640dea0e1e03600383899521be00fb5040145a7a42d020e68986664f1211917cc05ba425c8174a2ab41005169e8b9f02dd22ff914f6095602aaa2a3820a41001080284704238a2d39169e8ffe262ea2dd817cc4c69079731f798c5c04ce449d817140958095702422110828f404be4d5f810511e8c891e0683a1a110d0a8b5f4210811e10cc8066606679248d198e0cd706738203d08aa846102a6841aa4c4a52b529480d0746678199019ce0d16069781ac80d7006a998a30b4f42dd2161a3df428f91ffc4c4744d781370136e07894797210d10fec2d390c68c98f05afb309d09640a3f0288928d117ec18f2169e8ffe026c130310b600b7605f31304c0f1289fe25cda1c451afe070a260a130d897261f6a147c8b4f47ff010d87cc80586046fb0cb08fcc8f2e64a4217148f88851202300f46820032625295a94a40683a333c0cc80ce7068b034bc0d6406b824c78331c24a4080f452721128146cef961ffd2e5e1ffc4c0e25cea15c4245f12f61ffc4b9e23fd0ffe25f992fe9980ccb9d42b8c98687ff01e2513fc4bff421b01f690ae2a6321ffc498703ed215c40b0b1efa169e8ffe02dd21c150d7c071025cf0604820022d3d0c6a8ffe05ef017d80be80f2e65cf848bc971807da44ff92f00292e078948ff0791920e6a55e0f22016e9971c0c8e4382a1c191c1ec27b435f035fc0d84057e0388036bc0dcc06e20603a195829208ccf0667033b811bc88df44630f5680802841444bba12a409bc13da53160b4f47ff016e90e0a8708435f0361c0e200d860603a17e4089a4b8042002791920e6893b04af810c810be080f4663a19950cc80666034481a30135c8a3f051b02659088840e21ffc057125c607da8583b0a387ff02dd817cc060442b881f69086c05d997230b06021a49ce85a726afc89742d7e147c8a4f909704353d390a3e433092d5910bc04d807ff077d51ffc057102f292dfc08681e2608008a3e45a7a18d51ffc04dc0282047f8245e44bd02612957812be1e4402dd21c150d7c0710071381c600c088c0742190217c0be805f90407a32390cca86560226819980c62868c030ca26b923d405180f5d04004433810c4407c3ff8961a8ba702f2866d10bcc07da4382a38390f1286be0360813681b7c0df7037d12d1109fd2c62965ccb4142b6ca8a827f03ff80ac0056e0d5f86cb00a841ad442ac02a79199e053a0673833d808aa968f022103cb90bec157a09fc0b4e47ff015b8357e1ad445afa333c19ce0cf60d8ca11552d1e0cc7422103cb90cc805f60683812f91276221f133d0a3e47ff026dc93143cba112e044a23d9040042a821545108c082e101f0a3e47ff128c109f20525029002918947484bc026e1290c0fb4ca8642b685f34357e1b2c2546929cd09da04014238a28f9169c8b4f431aa3ff813f40f466550016e9171c0c462326012e016becac0256906cd536264aaf438c21c65899a1dd605fd01af81afe0c8e46bd836780dca0e3f030a819490b2a041442422147219842d390afc499f4543029d80aa28b770226811510ce48ce6433201998198e06820345025b8954c43f208008b4e47ff017d817fe0f2e64ce06c65199e066c2557a15f89470c99f42a602dec150cf36a08029b354d8981c61899a06be06bd8385c898a105208008b4e5294328e1150c0b7b3ec30705435f01c60366a857e0226811510ce48664034101a781a7c318e2548a2fdd3b64f229158e85420543096e85a722dd816be8542022682fdc93281152169e8ffe08ff048bc94ea85b005f30ef7c0c088712436081c6813ec07ae44fd03d19161e6cd61ffc4a7204fb07ae8200a3ff894b48b8e062311930097049a202603133409848604420a21c410e24884f035f01b0413f406e5038d03d1913dc89ce0c63040145a7a16e972b80705438321af81afe07100373038780c088c0764c5912e40bf20bfe42b7018887914c33004af9133420a43ff80ae211fe0917842d013ec09fa03d7247a87a343ff809fc1e260800855042a8a2a18d93c1001198e0d170949880f8200a28f9169e863547ff126a40fb4857124f1a14b80a500a5602810281c0a0807ae47a321e2509b449e8030221c410e228712435f035fc0d820d7b06dd01be40e0a0e37036a836fc0df8070a06f7127e10b600a7b24e7215f856ecc9500557210510838083602e3215790c5a061402ac22b38191c85fe22170b4f47ff016e9171c47be635822e780afc05544262814f809604650025711da88f883cba1ffc05f607972127809611daa1ffc49cd03c4a136893a1273e080284500633a1c651c6c8d7f036101c281b1c0def02e322ab992a0041c087105808f7d058024bc48fb851f22d3d1ffc04dc08ff048bc897a255e0839a16e912be0705613da1af80afc07100d2c24cf0180e8675433b233b91e5c85f9033201998199e04d90663819e41a2e0d6f067d01a28089a126d135d04d8933d17cf4677b18d50cd205d604b39a5385ef017d80be915364a402d3a0adc17cd932f0cc7466721990199e06724451058479c7114c444b019c90cc8069e069f0c638563c11c10c6887fe07ffc98489110635a39b121d5127c12fa8d6519d223fc122f4abd093e044381149112e0478428802659131e85f0432481340527422e823c4100108028a3e45a7a3ff892220f2e44db817d892680604438821c450d7c0d7f06bd81c141b7e06fc06ff01c280b748a7b24a401fd5929c0414421086961096406754677a19900cd20cc703430203d12f4893b025049138200b1f9d5bb412b0111c05c663ec82afd0c28165a169c85d524a0025ed097c85ca025a098a249f4341d7bb3248e0800893b02e32305c0c548d6743320331c101e882f11bf0a3e45a7a3ff8196e066123fb21fd51c6e8e3a42ea81af80d8207090707016e914f61491431a23ff81a0e86864332019a41ade06b6062b2315d186c0c17031e217190c1c09571e8d05c6430b0f46825912438920a25ea1a0e868543320333c1a2e1425444b828d817ee26ba169c893e0d2c219d534acb98a433202e3c112e0a3630590a3e47ff11f980fb4c8a84298826dc1e5ca1fd03faa1794919648ed59638ce7a473212c43526040046638203d110e5056169c8b4f6468a19901a2e06a905afa2dd8127e05ba44bd21c150d0a86be066781c40284a8600444b828d80bf226ba0ffc0d0706af025e912f6893f0bb50b4f431aa2f7817cc05f402dd238390d820e3a06472329835260b4e431a2331c0d520d6f05afa18f1127e0511245791a0c12f488de4342a333c08ca5096080084b10407a221c132c868a537b9a5885a7a18d51ffc486d45ef017d817cc05f40797216e90e0a8e0e435f01b040e200e3a23fb03239194c48700603a17e4089a0b4e431a3220808a486724673219900ccc06a906b781a2816be863c449f814444cb4100108e08887022206a490cc80cc7033c8345c101e84784258828d84d741001296c897b4356212c636543ff80bca14970feb0ffe242503cb908008a3e45a722d3d0ffc0ffe10fe81fd50cc205e5030221c410d7c070502dd22dd816be86a943562199019ac06720683835780cd405da04bda12f9282a84b1020b080f829544c182631204c907ec7f6471ba38e90d7c06c10388038382098180a169c8b4f460321c410e228712435f035fc0d820d7b06cf036e80df20dfa0382838dc1b7e06fc06f7016e920980b76053d82d7d0d52866403390100508e28a3e431aa1314282a844202672157977d80515028a0156108288c8e424222cee20fc2d390bf24809449d91f789018a21f900947c423e50413030242d39169ec80302dd22dd88fe82d7e1ffc0705470721af80d820710071d11fd826788ba702f2812f98f181fd6147cc7090c6b06a94355235590d58866403330333c19ac06720346033d80d10066a4d0b0429155d0a3e47ff11f081e5c89b702fb11f0112771f5a147c86354296832fc0cbd1f3e147c85140447899e8d5f82d39169e8b5f45bb0887c8f9416ea191c8e37471da1af80d8465960e0a8e0e435f01b041b7c0dbb32bf07104cb1871185a731d1c8e6c46b2097d0b4f47ff02e388f068ba705dd02eec0b9807f543ed30cb0147c8ffe0797226dc0bec0a3e431ab1e61196e052d065f81978191c8e37471da1af80d840dbe036f013140998893b025f21a19348c8669035b199c860321c410e2286be06bf836e81b7e04c523c6012f91276225409990d074343269190cc80669032e01aa41ade06b679af0a3e431aa3ff88d66475663bb03cb9136e05f6235821809197e065e426d04004d2c219d519dcc68343320333c09620cc70673850952416203e0800897a4683a1a150cc80ccf0663819b41a2e0ce70a12a28d8112e0452422a226b9110e05610407a231c21343ff80fb4c712079731be0147c8b4e47ff11ccc8e688531029710cb00feac745449f86afc5afc3ff88e6c04be44bd24e6d12be04b0028701eb91e8c8c460d9aa2e990e3086be1c2f0d074be58685a360c679851f22d3d0c6a8ffe02e811c1c0fea86612338214b818cc8718438d21af80d820e370389018010be80c8e465311bc408008b4e637ea24fc127c0b5f4356233580cd4080f4258c6d3851f218d5136e05f6030121c410d7c0e37233ca32fc0cbc323a0c6885d90a56a693c199e06b809290315918ae8c3721770634425f26b012736c62d1aad0a3e47ff11b09136e0f2e53b511b26370c2d390c688d074342219900ccc06a906b781ab416be9ac0031e224fc14ec061105ef85c0846fa23790800847045a7222fc08bc1663023c22d7d358008c7049f85aec25f425ed12f49ac04354a1ab10cc80cd60339019a8a06c4910407c19e519ec866406678341c1aac1ac0296d4655451f218d51ffc0661065f819780fea8c8e471ba1af80e20060242fb10cb0797417e6358c6afcd6049a09347c2d391ffc0c07438821af81af60e1702c011a347d8c07f54d2c219d50cec8cee4677b1a0d0cc806660667819a412be0cc7033c81aa419ae0d460354034bc0d0c0ba645afafd30188c3f620f5d0401454781051082a1a584200219d58d0686640663a64485a7219d519de8664033481aa40d0c0b5f44bda2dec4bd43ff8152c46552330919c226846afc0adc044d12a39ad4851f23ff88c8e0ffe1a73a17d00c088712436081c6818cc8c4603d7318d415fc78021ffc04f904ff013e809f807f543d723d1969ce9b3542fa112ac38d519090be829ca0c09065c030e0c5687ff024ec093c04cc1e5d0a3e4286829580a58ca4a358025ee140e050207a321eb98c6a5f3e0c6a8ffe14e5a2fe8191c8e3755d2a9b7846fa2379117608be02320119881c419d519de8664033481aa40d0c1ac0800505f628270ccf028881ae031e418d50dea8dee435f01b041c6e07122363057e058703b1909fc3ec508d9057e34b1439f0f8b46120603a1c410e2486be0360835ec1b6c10731a038f6f820022d39169e85f905fd82e780b9c044d22f003dbd0adc1abf05afb17e50db286be0372813d40f52c5f7428c01290791484b50d8b880f8260224ec08008470431a26c9808a886724673219900ccc0cc7033c81a781a7c0cd703450c638158e856445430203d110e053c22a9041a82281171420e684c24260313341af686c0435f01b041b1e0d96036a037180dda0df7071381c600df4044804af247790ab045c7063310d582d102a9c55dc11400db286be06bd81b100d9206cd0372842d0113e04f522d1457285a7a114010bc043507b7b15c909720a8f026121b651b6c86be036081b100d9206cd037281c48180e8bfb02e70227c09ea046a085d04004238211408ae48421025c82a3c098486d946db21af80d8206c4036481b341c0c071205a32301d0afc0b0e02fc82fec0fe0889f04ff810c8089a042e4407a231808d48cc74332a333909da066403330333c0cea0d060346033d808da896e022f04b984d741005169ec561026121b651b6c86dc435f01b041b0e0d7b038901be008288c07429f02e782aac1005169e8b9f02e90301d0e208712435f01b041af60dee020a214f82aad0e7c3f841af8362c265911740511023c22cd831e41005147c8ffe141c848bc4abc44cc2271228bc0a5444f2026021309899a093b042f0105108424509229a914a51d5c07e647e7c30f820022d391ffc049803bb23b7d0eccae84026c8301d0bf2056e79150ffe229203a9c0fb48fb6861f0400423823ff88a1888ae045781d690e92ae84026c8301d0bf2056e02268f22908a886724673a1990199e06820677025b913ec235e1ffc44ff627e0f778200211c10878087b03942136423c684c946732199834543ff889f807cc89ef0b4e431a30c3d0bd205ea49230ffe03f883f9c1e5c84d989a50b4f47ff02e7c180e84d8174201fc41fce073a03ad01dd81eee07cc03f301f69086b1346147c8ffe05332c5640fe20fe7039d01d680eec0f7703e601f981e5c87da426c810d41ffc44cf0f4e07f59a73a15f93b64434c200c18d50dda8dde435f01b081c6e0e2623630401425c82e990852130a72b83bdf026c112b625e442d16ea43ff837c21f6a160eaa3a169e863545f3017d00b748c8e4382a1965dd6c19900cd20d6f035b1a5084ff82c1a255451ec3024100508e28a3e45a7a18d51ffc4455423c81470124e0926051d81eb9191c8c3e02fa018110e208711438921af81afe06c106bd836e80df20dfa038281b201b7e06fc0385038fc1bdc04c502dd229ec88ccc470623d82ae90abc8ad6432702a380b8c841e08290b4f47ff02b3c0aaa90b403c4a525c1e5c84ce426622ada00cc10051ffc441f02b62105159f407894a4b83cb9095813320802863547ff011400ab00aba42af211340c9c044202e3210780890895707a3218407bfe114a08e28a3e45a7a18d5883a0c07438821c450e2486be06bf81b041af60d9e06d7036e80df20dfa06ff81c140da20dbf037e037b8090885ba45f3029ec8850865a051d013148860c41f02ac02ae90918157a08028ffe020a225dc088c10730267089543c4c10050c6a8c8e459f016541574b8c202ac21051216e0a8e0aab047145a7a18d50cb20c8e42fa018110e208712435f01b041b3c06f90382837b8090885ba42ca829ec827085584567816202aa411c1147c8b4f431a218d5873e88ef028302838141e0508028481db01ece07b403dd03dec0f820c6e18ac90c3d709e8a962127815f81e0c84d804ff8f9304e9007a8479d30f3486aa395c21eca293c80382df30647216e90be80604600c26598388c11c5147c863561e50299972faa5cc051301680191c84844ccf3be385a7a2e380b60fe6a147c863561aa8e57014ccbebb12e601e41191c94ad459d0333c1a2c068d035910ee10bf2044d09ad0b4f43ff03ffc180eb921438821c450c3406be06bf81c140e1405ba45bb02f9814f605f00264224ec127c05c654610305c252415f00c550400423822d390c6887fe07ff03ffc86ba8b5e030303038181e0638077d83e180fa807ee03fc016a80c6c430f5c27a2a58849e057e03c62136013fe1a58433aa19d919dc8cef433c219900ccc0ccf033483358198e067906878345c0d14069a06a301aa00d620ce70343035b87e580aee42f8018a515de85924292029e9121e041902292265812f484c404d32468a189a2a5886b08f9e03f420c7a19c21ed41eec831e169e86ed55350dde861f070a0f004100586848be60255018110e22871246bf81b041b2e416b46db01189106e261a169e85ba4382a1af81b2c0dc60713830bc21aa84a909d304d802c30feb50b1407ca3d39080f44638478822f08df8200a25bc0984884f13df05d90a52052b5199e0ce7068b01a341a5e06b80929011c10c6895f0062b2315d24ba8a3f051b028dc08f090f6431e2111009a069ee0b8a16ea861a07d907db83dbc7f5a857e709f0470431a30be50b140b16058b816300ee80f7603e483e580fd008e7023a8e13d849e057e0787a136009fcfffa09b10bde0950133208028b4f44ff90b8d126c076d076f01dd40ef4384f42bf0696119dcbec50667846bd1b6c86c10a4801c49b51c1005169ec2a04533829bc0a7207b607cb81f40102e38bb1c27a15f834b08675433b233b90cf0866403330333c19ac0d1e0354835bc0d240d7606b7049488586133c0a480f26851f22d390c688635422801c410e2286be06bf836781c6e06c8037e0b80c191c8ca6031e2183418ae862942e4030f816be89bb07ab22dec16ee2ea357b4014341e7c864c4289028980b20485e8416c29b43da81f281f3d093e08028471431ab09610a140a16050b83df818fe427f42bf0696119dc8ccf20aaa1c410e24c149435f01b0414f60d7b06db037b82168107342aaab3dc4c3509680c088c0745f342748382a1c210d7c0d87036c81bd41b0c847e08008b4f42c290555199e0cce06770237d11bc845c0230022fc118c0f3b4407b05ad08cc0d7f03d4a1b680dcc06f6027b2847d0b9c124f1b0d0710602f07128238a18d58490424f42c702c7884a04060168d057e82a7315909178791923fc107349f0825f993cc28f9169e863545eb817b80c8a0b67098c305940e20871143892389980b286be06bf81b040d84057e06bd836781b7e0db606ef042d034b08986433aa19d919dc893b033201998199e067906b781a481a5e12522109228bc149e0a4e610d852403cc411c108e2894e02672223c0f488484450f0247823c428f914cc850d0a4801e61129c32280f490b4f60cf9073883f4420020f8a2d9c26308f16602ca15f9f63411c50c6a858e058f01e218324169208e28635428502858142e0c7f097f23c1d0afd061a0c6ab84f42bf0fb1834b086754677219e10cc80ccf066b035bc1adc125220e821c410e2286be06bf81c141c6e0e3f200aa2dd817cc3dd64653030dc191c862952e602c98182e194a267814900f010400451f22d39169e8635429a814d80f6a07ca07cf0e13d0afc3df960d4a1c410e228e26435f035fc0d8406f90382838dc0df80e3f06ef0381c802a85b005f3029ec80300c8e600e1007c14cc90954e450a3e499e018110f248be602fa100555be68a4f05132720851f214a80a58415f20b29055d82b20471431ab06350b1c0b1e05a32381d0d840e26099e0525c3cb411c50c6ab84f450b831fc0b0b061a106c1052080084705f628237d11bc845c045f8117808c008c6079db05ad1afe06e6038884cf00f2294a40b31811e125240464046381ea5101e84f6430d113885a7a371c0e2804e8427521710617c18d50c8a0646098c2b80d333c1c420afc415b47cf0fb1878b5055d7d8c87b503e53159878381e218acc4cf029201e4608e28635458f8696119dc8ccf209c10524267814900f2d040145a7a1c410e2486be0360835ec0e0a0db6085a016e920e6898645c7012e0097211c67c370be6053d9200851f22d3d0c6a87fe02dc016e40c12060a0643819100e84076203e101fb40b680ff747ddb00f882268a5e1701a36790d7c0710038c04cf00c088631079b23fed13fe41146033a15f99ac500983c6c100508e2c09f427c903dc1ff68b0e031821c610e348e36435f01b040d840d9e06f3038180e240def02d2a16990c088b27055b81211155c855442ce16cf8200211c1147cc0af02c2903940f1abec5046fa2379117e045e023003d390a0007b2423201198815c28f909780a06028083d398184133c030223cd917bc050e02c2811800c2008df433aa19d919dc8cef433c219900ccc0ccf0334833580cf20d1e06b781a481aec0d2f0358035b824a42fe5149d07104389238990d7c06c10361035ec1bdc0e07085a01699155c8590029d0161408c00610046fa9be02bc428f90afc1a58433aa19e17d8a0664066b01e351ade0d6e05030140424a40f4e57fd07b28200a2d3980ee857e058703fed13fe1a58433aa33b90cf0bec503320333c19ac078d46b7835b824a41490079b24cf10e208712435f01b041af60db6085a041cd130c894e04a783d390828861004b7818a518ae85c87c37047160273016426782b0303c6b01800b4a85a645939019c090889272027a1bb580bc1bba1b3c8d9f435f01b040db206f50360211f8380a38190d7c06c106bd836d81bdc847e08e28710471321af80d840d9e06ef0381c809ec0400b4b4028147d0471451f23fed5580131c4880a1c610e3486be0360836780ddc0e06053321699124e4c3608e28a3e4298014b809b809b703c6a3cd909fc21fd07fda2c380c628718438d21af80d820d9e070301699164e160109090a664286ab5282fb0525c79b414c18acc7919098493e164f30b8e7cb905a0059b8156055d428f90c6a865a767905c40ca50a3e451382c988d442d3d0b748b8e7e8905f427490a7b0b750470431a22c58162e058c073703f3c0fd808e7023abffe820022d3908320b7f248f0b4e466381aa47e9a2d7e169cbfd5460f0fea416be92921ff1a19900d48ffbe709e904c4707240fd0d820d9f5c070b4e430e815f1119c0af6480322e58117e097b446fa1a190cd233be08008b4e433a8341c11be897b445f81728172c04b40407a19950ccc06a515ed0fff1fe422ebc252485d90354a19900cea069903510237d0aea88bf14f53fba1fd6012f91a0e86844343219900ccc066906a3033bc15dc88de445fa8c385a72fec90cc806a4030e82bd97e8e8b9677cd0b4e46838359c12f685ca7e8f3da6709f0b4e5fd282d7d0d52a8c24332022fc862c2d3916fe04a202baa1a891a8c86640333040190cec08ce11bd0b4e5f420fd100fac078e47fd069610cea86764677233bd0cc806660667819a4198e067903548335c1a8c06a8069781a1816bebf4c0d5421001169c863447ff03ffc16f60b7a04bd212c47ee0880f445f810690af08886032505928200211c10c688ffe07ff812c4101e88bf020d215e1121e047842c9228d9fa74100108e08b4e431a23ff81ffe3f4d45bd82de812f489660407a22fc083485784487811e10b24851903250325c5274fd2820042d390b789f1212f684be44b31aa18314a18a9251e4a4a08e08b4e431a23ff81ffe3f2845af01818181e05aa031b069610cec8cee43330333c0d340d4603540339c7e580aee42c92243ca0ac3ff81ffe045e045fa698820022d397dac8534029a829b8100c08071efcafc190cea8cee43320333c0d483f1503d52233c187c2bea147c85000a4801e490bec133c428901c410e228e2656f981af81afe06c216ffbeb98238228f90c689e00046f2237d0f5488c60232811780a001006423c219900cf48cf7434b01a881a9e0d670333033580d7806b909290fba90c1a14cb0c790a3e45a7a18d11ffc0fff0314a15d50c34059246478325c149c8a2f147b0ba8c14cc8c074376a2e7c0d7c44fe7d6a0b4e4d2c219d50cf08664066b01aa41ade0d6e05afa49487c048c3e03c124a49850469610cea867853142199019ac06a906b7835b82524125261410a3e42801a2d86dd036fc1bbc04c57d170471451f22d390c6886354d2c219d519dc86785f3201990199e0cd60354835bc29200d6e05afa49480f00be02499e21868186e07104388a18f10d7c0d7f0647836780df20e37039001bf0191c8a3a08ea2e8bc0b400b3a02ac3cfa8238a28f90a0005120533213390a38efaa08e08b4e431a23ff81ffe0f6703e08239808e80c6e078321f117cc808de446fa2338117e28c2080322d7d25240664060f0341c0d440d4f06b3818a9097c859202bc82dfc2bac19d519de866403348331c0d52068609491aa88238228f90c6891fe085a0957909f20a0602808f7d47bf23e494507814200f5087c44f002233c187cf11e169cbe241f0d83d3d5f9c8f664230019d50cec8cee433201998199e067906878345c0d520d6f03490339c1a5e0b5f461301460089a3e29429201391127609470260a257c87e418d128480a4e42620287cd8d42d390c688606030401e997bbe9a584230028fd3a2c2d390c689a58433aa19d90cf086640333033581a3c06a906b781a481adc0b5f49290f809187c0c3704dd81e710c78861002300287c4e342d3918ac85bc0c5306724673a1990199e0d6f035ab432820022d390a680a6e795b0470431a22c580b180fdf43d6a1e853c008460030828d299ac0f7a10a303d9a66b02fce47b3211340cea90f24467819900b3268da169c86344607018200f62bc4834b1125243320d6f969a848485a7218d11e1e078c03c721e101e0c1a58433aa19e10cc80cd60354835bc1adc2cfd16bf047145a7a17d0164c0604438821c450e248e26435f035fc0d8206c206bd836780df20705037e037b81c0e05ba42d2229ec157e8aba5729015610aaa859c085a01211111e1e02169eb91f1cba8f2e10b6a05b605c7016c05072122f1e5d0f33c79f2073407b701f601f743159026c028f97a8e07865ec2a2fe8180e8712436081bf80b128504174221434149ea12208008b4f431aa32391c6e871c4f2201af81afe06d4037681c400e3006e603760301d267805ce0793a11347ab007de44ff85241199e0cce06770237911be88c61eb10f590727a3d5e147c850113df04004200a28f90a5004c242602107008288421045f880f8200a28f90a0804c24260218c50838095e44e70273c08288a664427827b81eae851e52af9e008238a18d57a620c8e471ba1c710e3c86be06bf8361c0e020710038001b4026780f27427f011342b90891e024222cfc84ac11c5147c8634431aa329817f40c07438821c450e248e26435f035fc0d8206c206cf01be40da206f1037e01bf81c0e0558163301f790c4204fe0d2c219d519dc86640667835bc19ce063c42268114908843cf50200a11c5147cb92142d002ce8157c8abb4242217d814fe883f0793a12390a220a5650913cd609093cf443e0815b809b094ae0cb4f35209b03cef43f6252c82268ee1822a42d390ffc276c42d5015b879ca17cd0d9c2696109fce86e13fe17cd046f2237d080084705de2a22fc123e08c70d2c880f8407a221c117e106a6140315a0bec088f157d0a3b2171097b425f212c4127c203e08e28a3e431aaa4d817f60c07438821c491c4c86be036081b081b3c0e37037f0381c191c8b37084a81211147692920800bcb5169d040045a72f29d0a680535053703d9c0f92080603e321361e55c1f594df81e7a08e08fff4f7106754bcf8afa8200a2d3d78d48a6f029c839980f680f9603ea0f24c7c7419e519ec8cf743320333c19ac0d6706ab01ae424e061e6169c856e1e44a14940a401b3853b622e3c0b92044d42bd3c8542fb03c9909b27ff208e28604438821c450d7c0d7f06cf01bf01574855e42c802c9c08840484448f011c134b08675433b25f350cc806660523819e419f40478422f0489823822d3d0c6886355e102283c0a100509072f01db00f8208e6023a03db972b831591def8323958cc07c45e180f0d80c088710435f01c140b748b761e22aecfd0c34062203d427801119e0675483604f082b70f0e01e0c84da02268e6f008a888de446fa19c9119c08bf03321006851f21411d0c42d3d0bec0be603c8216e909b2f0a209f2052504fb01ea10c443b3f1e123b5982fcbc228382a1af80e200c0742fc815b8089a215d09ad0401451f22d3d0c6abb7a1df704824191c8e37438e2e5710d7c0d7f049b824e80ee80efb03b823bfd0d8a071003730469d0c08933c026d027f80bb20bde076725290295a8ccf0af80339c1a2c068d069781ae024a40c56430d04975145e0a3f028c04c000ed48768428004f59df5a17f9dd6412b0266ceeaddf4c223c2424ef700ee03bdf0b131a540d6d14ad466790f6831aa1c040e2012b80b490b4f46fdab2dc37f415b877b08efb10638eff9de8a1d041d0e84d80d5f89db124e0aa3a169eb159026c06afc36583bba4be68696109f23a1845f3043802dd4100108e088bf022f011e10cf28cf643320333c0ce40cce28170b4e5dd9a16b01ff4878c44ff017653c6ceec473041e3a24e02a8e02a8a9e0d27044b88603c4878603c11c1147c8634458b816300b1a073803ba01fb00fb08fdf58ac815b813fe044d1dc301151114c84d9026d011080f2a8f0f42fb04cf1743087104388a28180d7c0d7f03d0a1be40df826fc42ac014e82af42d390ce48ce743320333c1a7c06a9034e02b1924e0055142a1113a8238228f90c68863543130ec99162e058c02c681ce00ee807d858ac8e570191cbb390787a136809fc3b3b1d9f815b80a823b291daca281c0a0407a143d6a5f3d119e06754bcf8af78238a28f9169e8c07438821c450e2486be06bf81b041b3c06f9038281bf00e34055802dd218c517cc0b8702af22ae9091805a00242228edc90c28f9166e3a2f451db97d830d0188945cc28f90a08056005a7ae8610adc054102fb02f980f2a85ba426c81c150d7c07100603a17e40ac49b161a7d0a3e45a7a18d574ac0770039a03ee872b8122f18ac83239194c3a881d7a81e190a0811fe1d0c22f780bec0be60793a16e909b2070543832b7cd0d7c0d7f02868293c0e020710071381c601b5e06e60603a19580cb006315cbea1691182e0619448f01640139e04e673430400451f218d109b404fe0d2c219d50cec8cee4677a19900ccc0ccf03348331c0cf20d0f068b834781a4e06a906b781a481a8c0ce70343018f1758e0c075d5fa1c410a500a07062f01af872428f3f437c8168008c00612050f813910ab010aa42503028831aa17e40cb0397d4226891a1123c10f609890471451f22d39169e8c07438821c450e248e26435f035fc0d8206c206cf01be40e0a06fc038501c681c0e055802dd22dd817cc0b5f5d4f018c5170e055e455d212300b4013e209090470431aa1868195c062c03110e5f50b488f57448f01640119e0967023c225e909e2845e049d826e90b8c8612029d05788238a28f9169c8b4f42ff02cdc180eb97d438821c451c4c8479051d81af81afe06c21d17a37981bf407050385037781c0e0c5e031601888212285ba42d2229991eae855905bb02f980b8c89f60f00224ec411e06754677a1e190cc80669026d01aa40d0c0b5f44bd2172425f428f90c6aba2d427c8281c0a083a4a06472e5711df60765426d39b1831a232987460078c03c0a15b808c0397f42a08237d09b20a47033aa19d919de86640333019a41ade06810349034e80c78854e4309029d9cf941368ffe417f8166ee486169cba0b43a083bec0b5405ac18ac815800adc3a22426d245583ff01e31743085f603cd2136436708bb646af25f2c6afc2d3d0c0887104388a1af81afe06f9038281b200df80e3f02ac0e7c02dd418d573640c07438821c450e248e26435f035fc0d8206c206cf01be40e0a0e37039001b200df8070a071f81b181b6c0dde064721361cf5429dc094a1392169eae844ed82b1e10b8a0b2715750471451f22d3d736605ba45bb02f98739e17cd0f00015803ac8853a1af70b80c0ab00aba45938168009088a3b065b229990c58062202e32b1e03c141001169c84fe0d2c219d519de866403348331c0d520686069d06b0016be84be44bda2a1c09681ac4153f0b4e433aa33bd0cc80669035481a183580149116bf3982234f05f9734f04fe0d2c219d519de866403348331c0d5206860d601aa8826c02d394ed8856e02268e588d9c4100508e0863444c32130108500977420a213d9082a08c61cc2a14987314046c422f011e10cf28cf74332033580d7406b936510400433aa43c90cc8044a32d310e948832112887946afc4ed89ac0551d078144fd1ffc8238a2d3d219a2dff02dd2121117cc1320212b04014238a2d3908240826047f83a780ea4075803b081d517252395542fc815b8089a04d80d9c29db108a897cd02e4869610ce48520305b0b4f471ba38e90d7c06c1038803839533428f9169e86354603a1c410e228712471321af81afe06c1036101be40e0a0e37037e01bf81bbc05ba464722f98726a85281c9d8589845f81198407c28f918bc05041c90a1d2109b4b1f67258392e5c92a13600b1286221c95074c851f2e1a0533428f91474e4a22f9a7802171ce48a0e989e00426c17cd851f214a80b42e48609b09db2180e92e22217040145a7a18d518f405f405930dfd824120604438821c450e248e26435f035fc0d8206c206bd836781b740dd7037c81c141c2e06c8036881b541b7e0dc7037881bf01c7e06c6037f037781c0e38bb1c5ba16d8171c05b01c78ab80d08140a7f1a95aea7851f2169171d68a5603292317c2c4c100508e28a3e5c68a1028081a047a047d0e3810a1a0a4f543d0a3e42280194914cc8a7f055fa112171aa0589430a812b8cafc1140087204c2425c051e8200a11c5147ca5cc032922999124e04845c610105114fe2ea742ac215a020dce2fa08028446055fa20fc24741520174c84ba0a3d040145a7a29bc0a72ba9e169eb8b143a903b785c06386e0b750b4f5c55a3a780ed82e031c3785ba8200a11c5169e84501c3a224d80938093a074701dd01df6081605b301dc1234eae03026d016914b98065242660305c14fe0ece5753a2afd0ab0844842ce01228710c84f9062f83bfd0bb214954af81a39851f2299909d0051e43b4213b409f8049e0287049e4358014b64683a1a110cc80666068f01a48939c2d3d0b74b86f5701a1d85c33ce1b44b98e1a6147cb86a452b38699c34041ac3294c8bc51f41005147c8b4f4228014b014bc2e03432921d600814040d03aa2305c185c05c4030a010e41d2c8ec744c3027e80e9097cf42ec987f8200a11c5147c8b4f431aa11406b1837ee463d0323c0be80b260e91a1811092a04960295014b014bc07104388a1c491c4c86be06bf81b040d840d9e06dd01b940df20dff038281b200daa0dbf037881bf01c7e06c606f70381c0ca48b465bfb0121108240826045b022dc1d3c075803b081028081a0748421c013f86ff207545c05016e9185c0614074b23b1d160e17cf42ec9a7385a7a16c00b0437ff0763a176434e61e0003a6213d10ba213da08a006150257029fc157e995f089137f442ab2151859fc10055e7c11c60802847145a7a1211691804120b750a3e5b77a13e414bc0528052b04d590d8206c6036b037380de80dee038a81c686edcb79e1be3213686f9437d51adaa3b780ee80efb6f670b4f42db0df306f9e873803a0b7c29bdb21d600ec2de5a0e6407526f6d0e5e074f01db06f6cacf20e900e4f03b28ded953f41005169e8450026d0decd0b6c05b01bdba1024081837876d173796115ca40806f34181208028b4f431aad6d50e4c0e8e020702d9845729020030224cf0288c8ece4380a1af81c6e0c8e432b087f46ee03bfe08028b4f4537814e02aa42d3d0c6a8b9e05fd368f8200a11c5169e84500413022d8116e040a02068d6710b60378403a5287f41d8eb770421c017402ab418d526788710471321af80d840e370703832390b4a8cae1bb803b1d15fe0450021c0696163e42628427c3656851f2281db7a428f96ebe3758474f01d480eb0076103a421d5109b41e9c0be683b1d140e17cf1d2d0e5e039901ce00e820e4f439a2dbc099748ae5204005f9030224cf017cc37251ba681f181edc07d86e250470431a2dd01162e058d03e483c3d09b4056e0226815911a7eb7290d41040045a72dcd50a6a053603c2215b809b4044d0828a692069f411c10c68b7124507814241e0c84da02b70113409ac868c4346a1998199e06aa0d601ad485a7218d10c6a8c0e060783bec0fa80fba553f215b817f40c8e4226838dd0d7c070102d2a2cbc15fc8fda147cb6f31b8381dc01e4e8786553f213644bea07de4503b6f69b7e0dbfc54fc8b8e026c0dc0037c21e3a15fc9d9a0eca8ece5aea8eff851f2281c6dec2a7e43b2adbc076742d3d0b9c06190c61078547c723c9909b4ae9608028b4f5b6d2299c14de0538073303a980f680f9603ea01e15676e04da02aa03e396dbab3c45c071020099e0ae9479341005169eb6a2449b824e80e4c0e8e03b603b780ee80efb040b010380b6c076559db813686d7207705b618408026782ba51d9d06355701a36790da086be06c381c78191cb0fa0f4e0eff831aa1140152c36a55701a36790da086be06c381b140e020710038f010e0180e8604464722ab9156e0658168d102015d104cf076742d3d0c6ab2a21b10a2e3869ce36555b398d9f826ac86c1036b037b86d1622b9481002e7817f4060442aa23239156e18b01c6f04014238a21f808800441072f01cc80e70074102048393d1d0eb67429830a3e42960c5651cbc0732039c01d041c9e8e874997213690fec100508e28a3e445b022dc1d3c075203ac01d840814040d03a423b1d13fc3663429534dd85a7a114026ac86c106e7037b80870058502ab2c7c834b085d01a74a628861f074c831aad8bc191c8e37435f01bb40e020710099e013606c703641474f01d480eb0076103a423b1d0ea8aa950e950471451f2d8c0262885a54493829994844050d47910e5e039901ce00e820e4f4743a1cd1552a1ca66b76c566147c8bfa0603ad7506c52852c6bbd13b54810239780e64073803a081cd115fcca62169c8b4f431aad6d46b9886c1070701c680b748b7605f3018110e208711471321af81afe06c2071b81bf01bbc0e0706472d7a96bc28c67463321888170e35ee18aca3a780ea4075803b081d210ea8874c426d013f80b081a58433aa33bd0cc80669035481a1816be9ac004b3897b8200a11c510fc04410abd0a3e431aa16950cb40a6642868b0fd0e64075220410a3e42960d75062b28e5e039901ce00e820e4f4743a4cb90e6884da552b0e9e03a901d600ec207484763a1d5109b47a72169e8d9f038904d590c088be6026c016e96acc35bb1701a3a780ea4075803b083b1d3d381d521cbc0732039c01d041d0e9e9c0e69040145a7a18d508a0359c43608367c1c0c0712071d04d59180e860446472196017cc0b4642dd22adc0e0a86be037a81551155c84296b1f040145a7a11400de80dee07070b7fc0b748a7b15bb22ab908523527421c210240814b80e08028471425e0d14508240826022d022d8116e08ff074f01d480eb0076102050103408f408fa091782d3d691007545a690d4546a4c35605ab3016e917cc0604438821c490d7c06c106f3037b856ec85600a9506354382a38390d7c06c1187d2216851f22d3d0c6ab54202dd21c150e0c8e0e435f035fc0d8206d406e301c401c4e0daf0373038e826ac8c07499e030bc191c852a02960195809d404f604af025dc260428f908a00be6030221c410e228712435f035fc0d820de6037c81b201b8e070a038a037b856ecb52742960d4a8089014b142b005589813a12a009d0186268b2152a147c8b4f452f01410140c13564360837b81c1c0e16038a816e90c300be6053d8171912fe2aba147c8b4f45c7016c06a0c84f9028201404140c0ec743a623a590b0a1a5843083439851f2d39c1d8e89ff1a6ea293c0a541356436081b901b9c071506178161434b084ea033aa19e11d2c8664066b018400d520d6f06b704948644e0629430d030f813dc1d320c6ab4df0647238dd1c7486be036081c409e0c2fe80c42d1ca0c6ab4d5064722fe8180e8710435f01b9518a41c711afe06e646290a3e45a7a18d518f40c8f02fa02c983a4686044295014b014bc07104388a1c491c4c86be06bf81b040d8406e5037c837fc0e0a06d5037e038fc1bdc071a070381949168c8c171a46016e9171c0b3f45a722d3d0ffc0fff02a3015510b0020a2029d03b1d0c2a0c66474b2174413f404c04d2c224ec12bc8675433b233bd098c06640333019a40d5206ad035881ac016be85f102ee05c085a7a2e1c56ecae5015750a961a428831c763c28f9169e863542280141068e032a2021c826190984a1240f220323961f486be0382816e917f405d10603a56fc633428f9169e845002fa02c983a468604429601c410e228712435f035fc0d820705071f81b180e340652421c831990c281b1d09850b4f431aa4d590d820e0e02dd22f9846261812147cb3f9427c829780a080501050304ab03a461356436081b001bdc3431472f01ce00e820e874396239590b0a061002300237d187c0675433c2199019ac0d6f06b704948314c8ae5204005f9099e0d01808008b4e5a0e8a9f9682c984e029a814d80f8c84d802b70113408a88ac74aa2067283b601dd01df60ece477fa1da909b2cb660c6aaa7e45fd0613809b00c8e471ba4c510d7c091e038081695165e200e500c87d882c1276c8200a2d3d14ce0a6f029c01ed01f2c07d407d723c990aa804d90f4e0f8e8200a2d3d676233ac4533829bc0a700539073301ed01f2c07d4040b820780b6405b517538c640676e055407c7228f90c6a845019e20b80c26aca2b9481001b04267806c6036b01c681e4c8439026c8261909849abf0f4e0257956448fae432c0319d191c89cf071ba4c510d7c111303768a66831aa36790da086be06c381c400e3c133c064723c9961f404d90f4e0fae837aa37b90d7c06c106cf0b80c9ab41005169e893603930c6408d7c100508e28a3e45a7a18d5245e11fe199b8748c26acb2a2036081b300dc206e406e7037b81c1c0715038d0cde445729020153f26138209e92430ce682fe80b9c133c026121301191c84d8020e038dd26288414435f02478109e06ed038081695165e092705332908813de234c401d04014238a2d3d10fc04400220839780e64073803a081024081808f6106da4b4d0c4c09ff023101614667e05ba461782e38653007345962a136066ae04c0449d883650a1a132e59639490851f22d3d0c6a897e05cf875843c8804b80603a4274191c89be0388a38990b4a89d606bf81b080cb40dbf03750377814cc84cd145d04500a5881cd1087232c444c321364411e4cba08028471451f22d3d0c6a8495024b014a80a5831594997221f808820e5e039901ce00e82040902060131809b211d919510cb100e6894b11985016e90e0a8706470721af81afe06c1037a81c040e200de7071d0301d0c088c8e42ff0196028882d1a169e8635596a8130165d40c0745fd01738191c8e37438e238e90d7c0d7f0360836580da80dc6071381b980dc213c104af23a1d13fe1490486aa333c0b0a09be4677065a04f7c18d50e208712435f01b040d9a06e5071b81c68191c8469089581cb113ec32d90743a188463345241160c0ccf06771e0085a7a12e0173e05d103962301d13ec0712436081c6818cc0e874a4822c1834b08ccf19dd31f209850b4f422802a580872098642612cadd173e05d10603a7a700e2493e61d0f0b4f595621c410e2286be06bf81c140df805ba45f3017142af42d3d0c6a860445f3016e93c880705464721af861f4a4de169e86354362a1b190d7c06c10382838dc0e241227191d0a3e45c70838909b20a4709972293d53241001169c885e19342299c0a680535053701cc80ea40ede09178c5646504313864f5057e13fd247f864ec0986426124f8464f204350f8d0a3e45a7abc9831ac28f90a080501050301f590f54879e430801180187c08cf0577a2be92f3e1a8a08028471451f2c6f108240826022d022dc1d3c075803b081028245e321442bf0c9410978324f427c81410140c0ec7474b210d5829410d03a4426190984893b0200228f9169e843502190217c0ea8880f45870331d199c866a4763a1990199e0cd604ff81a441ace06b8035604948644e322d02dd21c150d7c0710191021434149eb3d6095404a8074b21d290a1c061041910b4e45c7012e016be874c460f030f8314c2d3d0c08933c05f3017d00b74b0f30382a25790d7c0dc6071390ac851f22d3d0c6ab1ed4296029780868043503a421d51130c84c258f90c7e00c08933c05f3017d00b749e441879832390e0a895e435f037181c4e30fa21590710438921af80d82070506f7208885a7a1748173e055656e80c078200228f9169c8b4f431a218d53a4613564360837b81c1c0434021a810c810be074843aa2203d2476855645572331d199c866a435f029ec0cc80ccf066b038dc0b748675035c01ab0191c8b8e02e90329816be84c2431e213e40a0805010503016000c222fce58288e968200a11c5612c3194427c8c68908200411043f01104245e0b4f421a010d413fe09f604fd0393d0e688e87439623959098494b10d9aa12e10294c6406326319e58c93159915ca10d4086831995865076585a7aa9f962700b9f0261078682c0318a821ab14c9865010d03b2c1b655ea44ab208e0863447ff81634557c10d462983185472f01ce18c14c6050ed80774021a3140823822d390c6a922f18ac0c5643a4622b948100a9f962700604499e02e3817f40f6e07dd01f600f0c8f2745ef01360191c940a498a2331d199c866a448f01990199e0cd60344833d80d58047845afa14400888093f132d313a147d0470451f218d1097830b818a022838141e050907b72bd6d14bcc4e208028b4f4537839981f1c8aae437aa37b90d7c06c106cf0b80c9dbc28f962640e4f03b281e196270852c052f2f2f8e9184d5954fc86c1141c837b90f2428f961d88495024b014b014bc31294393048588f4411c5245e098642612257c62442f2e090904004200a11c5169e8635443f011040e820409039a24cb923b214b102190217c098c04d90f220203d191c86654334219980cd2069403480c3cc12bc89bf04dd0c3d01d0eb0fa435f01c140b7484b8187b01cb1119e277a0c6a8710038c076e0603c12e00a301cb20c4cb70e169e86d4436aa1af81afe070503889e3d8200a11c5147c8b4f49ab24ab00d8206c0036b037b81c1c30ca1868a21f808820409039a252c40aac85ba42e90130909828a56050304cb9098c257a08008432042f8203d0cd48cd6035630c68200a2d3d126c093709830a3e45a72a9f924860b8e0c27013091f740504050302d7d0fbc8f3f460fb051851f21ce00ee80f960787a1f61245e11fe18552297826acaa7e4360837b8c27428f9169e929752af0b7500a582df30b75124d0929044e118ae8b4e431a21834183cc25e169c863454c80183836542d7e147c857e17b3a13e40a502fae425e028180a0805011840010d408e0b0844473011d01e74b07b0f51307843ea03cf960a43eba08e088e7023a81eb50f428432042f8c0a8803410010c68b031182e81e980ed0079c47a7a10c810be30254407a323c187c08cf0332a33390cd086660667819a40d2806b80348018f11374051a09e10400582d2c0b83d8c10010864085f0407a331d0cc8067517e7218400800847045a7218d10ffc0ffe07ff810c810be04600407a331d199c8664066781a440d440d4f06af0359c0d7012520314a315d0b900bb745bd02dec0af084e4464b812202c9410011cac872c42190217c101e8cc742300233c83b41084407c29ec0950171a08008b4e431a21ff80864085f0407a331d0cca8cce4334219900ccc0ccf0334819d40d22069606af0359c0d740694067b01ae00d202fce580321818181c05aa02d62d5a97ec21af80e200604499e02f7824a42ff917f6213641e3c8f1f461f114f851f8bfcc0f3889ba061f0233c278418d10c200a1f0287018a50c7886201e3f0a4e431a2bf950c1a0610031e214683ce411c1169c863443ff018a518ae85c8032a02edd0c788b7b03262bec9702418d10c6a8d9e0382838dc191c8ca6031e2bf3909b0bf2a1ecc8f4f446781180236c49480c1a04704238a2d39169e87fe0314a315d0c3405c805dba2dd816f605ba45fd0442d167404844242811e15f648a1f061f079c852721464137604e20f390400451f22d395eb80434078781e30086a2d1d57c322c380f1c8432042f830dc0cb8080f489c2331d0cca86684335219900ccc0669066b0359c0d2806900356018a50c200c1e03c0a26e816be850002e481e090a34277e08008a3e45a72b475161c078e42190217c5a1c880f460f0331d199c866848bfa1990199e066905bd81a441ace06b80348049480c528c3e04dd81e090a000781423009c78238218d15e808a0e0507814241cbc076c03da048bc5eb604341e0d11fe04c3213091276095f09f08bd410e20af49435f03679701c301d0c08933c02fc82f780f2084d948f90a3e45a7a1c410e22ae84435f035fc149e2a645d3f2f3c026c2f0f843f011048ecc28f90e70077407cb048bc08680f0f44c32130923fc13e11796a14b05c06adf35bff0a3e45a7a18d5098491fe021a81f615ba8255e0f22016e95b9e8c8e4382a1c19149e06be06bf81bd40e02071006d38379c180e8604432c017f8219a85a4455bad358200a2d3d0c6aaee81752a24d8126e072602db0bbb0086811af43b2a1b651b6c86dc4904a485821b286be03608361c0bfc065908f4236981bcc0e06038901be00b488604455b8b4d4086a1dc2147c849502d0810d08f441005169e8a6f029c014e41ccc07d417538baac180e860445ef0bb555c068d9e421a81af81f1c86f50aab2ec942868baa1147c8635437aa37b90d7c06c1071b81bb82810323a08008634431aa10d40864085f07c72203d161c05554663a33391f5c86f546f721990199e06be036081ae80d700e37070304948191c8ca6032c018f10b48860d5d4107124360837b80aaaafc20be80b262401122f021aae9b851f2b84831ac477c31e4164032641c140df805ba45f32d1c85a7ab6685d20874107dd2b7cc0868078c48ff0b7504abc16ea169eae77039a0b7cc5bfe2e03168ea47f80984898649f0849e9147c86354388238990d7c06c2071b83778191c8a66451d819640cb4421a161c2de21739a10d0727c11c5147c8b4f431aab7cc5bfe2e031727816e917cc0a7b030221c410e228712471321af81afe06c1036101be41c6e06fc06f7037781c0e055545332b949164c0b270647228ec24242ae90b488ace0ab10400431a21ff8171c043403c72b8d90864085f04ff8323c101e917f4663a33390cc80ccf06af0359c0d700bb74929018f1183c0c370c530400451f22d390c68863543ff01e390864085f04ff8203d22fe8cc74332a33390cc806660667835781ace06ba068301a3019ec06b805dba494816ee0c1e0314a30dc187c063c44b701e095c188710471321af80d840e3706ef11e982382301d267805f903c021444089a2588135d059108f10471451f21254092c1212169e863546cf21b410d7c0d87038801c78180e860445f3017d0928428f90c6a8705470721af80d8206ed0388038e8180e860442fa032390cb20658053321254866c28f9169e84bc08ff01309130cadc309f0895785ba805ba56e7a12540b42433617cc2cfa053d8954c30244a64389428f9169e86354f22016e9191c8705435f01bb40e200a66432c8c0782002100508e0847145a7218d10c6a87fe043f01104265c8e8748ec852c40864085f04ff87910101e917f46472331d199c8ca603320333c0d2c0d5e06b381ae819ec06b80929018f10c1a05110314a29390c3a0bb745bba5888200a11c5147c8b4f431aa14340a580a4f15320b5b85ade887e022081024081808fb039a24764296205ba4382a1c191c1c8434035f035fc0d820e4f436a01c400d9c0daf0373038e8098489864603a4cf008d20c8e44af2195809ca7b324b98b56608008b4e431a21ff80c0c0c0e02d5016b01f7484340587010c810be0ffa4407a27fc198e866406af0359c176e18aa08028b4f431aab4c4180e8604499e02f980b7487054383238390d7c0d7f036081ba40dea070106d38379c1c740c8e42ff01960219a909502d2228b9156e2d35168ea1309130c91c842150215c24a410050aaa854a4216142885a7a18d50e208711438921af81afe06c106bd81c141c6e06fc06f7016e9191c8b7605f3032985a2a2d1c021a07868238a2d3d130ca08f42e281234122e2afe161c0a7b02aaab3e85a1e04340f1d04340200218d10ffc0432042f827fc101e917f4663a33390cc80ccf06af0359c0d700bb74929018f10c3a060d0c5304014839a767d12ac042d082904004200a11c5169e8fff020902098116c08b7047f83a780eac8758075d03aec0ec2076202050103408f4122f026c0b2cd10bc0434021a810c810be074843aa2203d130c8b0e0663a333912760ec743320333c13fe0689034b033d80d70125205272b2f10e208711435f035fc0e0a06c8037e038fc0b748be658f10470430224cf017bc12d80e9506be036081c140e24a99a169e863542280b1940ea8ac920603a18110ca00be602dd21c150e0c8e0e435f035fc0d8206c506d781b981c740c8e432b013d80adc1abf0d96025dc0a8205504d6001d210872130a169e8450038821c450e2486be06bf81b040dca0705036401bf01c7e06c602dd22dd817cc2c7503a42b1e00872261a0b400b3702ac075910a742aea0c6aa08f432893ce85a7213f834b086754677a19900cd206a9034302d7d3580097b44af8259c09e81d320c4c1626161c0ec744ff869610cea8cee433c21990199e0cd60354835bc1a5e0d6e09290a43958a207485314218753eac2d3d0e208711435f035fc0dca07050385082890b74861d05f3029ec0c528c1703080171909543a5a0802847145a7a18d51ffe2bc61607a1048104c08b6045b81d591d7607620206815c83a4613564360837380de80dee070701c680b748be6030221c411c4c86be0361038dc1c0e0c8e42d2a32b8166e0b2f027b031980a94074c4763a2c1813ec2b7603aa210d4bd2c1005581284100208839ec57d28f2e169e86355601216e00b720c8615f4aa838200a2d3d57a42bd855f78af9d14de053803e80408026ac933c036083c991bdc04d902aa0aef9086a3e3a08028b4f449b01de8255811af426d010d15df4a9f926308710438921af80d820d7b06db037b809b02bbe421a810d01f6ea11f1e2d0fff07df03f1c0ee407b803e42ac287ff815c81f7c07e207e381dc80f7007c8118128b5d09b4043655130fff05e7839e81d74077907cf83fbc566e1f8608028b4f47ff8ae75104e0936049b824e80e4c0e8e03b601dc90ee8077a077d81df8081c0572095604080235e84c0099e03b395744856e0d5f86b0111641dc128d80eff44ff05108a3041005169e863547ff8add5104c0e9e03ab21d601d76076103b1010340ae41d2309ab21b040de80dee070701c680b748be6030221c411c4c86be0361038dc1c0e0c8e42d2a32b8166e0c6602a503b1d3d380754453d85548200a11c5169e8fff15a92104410fc04400220839780e6c8738073d81d040e84040911e5a15c826ac84bc036081b581c1c20db42dd227f817cc23cd430221c451afe06fc02af214e815fc75921ffe2b3c15a08ad20568c8572057303ef81f8e2a891f5f060503f6ab3687ff8acfc1f7c07e207e3974287cb01f5159b4a9f90fd007f8562d0fff03da01ee11ef607c202b92a7e8200a2d3d1ffe2b164537814e00f9087d003ea815c83a461356515ca1b041bdc055407c72ac5c357e2b19031aa16950e0286be071b8323927e80fae4938182a831aa1960b33c50bc31ac3ffc55602b1242b922d385a7a18d51ffe05801578a1828182c0c8603f223eed5506aac044ff0ac08267821fd1e6d04714388238990d7c06c206cf01b941c0e05a642d2a123409088492027b069610f648c3e4c5104014238a2d3d0c6aaac2553f22f5c0bda05ee02d884c611f6e87104388a1c491c4c86be06bf81b040d840d7b06cf01b541b7e06fc06db037b81c0e211f02d323c5909fc048d02422247834b08cee42268333c2b900ce703cc21149088404cd42af210810f3c3ffc0fc45d0a0802931c499d81c610e348e36554a018110d7c06c10361037981c0c0def02d322adcb68c28f9169caa8942b90aa3454fcaa83554e815b8357e1ac005afa88b01e6c8512099e23d39267684a1441105d61547215b8357e222c079b24cf10b024cee13fc5a4e0e30871a435f01b041b3c0e065505056e365d1318471321b081c0e75621ffe07e203f205d094604856d441522bb0f1b047142d321695091a916a169e9020081faa668238a2d3d0c6a8ffe07ff81638163c077507cb83f390fd40fde07dfa15c80b4887014703a1af80d8407050713016e917cc181208e28b4f431aa3ff81ffe0b6702da016d40b6c0b8e02d80a8790b14058e058f039bc0e720eaf03ac83b9c0f7407ca07e721fa40fdc0fbf42b9016910e028e064703a1af80d8206c206bd836d81bdc0e260603a4cf0173e04d803cb2a8ac278207f055180a8cd0b029db20fb2a1fd108f8788842f087a0098407d9421b078882bf0a89910bc043402610788951001fc13d3807d950fe841cd2d6c2c384ed81f661ffc0fff122a215f8530a07f107f381ce81cec075a075b01dd81eee07cc03f301f8109b00b4e47ff0a648536229c753b601f690ae2122f141c895780f1284fe0d2c219d50cec8cee4677a19900ccc0ccf03348331c0cf2067e0354835bc19f4068a034302d7d443e097a44af8a78d0d7c0710099e03cb9089a14254936a69a82002100508e2863547ff01b941bfe0e17071b81c80191c8bfa0310832d9174c854605478167908288492020a827bc101e84b50f5d0c07438921b040dfc2c3e1ffc07f54f4e03ff80fb4857109178a0e44abc078944ff0a6d51ffc225b471ba87f40d7c14311e5d0c07438921b040dfc1622147c863547ff017d0193c0a2707a3274240fb48571109a848bc0c088710435f035ec4abc0789427e0a67044ba1fd61ffc0631430d0311834b087ae433aa1460096008cf20db0ffe0efb298c893804948183e09fb18af122f07ff010d0086a078943ed247f92af410010802847145a7a3ffc525c8877043f011041c8c0725072f01cc80e6c8738073d01d0411ec05720917884d423b204d814a52217808680e4f44c32130912be0b9f02e8812e0180e872c438821c450a3006be06bf8442d0dd406fc02d002af90bec0a2e44e7818c41d0e89ff02190217c119e0c3e0407a13c90cca86660d290b4e53b601cd1161c0e8744ff869610cea86784332033580d520d6f06b702d7d24a40c1e062ba2ded06b47a70743c18d517f60c07438821af81bf40e37083c90628200a11c51ffe28f6422b022d8116e072203a303a780ea4075643ac03ae80ec205720917813605218276c523306be0dcb0754458703b1d13fe20a24d2c21b9519dc86be066781c402920133c0e950400442f010d00e9084c244af812e00e988518021a8233c0864085f04fb01d51101e8b0e0332a3b1d0ccc0c3e034a04f28238218d11ffe28b4458b016301cdc0eae077301f241f9e07ec0473811d41f7c8572091789730507204d8146f81f61086a94b2147c8b0e12af03f7d1e1e843404ff8a3450a2407a143080118011bea6f815dd07954a4321134199e0ce702292221c518412920a5b269581a0e88de433202338803410010d5286ac4332033580cea066a046f22338407c1eb53c0088cf033aa5e7c2be43ffc509007e107e381cd40eaa077103dc03e3c514e84da021a013f8d5b411c1147c8b4e431a23ffc1e1c84d8142483ebd161c07e544ff8a1d434f49a58433aa19d919dc8678433201998199e0cd6033c834780d520d6f0349035d81a5e0d6e05afa4948183c0b7b05bb829390c528654061f018f10f5889bb0326212e009c40591085901e81509611e208008a3e45a7218d10ffc0fff02190217c101e8cc74667219a122fe86640667819a40d22069606af0359c0d7406b8034802edd24a40c1e05bd82ddc149c8629432a030f80c7887ac44dd81931097004e202c8842c80f40903145130247882f410d53b6415c8245e213512518973050722832425e09578507604c2442f013612d9c2d3d173e93660c6a8d7b436021af80d820710071d11b18200a11c5169e863553ffa2fec180e87104388a1c491c4c86be06bf81b040d840d9e06dd01b801bf40705071b81c8048b20dbf06e381ba80e280dee037f0381c191c8b37065b21691212a11d402e804230090889be02b5215b1185e05590227010510b128555420e020dc4492441e4f96a7fa021a03a3c09b09fe608681e1208680f0603c6039380ec804350200211c1169c863443ff01e19161c078e44ff810c810be080f4663a333922fe8664066781a581abc0d67035d033d80d700bb749290307816ee0a4e4314a19512c4c2d390c689292092902d7d18ae8c564527218300ca818f24ec084d812d9a9f0d1dac0f674a5b278e35210b7e097d0400423822d391ffe27a7429a014d414dc073003a8020180adc054e469b234dd0d38866403330333c0cf2067006a30339c2d1e04554222a1218121e15da0800847053ce89dd90808043c043d039fc0adc2529114f0400423821018115e0ebf02b7013f811bc8541033aa33bd0cc806690354834e916f411352a3c2d390c68856e0d5f86cb00aa2a78343030303834fa18aa169c9ab14411040045a7224bc0930076644bd2341d0d0a86640667819e4b4841001169ca4554497812600adc044d027f01151223425ea169c856e499706754d2b219900d526b02169c856e0d5f86cb016be9ac03bff04d80238228f90c68a5b352fda2c384e648a0f0284014240e5a074d076b03d9c0f8208e6023a01f1113fc274403c8214481e74861002300237d21a8271a0800948646678339c0d1a044d04d3a1149096208870407a40190cd48664066b0341c0d581292296d0400451f22d394dec8534029a814d814dc073003a803e980fac84fe137e01e79144c051203c9211c108e28634431aa113429208ccf067701ad411bc88df42328117808f0867a467ba199819ac0d3f035e01ae424a414cb031e218340c52861a02bd015990bf20c07438821af81b3c0e370809910b83080118015de88df46a32199833b4100108e08b4e431a29b6c4d9284060457022bc1d7e0ec6427f011b10cea867853142199019ac0c370354835bc1adc063c45afa4a4824a4061118af040045a7210101cfe0e86427f0478d0ce48ce743320333c0d520d6f035a82d7d25241252060f0c578200211c1169ca6b844978126009fc097a4683a1a190cc80669033c833bc11bc88df4232a52f851f22d390c68a6964303030380c100ffa427f069610cea86764677219e10cc806660667833580cfc069206b7018a50a44269c03cd214480f4c8460138d044d0a12a11940b32124614f405920aeb267a0603a4cf00bf2268444ff087f434b08675467721990199e0cc7033c8343c1a2e0ce702622468879ba13f8089a1a584ae4219d508ca0599051b01990d1b41001169c8634431aa1c410e228712471321af81afe06c1036101b240d9a0d9e06d3036e80df20e17071b81c800daa0dbf037501bf01bdc0e0702ac03239194c0bfa13208990c1e6e84fe0d2c219d50cec8cef4332019980cd20cc70354835bc0d14068605afa18f1127e0bdf04bd22659110e04b1101f09fe1304a6208200a11c5147c8b4f428a017d809088b3a065b2169123a805d00262898bc092888d642040213d3154100508a0089e42040213843ce1c390aab0675433c2199019ac06a906b7835b82524694208028471431aa28b9091a0917084aa2aed165e0cae029f01548174c8414425d011344c028465051b06961092286754332067e8238a28f9144c0512024222478167411d40226887f41e3e9a58428c012c087fc1f181f740edf07b70399c1d4e97ce267821fd1e4f0471451f22d3d0c6aa5d90603a4cf017f405ce0793a3239089a0e37438f21af81b0e0e270368087f40fbc8631430ca13f82b908a26048f0484831aa1c410e228712435f035fc0d820d9e071b81c500dfc0c8e45fd24ad8200a28f90c6a845002fa014540ca20516030221c410e228e26435f035fc0d840d9e037c81b200df80e0712300156023b28aba441f044892a8896b523fc258652af092fd28fc11c1169c863443c203c180f180e8f072701e190ec80b0e03c7227fc34b08675433b233b90cf0866403330333c19ac06790354835bc1aec0d2f06b702d7d24a40c1e0527218a518ae8c3705bb818f10c98859125cd11fe12af03db81cce0ea702268100508e28a3e45a7a18d549b28bfa02e702e7c191c84c04261238dd0e38871e420e01af81afe0d87020a21b500e2006e603680213c267809ef0793a25791eae8a260f0021211123c43ca08028b4f4f23241cd216804b905cf8174808288c07421001c492532155608008b4e454b095190a68053502b7011340a9c869c488c84548200211c1169ca52e424c012641c8e0744076b015b8089a045443392339d0cc80ccf033c8345c19dc09a74290028d811be845e08f1251e43e0815b8089a045442a082d390ce48ce743320333c0d52069c05afa93182a749460200c10050ac0056e1270247f84a2885f40ed824f8443a092d208028471451f22d3d0c6a8450126ca2fe80b9c0b9f06472130109848e37438e238ed0e3c841c035f035fc0d840d87020a2363c0da80df703880369c0dcc0df6036802138109e133c02ac027bc12bc8a2604e78112009088631024a22cbc0b400abb429d0805c3ac88ec6474ba27fcbd2c2d390f180e8f072724cb85a721504498c75920c6a8c07438821c450e2486be06bf81b041b3c0e37039001c500dfc24c5191d1abf0d96075910a820b5f45bd05508238a28f90b1286210318a929c65b42fec180e909d038821c490d7c06c106cf038dc0dfc246049490a3e42fa01454144e060444af24b58388c11c5147c85894310818c522168619459d02898242491642c4c2d390c6885ad02d7017a00bd205ea05eb031d81cee0eb7123c01e2923fc2489442f042d01f6c84d802b70113408a886724332034f80a822b1e080284c244c32257c097204b8049d810511ebc894f026c014601e5e84d442642345d0cc81a2609b40434122a83ed9161c07f944ff069610cea8cee43320333c198e0679068b8339c0800847042268135508a484d64258828d88f6411c5147c86354328814580b48859c09090635464722cdc0c42442e09fc7ff208e28b4e45a7a18d10c6a8fff115ba908847e285e905eb039e81d7407e1515ca15c817f405ce05cf02e7c3a4613564810032390d820604471ba4c5109b0044d06e7037b80d7c070102d2a1699165e0492055b827bc0aa80f5e47db214600adc0541026b215950d1c8cd60d4304704238a2d3d0c68863547ff82c5c0b18073803ac03ef94572857202fc82fe80b9c0b9e05cf884f83a4613564810032391fbe86c10302238dd2628844d06e7037b80d7c070102d2a169909240ab704f7815500f5a8aff03ec230f80adc054102b2a2bd90d408ccf0d4d04014238a2d391ffe23c8443b821f808800441072301c941cbc0732039b21d0408120572109f04d591d0e86c1036b08f2d097804da04ff010d0479a856e02ec86afc44108b5f4970824fc2830395a0e68949729830e4f4f9ca24ed08648d3047868746074f01d8519242d3d4778885e021a08c0945728b9f45a5040045a723ffc46f284da11d4a24bc0930049903b8a15c84572a13e02fc83bf913fc044d026aa51204bd42d3d0c6a8fff11c688c911cfe0ebf07e3a15c84572a13e0e9184d5920400bfa05cf03fe90d8206044647237b81c6e86be038081699156e05540c158fba8238218d11ffe0a0f028481ee10f820572115ca84f8204005f903e224cf013fc079042268525509ac8ccf0d1b047145a7a18d546048572115ca84f83a461356481002fe80b9c0b9e05cf81b040c08933c0647237381bdc04d8071ba4c510d7c091e0380816950b4c8b2f024902adc13de0554100988d4446a8872d401d2324473f87ffc7dd41001169c892f03b228430f9cc100108e28b4e45a7a18d51ffe0535029b029b80ea40f8f515ca15c80bf20bfa02e702e7c427c1d2309ab232390fac86c1071ba4c51089a0dce035f01c040b4a8b2f02490159913de06a043d522bfc199e0c3e03530af68200a11c51ffe22dd1185a1158116c08b7039101d590ae4213e09ab23b1d0d820dce057fa0a28388238990d7c06c2071b8381c191c8b370b4b0fff118081cd40eaa1742516ba15b4460484da44150fff4579047145a7a18d50ae422b949dba4080427c1d2305fd01738173c0b9f03608181126780c8e46e7037b809b00e37498a21af8123c070102d2a1699165e0492055b827bc0aa82013100f8399d00746b002a842d3d10bc22c7116222e7c08688b4a1ffe073503aa85d0915cc3ebe1ffe22bc42b904edd245e06c1026101b001bdc21e8021a8786821a01d21418c7ce61ffe22b9039a81d542e848ae607d7a10d81e1c9f39449da08082b904080603c3ff81ffe07f107f381ce81cec075a075b01dd81eee07cc03f301f81442a1f3907ff01e2509b4223a438821c450e2486be06bf81b041af60d9e06dd038dc1b7e0dee038d088f80fea89fe114822178086c21e80fb504704238a28f90c68863547ff08974191c8ca6112f214480a2805f607a321211123c2269494921aa51aac8d5743320333c0cd20675034881a5819ec06b80348011e124a4063c445d829390c1c08d744e3213b84ddc1005098a044d0266a1108111c0452420a2339d0842660e109c10521ffc8956147c8ffe44ad0a3e431aa3ff817f40c8e428a8525c79741764147c8b4e47ff05a4c1e5c851207a3215b8357e19674411040145a7a2b781676110b42e8015b1089c04c5020a22238266c18d518ce8c66464f1b1c85a723ff8086822195101215b4357e0b5f4d600887c441007f5511383cb909fc1ad446678339c19ec5a3e147c8635428a817d80c028bfa09aa26ccc647428f91ffc093f025083cb90a243d1a1ffc07da42b8a201871d0c8e87ff087800f1284da021a03ff843f8220242b6815c40fb49abf0d601b3884ff06b51097c8ccf0683a5ae4d8cc3ff8427c133c03faa3cb913fc525e08028ffe038821c450e2486be06bf81b041af60705071b81b541bdc071a103781fd543ce841c10f407a703ed415c50f2428f9095c8512095b04014557215590a7c6116169e8ffe026c08474439e07f54f4e01f690ae211fe09178847d216804c246f722e7c9504107026142d3d1ffc214742b6815c40fb4a18d42d806c4c09b017cd10de831990e30871a435f01b040e2486ee1ffc0c463c050d7b03828385c1c6e206f50da24b5838cc1005147c86354be6886840984841c020a210a4434c8bfa064721454144e257a0c6a860145d3219403c08323a0800840145a7a18d509720b9f02e8810510c02841502268194008a8910b433922cbc0cc81743466382a18407c1005169c8b4f47ff085710e30871a471b21af80d8206c206bd81b800dca07050389036dc0b748b76025402e180954095607972180509bc0414426c817e4357e0b5f50b38130912be096f03d7211340a30857a08028ffe04bf0213c09e807ae422681460096c09ae4dc1045485a7a18d51ffc0c674633232780b8805ba4382a38390d7c06c10388038e8191c9e04432b05f350c0284d902fb0f2e85a7a8490427c05ba4382a38390d7c06c1071d212b85a7a18d5426a0c674633232780b9c0621412312e3191d0635438c21c690d7c06c1071b81c480c088c07432811b0831aa1c400e3006044603a31990ca04502169e8b8602e2018112b7e319e21681fd420e7085e07ff077d8169e8ffe08ff048bc0984843503ed27f510dea8dee435f01b040e0a071224f504004238a2d3d1ffe20c61040221dc1c8c0725072f01cc80e6c8738073d01d040e8408f602b9048bc3a461356504781b041bdc0e0e02dd22e3841b6a0dc442f01309097005d203962155813ee073445838493410ce043108bf880f85a726afc3658056e05afa49c0effc136106cc3a1d276a4f0613fe05850d2c22d390cea86764677219900ccc0ccf035481a4829200b5f4a0c030781cac846009c904d83d3904014238a2d3d1ffe0456045b022dc0e440746074f01d480eac8758075d01d840ec4047a02b9048bc3a4613564360837381bdc0e0e038a81c684110208f02dd22e380b0020a20763a319d139e1866169c89ff0d2c219d50cf08664066b01aa41ade0d6e05afa4948183c0629430d030f809ec1d32191c92e3180f0b4f425402e1809540a2e430224b6837542d3d10bc0435026121d51155c855642e294c287ff881401f7c07e107e381f900e6a075503b881ee01f1e174242b682b981f5e84d8021aa06785a7a18d518ce8c66464f01710191c86210b750fff0be686afc36709e9c03f2a2d39169e8fff02c10759116f40b5f45c7078000f589a5844fd01e8109541b3542dd2657838c41005169e86354228015c83a461ff60827a4edd2040103f095604adc248605f605f301b04180e84c24839816e90d8c06d606e704d5010bc041c05fd017380872895e46472213c09ca0e37498a213d80d7c091e038081695165e04d810098807c0fb00e6703e303b7d00748054402e2019100721ea940081f5a1fbea0040f5b0e8650020e57877f280103b4c3a5d1d8c8ea744fb01614bd2c801c1edc07de4793a27fc0b0a044d2b8f200243e221ea113fe05862f4b1fff0ffda7ff83fcc3fe913fe05860be69a588f4e03d992f9a058004fb1a5885a7a18d50c0a060a060b01d000ec00efa03e103e9c0fda0fef02da019003fca885e0ff09e8c8fca813603f940fbb491da1af81af60d9e03870490809849fd446f721b041c0c07120fe78c078200a1559155c842d029f04148238a16950b4c848d09fa84848fcb04cf00c088f3645ef07de10d7c0d7b06d701b943f7604c246dba1b081c6c7e9a0802847144af87e9408288415025483d3913f41faa4246816991c0c86c1038d04c710b0c7b7a145c86ea46bf81c643d384c7212de07b244fb01608119e08de433aa19d90cc806660663819b40cf2068a0a0909968f4e133b8200a25f808381f4d07dda13603ef086be0372813d40f6489f602c10233c11bc8675433c2199019ac06a906b7835b83ef8933b461f1c21899e018111e6c8bde3eeb0710099e07d7c79b4100108029f5f435f035ec0dca0414427a810840f6489f602c10233c11bc8675433b219900ccc0cc703450203d110e265a0e30131c44ff8161834b08675433b233b90cc8066606678331c0cf20d6f067d01a281a5e126d2f4d0471485a221b821640d7b46bf21af81afe06f5038081c401bce05a542d321811091a0ab70242215510b38152a08e28b4f431aa3ff81ffe1e8b4302818240c140c1603a001d080ec00762077d01f081f4e07ed07f7831ec0fe887e442b907a643e1e0fbb4f88242d110de0d7b435f036581b8c06e9038081c400b4c933c0246828b908c4275a2484261a08028471422802a583d4e9eb80260210a03df486be0362837180dd207010388016992678048d051722759106e10e608028471451f235ec1b3c06f9020a220d8106e041d0f65a13641e6c851402fb04cf1090887114713235fc0d8406fc0703815790b4a859c0ab106c2070385a5879b2100112ee84f64463023790cea8cee43320333c198e0d6f06978203d24a4044a0527228d8879413d84bbc11c50ac0056e0d9606afc0ab01db107fda4c7122028719438d235fc0d820dc7037e027581576848d258d04014238a1b691b6c8d7f03608365c1b8e06ea070301c480b4c933c0246828b913ac883708c5098646db236dd0d8206c20389038d82678131c479b213640adc1b2c0d5f9db1842f026191b6c86dc43608361c1c0c0712037c016990c088ab70557010d47ddc3ff81ffe1ca50ecd81fc41fce073a073b01d681d6c077607bb81f300fcc07e04797213643c8c07da4efd018d53c9085f4064f079491ffc056e0d9606afc3cd486be038c0319cefdc1005169e8ffe06bd81c143b6207f54633a1c650e348e3646bf81b040d84070a0389036dc0c0284c0421402e7c082885ba420e85c687ff026191b6e922f4361015b41c6c0c670d9606afcefdc77d117cc78f20ae211fe3b3b0b4f471ba38e90d7c06c10388038382460301e169e863547ff015b836581abf0eff2789c191c8e37471d21af80d8206d9038c038383b6204c042dd21fd50ba2319a169e863547ff0786d17f4065602dd21c153b6206be03faa1c606334100108028ffe0ed885f340fea9b130260210a03c080c66438c21af81af6110b420a22cbc082a044d022a25d0d0ce48a862d750ffe031101eb90b0409f621730a760aa30ffe04c3272d43b621fd61ffc085e04c3248bd0ae204350fb50ffe0ecf81f69086a063542b706cb0357e1de10300a1c410e2486be0360835ec1c6e0db60647277184c3418d51ffc1db103faa5f343bac0c8e432b0773018cc9b3a130d0ffe071ba38e90d7c06c1038c04d5118ce86160e840f46831aa195818cc8718435f035ec0c6a8ffe0d5f876c40fea9db70260236d91b6e86c1036101c481c6c0601432b0c668226811510ce486640663819b4e57c49c0da3410052022122f030221301130c87104388a10a00d7c0d7f020a21be40df80836020e815602af415c42022122f085a09868200a11c5169e8fff0ea9a207c10ee087e0220839180e4a0e5e039901cd90e700e7a0204823d80e528572026c84ab026ac9d230969a1301130c86c1042f01b300dc206e406f7038380e2a1d61030221c45276a8d7f031301ba80df80a2e42af214e815fe1d64039a252c408c405ba461782759097026fa3658056e02a0854e85a7a2f98156e05ba42e902e7c0aa8109d039a21695165e044d02b701504ba1c100508e28b4f4228074810ae412ac09ab21301130c86c10921a10a00d8c06e4070701c540e34045a045b8102808f404394e91849e90c6a8450038821c451c4c86be06bf81b080df20e37036401ba81c0e0c8e4224028b90b4a8b370657027590ab00c660a588c2f8593017d02640169a147c8fff07df01f841f8e073503aa81d580ee207b807c785d090f28856d057302b7c09b20faf4e648741d144e07a0421a85f3413f45f3e1ffe04350d5f86ce124e007e54e7fa1af8e7ac2d3d0c6a86d9038801c6009808601463322e7c0cac599e0c6a8705071b8323939dc04c04e729b1385a7a73940b7485d105fd0113422168541059797438238a2d390c6a8b7605afa150839aa8656032c031990e32871a46bf81b041bfc0e06399504714300a11340e228e264ba1a35fc0d840b2f06ff0381c34a22d1e0c6a8fff0328010d4357e1b38493801f95394e86be06bd8113408a8867243320331c0cda1cb50260272bc4c342d3d1b6e9b134361017041c6c319e0800840144af810a0082884150407a2a1887cc1c300e304e72147c8fff0289014540a281c3645c7070e1390885f607df01f841f8e0735039b01d540eac077103dc03e3c0f40974242b682b9809b00faf422682d3913f40435022a25f34357e718e0802847147ff871ed10fc0440039b213350ae44b72169c8fff0e2a83ef80fc20fc7039a81d540eac077103dc03e3c0f40974242b682b9809b00faf44fd010d42f9a1abf02268115136708b5f43392339916f605bc0332019981a3c06920271226ed119e058211bd040145a7a11400ae412ac09ab21811209e84c044c321b040e2087114205010340ba40b9f0363037b80d7c0d7f021ca42741b740dbf02aa21699098a055c099b0ffe07ff9c3387ff03ffc37be073a073b01d681d6c077607bb81f300fcc07e047a3217d8e10419d50cf08664066b01aa41ade0d6e09381a508200a27e838180601438821c450e2486be06bf81b041af60dba06df836d809808986421401051106c04c5099b063547ff017e437de86be06bd81b800dca0e37026f032390cac04d80df986fe0130c922f42b881f69086a6fd21ffc085e085a01f690b04694a1ffc08c60467813d83d74100508a006c5036c836f80e2004c044c32181112be0428042f015b40ae26e2a30549abf24e104014238a3ffc37a8887e022001cd90bec05720266a4b6cb5c43ffc36cc0fbe03f083f1c0e6a075503ab01dc40f700f8f03d025d090ada0ae6056f83ebd08028b4f431aa3ffc086a09fa02c106e6117ce0bff02dd21c150e0c8e0e435f035fc0d8206d903650369c1c5c072106cf838e809808986482f2323912be0428059d032d90c341118431101eb1119e08de433aa5f350cc80521069384f28200a1140370086be036281b641b7c07100260226190c02895f0214017e4087288360266a261c09b0044d022a213550ce486641a2f063547ff836780dc006e5071b8417909bc0c8e459d06db90cac04d80be682379118c08cf027b07ac8300a1c451c4c8d7f0361037f81c0e0b2e168f040145a7a18d508a005f602b9048bc2d7093564827a26190e208e26436081028081a06be036101b180de80dee0707010e51c6e0e0702dd232390b4a8a7b059b944386dfa35fc36d42d3913fe05860d99269f4364c055142df1879871d21b043604150415fc15421b6e86c21c6d058202a09827827f1b00863323118a6c41b0471d42d390b0c1abf05afa15080aa08d364be5869c861b063c8b3406798326063c829e080f86b7a1ae10d7286640667833580ce40cce067b91f382e885ba83108c8e828804788a0d063c8673833d88f9c331d0cc806720226845485a7a18d50db28db646dba1af80d8206c20382838dc0e240e3602dd2319918ce85ce0310818050c9a323a08e08fff0d5b215f83458856d057303ebd357e1ac00d6a2333c19ce0cf6022aa115123e6968f02260331d0cd084784332019a4121c0486044301a001a0e0691069b01a4012f684be4d6c22d390b50054204b386b0c25342d3916be8b7f02a08a9e820022d39199c0685034e025ed097c9ac805afa452516fe0425153d040042a1012d0153c8419101f0a9e44dd82b9c4e345cac5a741aa51aac86ac43320333c19ac0672067b019a88f9c3ffc35641a960fcb060e18af1aa035610b7f16bf1a58433aa33bd0cc80669066381aa40d0c097b425f21001169c84b2025882d7d0944203e169c8ba70d4d217600bac1a9416bf0fff07d7a2b98161c647634d492924354a19900cea6962094c12fa0d38055042a102a188a4c11c10c688ce7067b034bc0d700455422a249480c78844c062b2195008f0890e149d0d674be586b5864b04ca8d2c219e134e68cd6065d018341adc315e0c688675433c2199019ac0d6f06b704948ccec19a434342d3934b086754677a19e10cc80669066b01aa41ade068606b70494812f68c56462ba172889cc6920663c43a508ca237a0cea95ee19df06690343097b8be688de82468b2e89290c5685a72359d0d6c8664033481aa40d0c520a0cc8067208a90b4e431a2341d0d0c8664033481aa41ade06b605afa49480c78860c18af0ccf062ba1ae0929419f8248c28f90c6a8c8e432c028e80b488a6645130b2e82890a6687ff86575342684f90d12a66b809fc3c3a169e8fff0cde05d0932408d9e44ff827d813f406be03f2a1eb10f408710038c0319929b085ce180f0a3e47ff866e4337819bd452f064811b3c8d9f436821af80d820d87036c81c040e2007180360038380e3c0c074302217e4339a07e542c30673c1e1c84d80200a2d3d1ffe19e702dd22f9c170c19d843ca226190980927042140598d082a10520c6a8fff0a9e22fe80ce48c8e4332015b8089a0c9f034f034f8168c8aaf059785648200a2d3d170c098642602257c08500414420a919a826d01764ce645cb05a7c2d3d0c6a8fff02c306714191c8bfa2d2d0b4f47ff8323c2bfc05f203ca216e9171c57f630885d0a147c85300297174287ff82e9c330419ae0cd88f0e85a7a1780177416ea1ffe199b0cb507e5851f2408909b80705470721af80d8206ed03808367c1c74192002d2a1699260e192214cd06be1b3d063c461b8c5685a7a3ffc0bcc05e005dd03c390b7484da0382a38390d7c06c103808367c324005a54597815b8089a04544ba1a339d0a840a8606679149851f23ffc14bc197703f2a1798140e0f0e43d0213682f9a5f3e147c8fff0cb503c39204485010382a1eb10b0c06be038081695165e5e9609b460aa198e203e118c237a09422d7e1afe38fe1b7c06de32bf06be06bf836e81b7e04c5099906be0e0b0471451f218d51ffe0faf4c8ea2e9c179c05e10826217941e1c870547072383d0fca84da035f01b040d8409fe06e30373c0dda070107138367c1c7406e20b54064800b4a85a6459784c1c0b2019220533264a4191c8b3a082f21214122c0c2f057f861790a0007a043080118030fe237e191e0594082f2247815fe180d4c4010e98238a4c2c31ac28f9092a049620bd0a3e47ff8640d09f21742424a812580a60105e46cf2367d09fc09ff04fb027e80d7c06c1078721f950f5887a0436c81bd40e3006c00c2714d88c6a228f9092a0496052f014c020bc8d9e46cfa1b410d7c06c106c381b640dea0710038c01b001c1c071e0603a181109b00b4f47ff8637c0b7485c205f381704155c87944633842d00fca94971e1d0b4f431aa3ffc0b60184e05fd04d501e1c8c8e43f2a57f8ab4c28f9169e863547ff85d090a5c0a5609ab24ab00d8206c0037081b900dd006f2037a037b81c1c0715071781c6830488b8e02d801360309c0f0e4c4d81f95140e18ae0603a18110b9c063043268619835f01c042d341005169e86354388238990d7c06c2071b8381c0b4a85a64c4fa19380c6085d02aab0635464721864195c18c20c4c040145a7a62582aac301e0e208711471321af81afe06c206cf037f81c0e05a542d322cbc0b20187846478165020bc8585048f0603521d28baf060f019d50cf08664066b035bc1adc125218af0471451f22d391ffe0c2f059721614090a09160c2f213b40a0007a042300184011be8675433b219900ccc0d1e035481a4813760b5f425089c7823823ffc0f5889be0282a233c13ae88de449d819d528f40664023c219f8089805190923040145a7a42d0155c855642e902a3c0982842008290a8f082904d8051f23ffc2f9a1831078721404140c050403d621e810fca8586046fa2379117c08bb023201198818c28f91ffe182b0be887e583320345c4d7417640adc054102c0844cd089805992e870b4f47ff816e916ec17ee4647817c80c088710471321af80d840d9e0703816950b4c8b2f02c80165020bc891e02ce05e0808e08b4e431a23ffc0b0010e9433aa19d90cc80666033c81a781a7c06a906b7835dc19f40478455782d7d0c78845e02fd030fc0a8a056242b32114409128524051f86558200a2d3d1ffe179b0b5c0301d0c08879442e08170809b2179e0bed03ebd155c8554485a010a41e1c97c60a950fff0bdc83c391ffe17cd0be985a4c3f2c28f91ffe0a0703d02161008c0237e0cea8cee43320333c198e0679067391f3851f218d51ffe05fe064725ef40fca8502031286308a52052b52d4c8ccf19ff0a3e47ff81404140c050403d621e810fca850e02b7011340a3004544339219d10cc8066906b781a6024a4293a119e0c3e02a08237915f68675433206a487ff82178155c5dfa08e2863547ff81c410e228e26435f035fc0d840d9e071b836fc1c0e0c8e42d2a1699165e0b37059d032b820bc8485024605df42eec9780021a0f0e87ff85d60086a3ebe1ffe04d9026d01e511e1c8be70254099e851f23ffc2ea00faf4bac03c392ec207944a4b81f950a040630450381eb1182e07a042300160021ba049e028704e48200a2d3d17ce099e42e2812b0155c8554421484148200a2d3d216805564557215290b8a042d0983054102b702bf82e86847042260225808f09031433ca29dc0cc80d360a9d0fff2e370a3e431aa3ffc2c9016560b9c21c410e248e264af515b787ff85a281e1c84da0b5c01e51086816b103f2a5b382de017291f5f10c626a905d602ec0b5f831aa3ffc2e2a86be071b8323927e8060049d101695165e044d02a0815b808a88672433201a781a7c0aaf158d0b4e431aa3ffc0e02070c038c0169518cc8c67430d032b8182e13710647218010e388e3a42fc835fc0d820e2e09aa2189516ec0616027681e810a1c049e09cd849e4097c8b5f4683a12c8150e0664229506354b7221af80e02071802d2a169918cc8cae0647238e90d824e1e08028b4f431aa37980e0a0e3702dd2323927e8060049d1017040b8405a54633a2cdc1c6c86c206f782ab90aa884290a9506354b62016950b4c864e0633a1c610d7c0d9e038714d185a7a1c051c0c86be036081c140e3405ba430a0c678683a203d0cc8331e147c8b4f44db84d590c0886c105f3930185a7a3ffc2d501356430221b041c1c05ba45f39569851f23ffcab5411c11c6e871e435f0361c0e0206d002d2a2cbc0b38105e4242811e1146c08970232849182dd22f9c0f2894a40a56a333c19ce047042b70115108aa844c21e70401451f22d3d1ffe0450026e04adc26ac92ac030221b040d8c0e0e038d016e917ce0b8602e081e51130c84c046338136410bc10b404af810a00fca8faf421ca1618082a16630938119a83320d36864722ff90e388d7f1c3d04004354a35590d5886640667833580cea066a046f2203d084408c721ed0a3e47ff854901e1c84dc09ab21b0413fe09f604fd01c680fca87ac4a6c07a0851f22d3d1ffe0b8e02d8057192bd415fe03ca213642c6a952407872137026ac8c074360827fc26a81f9608008401451f22d3d1ffe160e078721370256e135649560301d0d820b9f09aa041cc098484c043f2a3ebd10bc041c02c3054f10adc041443392339d0842066406678331c0d520cee034e0203d24e008df420c055187ff856840fca953a438c21c690d7c06c106cf038180b4c8594082f22478089a05802b91153e147d06344a4325204199e0ce70346834bc0d701252031e228dc24ba0c5646b3a1ad90cc80669035481a18a5b411c5147c863547ff81c410e248e26435f01b040d840d9e071b81c681bbc0e0702d2a1699260e064e02ca0319c20bc87e5448f0249c14cc8aff04d781370136e0f0e43ca25490089a0434087910e987ff856f913fe07e549b7855fd2a7490f70e250a3e431aa3ffc2b4087104389238990d7c06c10361036781c6e071a06ef0381c191c85a542d321968195c13070633029990fca89af026e026dc1e1c8794421a1497851f22d3d0c6a8fff0abf81f952b020f0e426e04adc25580c0742fc82fe8173e0c8e483981309089a0e37426c03ebd10bc06be0a9e215b80e02067242d2a1990165e551e09b404342ae3063549b7854e90e308719438d21af81afe06c1071b81c341c0c0c8e4a7e05a5851f218d51ffe1568064722fe8180e89b70a4b8794851f23ffc1c6e86be037801bd40e02070c02d2a2cbc2aa40faf4aac01801180e89b70bf1040145a7a2e780aa88556420e8540851f23ffc2a8689b70603a17e42a78867242b7011340cc8069e069f02abc2b24199069f43ffc0f28948646678339ca9e426dc0bea1812089a056e08a90b4f431aa319918ce862102e7054a80c008710471321af80d840e370703832390c9c169a0c6a864d0647217e11c6e86be0e190471451f22d3d0c6a8fff04ff013f009f407e543d021eb126de14f842d80311818cc9101438c21c650e3486be06bf81b041b3c06e5071b81c341c0c071209ab216990a5214fc064721650193e105e430021248173e27be0c6a8c7a032c017e0300411c5147c8b4f431aa53610e308719438d21af81afe06c106cf01c140e1c0e3706e3838180e24135642dd216950b4c8a57030b05344191c8b3a032c041790c00891605c304ec85a7a18d518cc8c674311018540c2c486e0c6a8c7a02ca0327c20bc93f50c010c37051b816600bf81956169e85d002e701551156e18020ba416ea147c94180394a26dc267885f60a5881c45095c0d7f06df84cd85a7212f912f6893f02590b5f85f3029ec0c0891d50abd0400466701a141aac14864949012f912f6893e29310400433ca33d92902947a43320333c0baa093e06838333812f684b4101f149546679490834283558290c92920259097b867b05095112e0ce70346834bc0d7010f64929028d8a1242d390d0a0d560949045605afc2d3919ec947a4667824fc1aac2d7e0d821c4a0cf28cf643320333c1a0e0d56094904be824f0138912f484b013770d1f034a826e84efc18d526ac86044603a1b040be813f4037a037b8191c944648840e37831aa4d590c088c074360817d00bf20dce037a037b8288c8701435f038dc191c8656032c813d40ed4844d028c012c0135c897b468ba1990683c169928600ab702a50554894924a7c0d5286aa46ab21ab10cc806660667833580ce406960346033d80d70066a0a0514278388133c89df063582ff032391c6e9314435f016700e02169610ac125228488a36022690f68238218d1149c85110288018f108f088970229226380bf8135a123c43da147c87294289132e82268452887984ca844784ce8200211c10888088708e804788200224f82298203e080088662619065914cd0b4f431aa4cec207e13f142d802f980c0093f40647238dd0e389314435f035fc0e020e1e02d2a16705ff418d50cb0065622030b4f431aa16e927c886be06cf038dc20328c8e4703218840d82071a18cd0e27038c133d851d910b8200a2d3d164c05f4030221c410e2286be06bf81c140d9006fc071f84f380b7484b9020a2107808402afe147c8b4f4228025580b8805c5025401949157e8516089106c10361038980c088c0745f3135482d2a16990b380b37059304c5064741b041b3e0e0620730635438821c491c4c9020435f01b040d840e87471b81c681c0e0c674633216950b4c8cae267d061409aa06008381238191afe06c1038681c6826e2319e08008b4e42eb01760086c0b5f4354a1ab10cc80cd603390341c0d12066a04bd212c4101e888702292267c4c7c2d3d0c6a8dee038d0319d18cc864e0657032391c6e871c435f035fc0e180e1e09b88180126a885ce05ff22e1c0ad21552169e85c10bf10471451f218d5136e1356436081c6818ce9359438823899269e86be036101450193c0d9e071b8381c09088c8e459d05a583022301d17ce4d521c0c12d50b4d0b4f470701c680b7485ce18cd0a3e431aa1c410e248e26435f01b040d840e37038d037781c0e0c674533216950b4c865a03270c8e830c8c6789910a3e8389240810d82071a26390a3e43ff01f010f2289b702fb047790c08931e1bbd04014238a28f90ffc087e0220039f90e5289b702fb0181125b6133a136e05f60c090e07430221b08713414f82aa42d3d0c6a860906338ffb85a7a18d517ae05ec0c010471471ba1c790d7c0d87038081b40972c2c9c242410c0407c249c0cb4105e42ca0c8e8238a18d50ca2048d064722ce882f438382dd411c1093c4b62169e876d07bf03e1c23bc86ed4377237791bbe86be036081b081b0e070506f7038980e0806044603a169917cc0ab702dd22e782aa428d823c41211164e169a1c6e86be0e21093b024f01ca50bec04cd4302236fd1afe1c46149c8996451b10f386bf86d5870304aec2d2c2d3d0c6a85a64380a1c09213a86be06bf81c141c6e06fc06472489455f411c5147c8d9f06eb01bb80e24048443022249c0bec0a2e14cd06354389038e895141960603c18d51af686c04808a1af80d8207010388038e80b4a92a10b4d0635436ca36d90d7c06c1071b838180e2405a542d3218112534301e0d82488e0eca8774092924a4922761ae2193e4a620d8237ba0cb0323a0b140f7609178490c261411284d742d390baa0baf16bf04004238218d11ffe06a946ab21990199e0699035101ae024a48b1602c603c3d0aea8aee42ec82ebc083029ea22781ae2246418120d528d574332019a40d22069004dd84e28693a1990348c2d390ba80bae16bf04004238218d1146c0a3f051b843d908f0863c4225013400b2204440407a263d105e122608e086344527214400a220478431e2225c194e045244c704d688a70634835f0e3789120c8e86c381c202dd41001169c85d405d7010c410ce0b5f4407a1ab119ac19aa246a2d3e1b6c86dc43608361c1c0c0712037c1238837a81c040e200aae42d322adc30244080209e903f0603a2f98173e16ea169e86d946db248250d7c06c1038281c480c088c0745f302fe82dd41c48603c1811180e85f402ff0c8e8389216250d821bfa191c85ba471d21b047074112055dc1005169e8635449b024dc0eda077a03bf046bd21b2865824130887044b8452831aa1b651b6c86be0360838dc0e240c8e42fa060483022475455d42d3d0c6a8d7b436023619202286be03608361c17cc05f4236b04004238215b822980454422aa1130101e888608f111cb08031092191d040145a7a24d81d1c115f235f04004238210f010f4114a194c323a08e28a3e431aa1428142c299a0be80b26030222af921a21c46147c8a3a062382fe865b4225c101e854402340426825505ba84c321309095246a6080291c502548414831aa35ed202291bf435f0327c83d42d3d0c6a8d7b436023619202286be03608361c170c0710071d01c200b748c0745fd0c8e8200a28f9169e893703b2a1370260425bc20a430b8329428f90eca84dc20d50a3e431aa36790da086be06c381c040e3c05a443300c8e8238244cd08e4465a0cd234ea0800917f0407a151008d004490213219b50cdc8cde466fa19900ccc0ccf0334819c81a6c06aa08bc2353808a88a9f42cd1027831a2331d199c913843320333c186e455e08e0863447ff819c419ce0d2f035c0115108a4863c4222a32e80c1a0511062ba29391ace86b64248019900cd206a40354834e8204e2a7e08e286d946db21af80d820d9e070310b8849f84be86b381ae00c788cba228304f24278a1488137486100c53065c20e90b760b75056e044b045483570b97820022d39199c068506ab0203d097c84a216bf060d18af0656191d06e513df0d7f06d3849485afa333c6ab429d85afc30785afc331d21868664032e0359c62b415b80a821129444b011510aa08ce74667869c862389ef88360d078200211c10adc054102a8234d90d38866406678331c0cf20ce70407a11e1110c11560d0a8ccf19cf045003122279c113c12520bb225ee147c8635428e028ec12ee8c8e46d7a35fc38e418d51c6e072021c506be0e0309d6145d04004407a331d0cc8067521d305a5487c0c66833aa43c80cc80d0f068b813104d3c2338213438190d821c6a08e08ce7067b10eb822204788238219d519dc86640667819e419ce0478422204528200211c111be88de422f022fc119c40ae196c323a20448705435f037ec2c4c1a490ccc06760467846d8603a13010e2486c11b6d0c2f217510930ced04c2420e04c086bf86fc8238a35ed21941b0208e28705470721af80d82070106cf90b882e08c67833a88df821a87dc831a2331d199c866406678359c0d70062a4306863c823104ea846788de884a84848200a2138085215b20802886f20df0d9e46cfa1af80d8206d903601073861784ea821a87d98200a2d3d0e208711435f035fc1af60705037e010510b748be6053f0aba8380a381d0d7c06c2038283898843c19e119ac35ba20f028fa17cc16ea0ccc1a4a1474299a169e8ad742b5211380ba01526169e8be602ad016e90ba015aa2044301e08e28a3e46cf01c1409089022024b02c9c180e85a4471321b08703c1c042d242cdc64741258164e169208da86640ceb0cba0c7904014260213090838086e0829062c0b1304f243320d27830a05898200a2d3d08a00936049b82058081c0439098304014238a21fc08822b5e08e28fff039b01d58242441580f0a07650826078685a7a2f380bc4077007c705ba82fc815b8563c4080207e10220c090b4f42f082eec2dd428f90ffc0fff04db813700f208f0642652263d127e17c20e0a8e0e435f01b040e020d9f071d10198200211c11ffc077607bb81f300fcc40ae0800847047ff81dc40f700f8f023c2203d19ec8ccf199d0b4e454b829d815f6861d16bf0b4f42ef10078388238990d7c06c206cf038dc1c0e0471431aa16950b4c8b2605938323916741212169e8d7b46c321af81b0e0710038401811180c85cc02f105ba8200211c1198e06790407a3d9c0f9211e2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21765 25860 == neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21765 25860 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 27 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 65, 79, 85, 87, 152, 174, 212, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b32 b39 b42 b43 b76 b87 b106 b107
