import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087318147)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 37935634227203)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 110511187370119) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43432789794823))) (.fork (.fork (leaf 43433863667727) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 18143082831881)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 46732801187861)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 47830836371463) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236565) (leaf 15944730714125)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 35736342749201) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875364007) (leaf 127005338427527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217))) (.fork (.fork (leaf 57727112241189) (leaf 31338833174537)) (.fork (leaf 57727112241161) (.fork (leaf 57727112224777) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 1400875) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304007577765) (leaf 130304007577741))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524477583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 105015105904783) (leaf 131404458745999))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325255864341) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 134702859460773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135802505322663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356146207) (leaf 69823350956079)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 56630687899719) (leaf 56630687948871)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 40136939708425) (leaf 48933166948361)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 114912455614661) (leaf 128107132035271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107132035209)) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59928551710733) (.fork (leaf 51132727140421) (leaf 59928820162629)))) (.fork (.fork (leaf 59929625501773) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (.fork (leaf 130306155323533) (leaf 130305886822541)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 61028197556239) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 123709085556937))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327672078421)) (.fork (leaf 64327403610181) (.fork (leaf 64327403610133) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65427317923927) (leaf 65426915254343)) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144474900589715786290544798)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7181492323) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 134705544192197) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004750229731) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 70926084202605)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 69826975162455)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4325661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4358447)) (.fork (leaf 4210995) (leaf 4276531))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4227405))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4342095))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4342105) (leaf 4243805)) (.fork (leaf 4211039) (leaf 4260191))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4325757)))) (.fork (.fork (leaf 4211071) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (leaf 4456855))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4489661) (leaf 4555197)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (leaf 4456919))) (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461))))) (.fork (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (leaf 4456953))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 286731)) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (leaf 1925131))) (.fork (.fork (leaf 1138795) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 876579) (leaf 1925155))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 942115)) (.fork (leaf 1990691) (leaf 1335411))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 117659287601196)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 136351522422836)) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 13422362683) (leaf 14227767355)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (leaf 1532011))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661971955796)))) (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 14362239062)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91711d0826044b931f13041e87ef418720ba50fac87d025d930c01045887db415260b2d0fb8837641592085d04c082c4c18b60b63052d8225c10a53f4995a485e6c180e1ea71c408f52256930a3b0483830c410713d49860087db41b121f89056c4e5263f3a1f4094a4c22c43eda0c070f538285c16da08930fb8821741bb132498600822c43eda0d8905c487e243d9e08e3061c8241c160e179b052d8301c77421f71056c4ce26164a0a8091c4c324c2e6626c096c4c2ecc133535898b8985f643db139898719831b253130dad04294c62611620ccd1f848a8242d060d3b0b9d87cec117634410bcd8296c12b60b5b0b8b8ee842ece0b1712844fc262d060cbb04dd85e6c16b61ea705b38285c192e0d6d05b68942618fa3c089c84c22c4119a0a1506a387d1c2f36095b065d87cec541317310598825446be13c0985498224c3e2608d31c04c30cc10a52809849282f926013091b0709480262e36086905d98262a6fe30c010fcd8281c13020e41052082b627be316c30bf64b7c6165a08529af8c274418e125f18b55831cc185529f184f58210a63e30d9d0fb5823ac17661fb30b8d827ac65212af18434831cc171522f18f9883824141217b09a78c296c520124f1869d85e6c120d28f19a2082cc261e308010bb68324c3f16096b0bf68eb0416fa243105f448dc62eda0c930f3e825f41b0525718b6182ed272e3082b0635820b418a921718f618352466612e719d408286a6ce30a0504188302274e30bad06384a9c611620a9305028381418e2085304dd82d6c192d28718bcd85c5a60e31fb30425481c63dfa0b929fd8c21a41b0637b195408362a4f6316fd05c94eec6180e0a070bcd8216c1976171706c38c90443a139b18f698214a536316fd0ba94c6c61002272105404fac61002176d0be287f143e060a110fc18da042da93cb18fcc828e259630b9b062d85e6c14b61ea7044b8fe0241630ca91d004fcc65aa20b929798c324c17260e630f8d87ecc183533318489836741c361fb304754d4c63f66082a9298c324c2e063ac1165082e4a42631f8b04b58eb0417d1363185d987baa4c63176d0b4e82a74646309131118c804410853c318fcd8216c1c75343185d9823ca48631ec104f44e0c619260c8b0f4582ecc14e61eeb064d8ca424fa30bb306454ef4618e209c517d0832ea47a30c93070587c6c17260b7904bc85d2253a3201104894c74614b60c5a90e8cb00413893ed18649836cc10e60bb306398286c49a2089b1b484f34617660db29668c2e4c1b461fd29268c5db43dd60a1b06c1823741c253f518bb68324c6aa20d83046e8380c66a30e1305c98286c5aa30bb30b8d4d54619261eeb06f582ecc18e6171b048d82e4c1b460e129328c324c1b66087305d9831cc3dd60a1b044d8360c70a30e1306e982e4a60a3179906ac4814612263f91864e85fb25f231ff90b818360c77230be90f758ce4617661f8a91c8c324c11e60cf3057982ecc18e61e730b8d837ac16360d831b48c384c12260da31548c294c1725329186c185c0c17253c91846182e4a59231f6d052e8c842492317bd05de85afa51230801071087c8415013f11871f87cdc17fe092f0baf827fc101e16bf1608833ba5a230c010fb687a942d4a09810b8e85f043f82091505ee87c6411320d990b544c84612ba1ed29108c2b2419920df89608c28d47021341184b585fb2482317bd1c08cd304458128118bf68c0461766096a9008ced8412353fe18bd185fb25fc30cc304894df862f6a27e195f08386a77c30bb3050d4af863f660aaa99f0c2a4c2d0637209ef0c5ff43da52de1852d8d7862d760c7092f0c296c2e7539e18fb685f7417ba0d3290f0cec042e6208590b6c833424dc30a93065d826ec2f360b5b04c387a9c192e09c505b6835b4125a2c609070c2ecc18e6096b06f589d865b0217ec9db0c31cc1bd52b619140831c266c308b1054985aec170e0da7044b8ee8418e20d6d040485eb4138a16d3042949986170e09c49d30c32a417d12a6186828214a64c323a1052d8ee8278c3093304e24b186126608529a30c22c4152617ad04048214c138a171717d0c5e6c130d37a1852d8369a4f4317ad04294ee861b4e0897160082db247431f6d06338245c2e3a25a18b8985f74112529a185bc85d4a63430d250fca486861926238113608210a6d431f31064982e4c15361e7305f987d842f612ca185b5831cc113524a184bc83962714308b10549832ec3f7617171c104bc862f361ea69b90c7d4c100527218bb68324c1b6625211a6048c862eda0c930b798ad044a430bb30f3e825f4720131218fb682e7418ba08929710c7fe413d1362191c087e0c63820a850f8d8326c3f660a73042587a2c6501382186388214c60430dd10582830227f8308011a0087cc26f8308010580834dc7b812bc1842d8281a6783179b11e0c2e6c13013dc18bb68324c6382097d1d608ae04172531c18bb68324c17061f830f3e89b063e660b929d60c5db41926097d152048b0610020ca1069082a026983176d0649836cc10e6167305d9831cc3ce61eeb044d85dac7c812b418bb68324c2de609f305f982ecc18e61e730f7582dac15363e4191c082e4c3e662b810fc18a9061a0617ec9920c22c416121f0906384b1063e061f829a20c34ec2e76179b052d85c5c1b4e3f819600835b25f030d230b8e4de063e620c9306d882e4a57031f33047e8210a470317330b8187e0a5b030cfd04214d606166217310be88a6062ea2098098c0c7c0c14220b830f6a8da063dd60bb304954ea06176609aa9540c7ecc13d532818654827a24503179b065d4f2062fda0a810bb5879cc2ce538818fb882db251030cfd05c14c2062f360a5b05cd85cec6e0309810be882cc276030c01062d85cec13020bd105984b40612560bb30fe5494062f360b9a9c80c7bac1705290186008316c2e760b310b9882f444c030b5104c04e80615321ee89500c7fe42e0617e89100c5e641cb13c018b4c836a25803300105494d006150217b10439831cc13e53001855987acc10a5) (ReplayFast.packedGroup 6 0x8bb0bcd8216c14b6095b05ad825ec2ef609070b8b8265c2db60bbb057d8281c11ce169705c385d9c162e09c5195a836641cde1ea906148dad410a60b630b8987c4c187209390f9e831f43eb20ad10fe888c841c6a16df0bd888bc43ffa09110bfc82ab419d209f106b08e514101536b5849182cb43da60a6906ec4cad61526168306578bcd416c60853049182cb43da616f104aa8300a5e6b0a930b4185c4c3e261f43049187cf410a609d3189a85bc417c20e35063e4c4d6192609cd0536834cc13fa0a0305c187bac13d60bb30fd985c6c2d36238914d082e4a506b08b10fb682a4c2d06250518ca834b419e20b2d071687dc414da339512428d9a414b61f7b0b7d85fec170e09c706738225c172e09c50ffe8214c1a6624551daa85cc41a7608bb0bcd82d6c3f4e0b170b8e8e7843e253b558fb685a0c17320883040c824d42e3a1fa704338299c2f36085b04ad8285c1c760d07071387f1c3e2609390b9a87f941a1a0c30922ac30043eda0d990f548d3e419d2171d0fa48399c13020b5b06ad4ce5618021f6d05c487e2450523d4907188d1e4180d3195860087db4662a0c8905c485e243f120a570b5b82d3c3e9e082f07178387450520e3118ec8296c2ff60b8704e28e5e42d0626d905cc4cc5618021f6d05498f794142e0e17048b89be42f36085b052d82e6c1bb6177b04fd87e9c2e2e0bbb050385fec170e0da704c085c74138a096d046885bc41c820dd904918214c1c660b111ff44f79618022f2513728254452021731052d834ec2f76179b1d9c88f024dcb0c01054985a0c6aca0e351a3285c4c3e2609230b918be1414b617bb04e38369c112e3b3904b68214c13020dad05cd8c5146f4935659f328921468ca0923044987f944f493e658b4185c4c3e2609230b918be1414b609c713d287f94126934658fb685a0c3ec624850b8e8248c3f4e08931bd2c5e6c434927a58fb685a0c594a3ea50fb1892142e3a09230fd38224c2f36081510d2c2d9c18f93ea58b4185c4c3e2609230b91820545f0a0935052d8271a594b16831c9c8d2e45af20a5b0f898271c3f7a09349792c30043eda0a9313828248c2e4624850f8987cf45f0a0a5b0bdd8271c1b4e089704b68214c1b5a31450b8e87e9c10ce0e670bcd8216c16b60d3b071d8341c1ab6098106c0823442de2173106b0830c4127209c912e288b146b8b1ea10f87497161002176d054487a24141e178f0f9c827f43e5217a90b8587ecc1b1522c59a628f3163d42088e9662c7a84131d34c594628c314718b1ea1042b4a3163d4208b69862c7a84121e09fd19a28311445e208431b1885bca668b080104908ff0415020c1106d98e51615220bb304b94c51618021f6d0fde820f4408a098105cd87e6c2f36085b069d838ec1a0e0c39049c823642e620c309022c5a0c11a2353897c2c30043eda0a93062d824ec160e17c704938319c520209810b9a85c7411a21fbd041e87f7412720c310686836b410a617170bcd836ec3d8e2d389242c7db415260b630fb18214c2e3a08971b82c296c18cd270591d085c4c14b60b63047185a9c1b4e35058636825b24a0b1f6d0ff683074164626050b8982d8c595238049302c3004142e0e170bcd8216c17360a0704c0823447b313805860087db41526089318908217473f20981046883764180e0e070bcd8296c2e2e1e971cd84e7e615260b9b062d85e6c14b60a97044b8e6c24df30c01050b8385c2f36085b05cd82eec4e7134f98600822c4152616830696833c4165a0a6d042987ff473c20ce90f8987d2467820a1696bcc2d8c3ec62ca91a5c4e5e618021f6d06c482e242f121f8918ec8296c170e09c506cc8213c60f20a171a3cc5e6c120e2b490471830e260f30a930b7d8339c112e35b905b18238c10a62b49049185e6c180e16d89adcc22c42d0617130f89830e412461f3d04838e0442f360ccf0603838d47a921ffd05b8833a269730c010fb68e4e42e3a0a5b073385eec16b60d5b139cc2604767308d10b7085bc266730e2d05368f4e62e6a0d0c969cc5a0c6a7316f10f70824d272730c010fb682a4c2d060c5b046d824ec160e17c704938319c122e23a104c085c7412461723046887d8c2e6a1f13041e87ef4187209390fac830c43e820d0d0f70836b4126a0853143887b1a63b3093b0583820e4187208e3061849b66152616830bed82fec1b4e09e70588825b411320e3306414a366180208b10fb688d6417121f8919248a0a43eea0e311fa448d6618021f6d1b2c83094144a081d050e8b96442b31ea106474f966137a17ec972cce424631136598600822c415262da90bc982d8c54d209cd0696833c41c5a1f7116cc82c8c2e262949070b85e6c10b60b9b0503826047b330ac906ec4b66618021f6d054985a0c6cd20a5b0bed87dec2df60bfb0bfd82e1c1b4e0ce704e2835b43ffa0c9906d6838cc16223be9188c85cc41a760b3b045d85e6c10b60b5b05cd8241c3eb60847058b826044b921712988cc30043eda3fe906cc87aa419d21f4904c082e6c3f36179b042d8285c1c760d070f89830c4107a09389ff4c5a0c2d520b990be48226277d30c010fb685c743f4e0867073385e6c10b60b5b0bad834ec142e0e3b06bd8341c1ab617310b8987c4c13020c310f9e824e414721f59061487d041b320e250f5089da26ed30db3144849da63e1e1e8f04c78243c186a08e104fe831543f96082b05d987ecc2e3609eb1734c8e24108536698fb68319c6f92171c9534c7db477420b6d052d87a9c12760b0706338245c5202179b0b8987c4c132e0b230b8e820f473c2093906d6830c25b530a9319948b2a477420b6d1d148296c3d4e09a705918245c2f36085b189085c5c2d2e39b09654c7db415260b2d042985c5c112e179b052d8301c142e0c670b8e82c8c5d913329845887db415261fed0fb18e8a41a5a0cf10596838b43ee208531be4898a614b608969d14c2a4c77420b6d052d87a9c4742179b04918e0a62e2e08529414c383c12a217311ea48bf2657820b3a9be4c30043eda0c5b046d82c1c188e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3be104b54888e3e620c93043c85e626847176d057988e443ce608dd058d8384a7f870bc91fa14bf0e2eda0c930479833cc15e60bb30639879cc12d60deb058d8bd0c1c2529c3840087cc43d22099104984bb0e2f6e0ab90fdb49b0e175a2d8c9d61c5db41926096b0b8d8c50a79870aa105404b30e10021f310f48836441cb128c38f61893726187214305c94830e5e420cba9fa1c7a643e512f4386e98368c7f220d829da1c5db419260a5304618d7b41b052d43854985c5c132e2c829ca1cd8b4175a2cb098a1cf2442fd921438bb68244c1c261ec306d185fb274870b2d0f694a90e630621830fc74890e15260b87044b8cc0c13892443842982c1413892843864985bcc17e60bb30f3987bac14360a9b1c2887e0a67073503064948e0e19260b5304a98c8c26b070deb0fc14960e2e320919071e8320a63070c0507274860e19261f8b0b8d8b5726d0709fd114149a0e2e363a839b1887e0a550717dd0b8e4ca0e56ba171a9141c210c6f620ba89641c34cc10a5348385d182e4a49070a93069d85cec2f360a5b0fdd85c5c170e0c0904e285eb466071ef9042948c0e4eba253d1afe4b40e3d3231029a81c7bac1436084305298244a62070bd515014840e112e3e0396f88ee825c071f3105fc8857458ba17b09501c7ca464070c93058587c2c11160bb30639829cc2e360deb068d87e0c5ffb084304898384c1ba62a9095fec22c415260af104fc8b7f65312096c9afec22c419260a93045c8b6f4189e39dd1c3e82cc41a76173b0bcd8296c19761fbb0ffd8241c3fce171706d3831c43f321ef104828e9b454fa16cf05d6825b418120a2d0ff08214c13a60b930b8d82a6c17661e7304b982fcc45e236a105484a9f619261f750727828e442da09a304e98cd4270fb0c0104588f7746b3a0c71065d85aec2f360a5b069d8316c2e622ddd04c04b6f6180208b1195e8f7746b3a0c71065d85aec2f360a5b069d8316c4c021730995ec22c415260b31069d85cec2f360a5b065d85c5c170e0c710f7882414138a08f9057c85e3c10a609d311ce8f2741085253d86a6823342e9a16cf046782b3c1172311d04898330c124a21dc991ec214412a20c4f0b9c8d372687b0c010549835346c5a0981072885cc4665a0d3b1a2082cb42f360dad1c1448f7611f209c49eeec2f441c9d2ddd842885d4469ba0ace9ceec2b0c66ba28dd04894877619260a6505f28272c17960bb3063985c6c1bd60b93166ec2c0c3f0534dd84e18937612260b59146ec386c61bb1fb306a548376180217c104e087c626ebb16fd042149d763f1e0c351aae4ad761766094a99aec5ce41586097904ac4b57662ba0b929aaecb1041bd60c730f858f17262bb1703171048576192608110f7487e2c10960bb30fd987bac3e363f9c9e2ec22e43e512c5d864985bcc17e60bb30f3987bac15363f9d842188e044f61379d860082cc42e621ed113004ce761012259c91cec29e411f22b1d0bc74d67613a20e4e92cec22c415260bf1058282cc41a76173b0bcd8296c2e2e0da7194ec214c453b0a2d04b64f2763e620c930f7e82e4c2e360a9b05d9879cc13160bf30bd885d841af20da8958ec7cc43dd609eb05d987ecc2de60d8b0bd885d847801311d868d829cc11161f28970ec5e14110a0a9104b982dcc2ee6320d05d9831cc3ce61f8b04b585c6c12360beb05f48df042eda0ba307018fe443fc533ed86f58e7b418e60ba318044d7b611ba17ec92f6c21742e3939ed864987bac1bd60bb3063985c6c12362fe105c94ebb64eda0c009576cb6b43dd532ed8bb6836cc2ce60bb30f398272c3dd6176b05f28210c153a17ec97b6c79cc6edb1773054849db63e2e236d044b4adb63dd6339106f448db610b60a5b043d8316c1302396d8f68834441811316d977a85fb242db1f6d04e8828e410720d3d0f714e9b610021f310bb682a2413120ab704a78313c159e173904e18244c14360e1b05d987ecc2de60d4b0bd88314416b13dad850d8b6b617660db31160496b63d4623a09cd6c36346c1929ad8bd382d6c2f0d21ad8b5c8327a7d5b0bf104e24bab611720b39060f49ab63eda0a150fee83452655b3e2d060048ab61a7e168d059f4b2b611620b9b062d85e6c14b60d3b0f5385aec2e62204d05b649cb616d208e91596c39743ff9332d8b988978477413d2d8600823342e620b3106b682d0414620e0d050a4f8b614820d4105b44d8b611620a93062d8b2c414b60dad0b5d8225c77422df106384e0b6100216a114264c0b61b421f5e9016c322c3f1620b097e6c7cc4192617b90baf822cc148933cd84008248411420a8096e6cc234691935cd98088d2324b9b0859056c4e7361a76173b045d85e6c14b60b5b0fd385c5c1b4e0b1714c64cb3611c222cd84fe87ea2799b0d470ba387d1c2f360a5b04ad87e9c2e2e0da7068b8a6326e9b0a350faf49d36113623889da6c36cc10e6167305d9831cc3ce61eeb044d85dac4712276098a6c5db412e6320d05d9833f46821264d84be82e0a749b1f6d06ad8fe3416b6087d0fde8d1361cce171c9226c29241751384d848185fb2509b172105404c1362d920ad89026c7dc418e13f8d85cd8316c5962179b052d8285c112e3c091dd04f6362f7a0d7696c6c31c41b5a2df092c6c59cc1501398d914682002531b1f6d0fa682db41ada3c091b46c7ef410fa171c9d46c2c8c2e392a8d866682d442e61228d86d98c3c415012c8d8fb185c72691b176d055e8f962711b1e731446c5dac2fd9308d8f3985daa411b0ba1045b4fc361926096b05b582ecc18e61eeb044d88e0440e221a09686c5db419261e7d04be85e0a521b0c9d04214c4365dea176d0f5e832f42fd9360d8bbb8375c70220d6e9506c7c0c18dd320d84b985dcc17661e730b8d82fac5cd1380d858a82d52501b28d906ea87a6418021f6d141a83714163a16d70f3b85d3c2d3e1fdf051f87a04103a0a1d197a8856243eb23891f7acb54413952ef58bb5879cc2ce622c09d7ac214c55eb0b2d1a824cbd63e620a930b41825442e620d3b059d85cec3e76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97d06be827fc170608b30f75827ac1bd60bb30fd9831cc1b66082b05e58200473b609e51d754e76e10020be504208efca43b73b1b10ad822cc6cb622db044d831cc10e6382c916dc836c2eda0c931fad823741c060b9305298f56a41b72f5b1fadcd66c70592f5b8bb68324c5ab608fd064e82e4c1ba63d5b96e587f8a5ab7176d0bf685dac3ce616731c164c56e65da382c90adc5efc48b60cfd1b2dce0b44cb70db3043982ecc18e61eeb13a68210a58b7089b0bb58854a48b7176d1f4d8b66c2fda096b05b582ecc18e61eeb044d88e2467371f8306498f66e2dfa3ca296cdc39947335359b86d98ac6c10e5399b8b7e8249417ca314b148d4fa6e2eda349b11c485c6c11360bb3063987bac16d62c9b9c2682e0a6937176d042187bac1bd60bb30639825ac179617ed138dc399450113b1b845a8e86a56370bb3063987bac1136261a968dc5fb416d6251b86398226c7945291b84e582f2c17660c730b8d837ac4c3723890fc14e86e1002176d17a58f0ac45d623890b8d87c6c11360bb30fd9831cc13961fcb0f75834ac10e60b6b18f585fb412060e6505c182f94112a08411af94c7ae10020cfd069282e0c17ca1f551d75c5b043f2a0b81054048bae1002176d0649892ac7b5608430f75827ac1bd60bb30fd9831cc1b660a4b0495825ac15d6171b06a5820ac18d608eb0ff582f2c17260b03183585fb41a4a0be50b6082a04170217810fc0831541b3a25cb110087f0a60d7080106498399417ca0841054083304158209d505e9837727b5708011b558240c3f060deb063982f2c1cca0be504208c02a6d57176d06498b2cc19fa0b930bf6825ac17661eeb166e492ae545616fd040085db4192608430f75827ac1bd60bb30fd9831cc1b66096b0415823ac179617ed069282f942d820a8105c087e0418aa0e5306ce4a8ae12061f8311b187baa785708b31c158fb447059242b9aa889b8a7057176d06498f32c6396169315e58df2e2fda2ca31d41825aa5797176d1ae58327412262dcb91b18286a6b9726511c164972e3e621fff04b8820b26397176d064982e4c67060bb304b58eb0c2fda091310088ae027997176d0b8d8226c17660c730f758286c16d6205104214bd2e2f0a1f85044285a1411723a4a99a5c22c4145a0af904b68ccb4138a0a051419831c26297176d0649833741c060be51f7a82e4a749708010bb68b42c170208410fc08ca2c3f061eeb04f5837ac17661fb30639825ac1036171b04cd820ac11d60bcb05f28399414ca17ed067e8324c1b3a31a1062a85d541ca60b93053187f4a6517090305818dc2c108609eb06f587ecc18e6082b05e582f943eaa1f949b85c5db456160cfd0bf64ac2e19260b6b06398226c4f612d0b9c858272c6d660bca9c85c20041172240b05f285b0415020db30439859cc17660c730f3987bac1136176b18a94902e13ca0d251cf98c02e192616fd044a8efcc6fe7090305818eeca77e708010fc187bac17660db304958d7ce15020cc10b6a4e7ce1002176d042187bac13d60bb30fd9836cc2de6092b04b582bac1036171b0bf987fac2d360a810bf6833041582090306ee87cc4192616d504ea832543e2a0bd305c985d4c10460a590631835c4155a17b09739c27c42f613673860087db42e620d3b059d85cec2f36085b052d82e6c3f4e1f5b0f8382e1c1302171d04e2888443e813bb3965982e4a57671f39045c82e3a4767176d06498f6b455da0913042187e0c14a60c9d16514face1436091b1b59c2ecc18e6096b0b8d837ac62a522b39aa88f2ce12061f829659c5db42e36089b05d9831cc3dd60b6b13b04fcce18021f6d054985a0c130220dd0be0827042efa09190b5487be410a60e3317194c4ce2d062e329099c5a0c6c662e339619825b26c6708b10fb685a0c2f5a1ff1112185aa44b052c338616824d268671719068c8370416212833854985a0c6ea61f350406836b43fea0c0d15fe8b4e410a616f104e2824d418a60e550bba87c8c19462ad306978293c116608b919b14ab4e18021f6d0b41826042e3a1f99053e8834c2e0a0829071c4834e3f920c21070c85cf26ea70c010fb6835d412ea095d12a985bc412820e550bd24954e15260cd3067c82a8a62a71f8310a9c5db419260b03048182e4c570217ec9529c22c457260c71065d826ec2f360b5b0f538325c16da0d6d130982a4a5f2717d106364de4e11620a1712c98ad8257270c01062d85cec166217310f688a6024b2708b1048b82c5c14b60b5b06d3822ec1ada17f105984ea4e18020a410668830b41bc13c938458833ec15f6179b042d832ec16760d8706388bc4e7d5a0b309b89ce2042e612713845882dc419e2173105b68de842e752d139289886b4171d25138f5c836e42e1d291384928884c17ca1f3305e58ed84582526138516859d410a60c330b894884e14ca341310ee4b04e6eba21dc9a09c87d417c92413864987bac1bd60bb3063985c6c12360b9304898384c158635e3047c822bc73c61eae9af1c7bbc17de39e38bd18eb0a53c7176d04fe88a0c10861e9d140887baa4dc72ca30fc14eb8e2eda0c9305218390c17fe0a130459888c249c708b31cf68210a51c70b2f0457836bc175e17af05ea8270c1166216304894cd8e5d462ba291b1cf34470593d638b54827ec2dce258292b1c216c3f353963855489f443dd531638f5185c4a42c7176d050d8246c17660c7304b5837ac64c708430fc1833f470992c63866f82d343ebd24638bb68fe8c12260e130f618ff827f47176d0b5e822f42fd927a394e1822da77470aa90fd44ae8e750623a299d1c216c2d2d23a3864985c6c4a460b93048d82c0c18e6358298d1c7a9c16d921a385d182c7a7d4709f91d214ba8e19262ca30f618244c143632a385d985c6c79470b0305c94b28e2eda0c931d9182e4c2e36089b05d9831cc14360b6b1af68384a7647176d06498380c1ba617ed19118384a6a470dcd0ba94948e1926096b0b8d8c30a624708010f9887a441b220d589b11c244c51ba0d589d11cc7c419252a238b9c8384a6447) (ReplayFast.packedGroup 6 0x8010f988298412c216d49457c813412d930af86d687d9411193f2f8446824e410420ae49397c2a4c170e0da7044b8271458c2096c9697c368413ad352f8b988873c1661392f8ba882d443d45312f8600822c418e20a310728838ec4ac609809517c7db41a7608bb0bcd82d6c3f4e0b171ff34e0be3eda0b9b06ad85e6c16b60a1707338ff9a4f9f176d064985fb412d60d6b05d987ecc3dd60c1b0fc18374c10c531cf84e88d23a439f0c01045885f44791d36cf9a47826024d9f0c01045882a4c509e0e351ea7826043da217d106388a33e3ee2177104b6827145e9f093306364dd3e78c2096c93a7c22ec749e0b5b0fde82c5c3e253d4f845882a4c2e620b310ba88394418e20bf10bf88271412da264f8b6987cb2749f1f6d069d822ec2f360b5b0fd382c5c2e3a087d0f894a13e116239cd156b4813e3eda0b9b06ad85e6c16b60a1707338da343e25238f9acd8cf327b1f0917140b87ef43e25258f8600822c42e2e0897064b85e6c14b60b5b069d8316c1376173105988f23e13020dd11a47c394418e1248f8458832ec74e238a09847c22c417360c5b0bcd8296c1a7616bb0b9882cc41aa20dd106384b43e10021f310fff87a4413220d9105c8826c42d6e08f7057b827dc2fee0e010b588ab9c1aee36f713bb834e4601d280f8b5c87eda601f176d18fb8a7dc11ba1f8306f5831cc12361fb70f5c82ae4101e17b7121582b0c122529f79ddb887da63ef3ef710fbcb59c101d3ef79dc3888c41c2536f78fa683934169a08cd040787ddc2eee08b7065c8eedc48562bb719f68384c10860e1b15f089d9a4eef23b704d98b004101e1717044b85e6c14b60d3b1e3b82cc46cee3bb7153b8b9de7d660e129b3bc5ce43f6e29010bdb4a9de2f461fb70fe887dda78ef08b7065c8facc1c262bb71ddb8d08c48560da319c182ecc10362e169ddbcf61c19252bb78bd182e8c547523b78bb68f79c3f061eeb04f5837ac17661fb306398322c3f16092b04d5829ac12d60aeb040d85c6c13360d8b0b4d833cc123617ed0bae8f35c4e6e35169b9bcb0dc3eed273786498b0dc3eee2a3705c98314c746e080f0fdb82a4c11c63f47140b8319414b62827044b8a622746f08b907094a8de19261693121b8d0dc101d2c3786b282fd2686f08b91159490de1162322706328975c3fa60bf90fdb8238c504e281705d68296c2d760b8706d38225c7a2d25d784568a09c3f6d29d786008f334739a0a15059885cc416823ad78be88260255af17311dd087dc466c13cd78bb68324c134616dd1a8b8dd5c742e251705c98314c5d2d37578649838d464ae0bd30fd18368c3f6e09d5040782844502e0bb705548296c180a312705c3827141b6e0a7919664c95e11620c93054982e4c18a616fd174b85e8c13ea080f0fdb822b4502e0a5b05c385c9c1b4e089704b68214c139a0e0504e2829e415e217531c3387cb25d2f1fff0fbb826b413aa1fe1050882edc512e0a5b0b9d82cc43fa21fb6944bc22c4152616bb063d82e1c1b4e08970429834141b5a30211e8bc271457fa0c709a8bc9f9c116d25178bd1827d4101e08ad140b8de841ad92e178631832e4121227a29d0bc2a4c13a60da304078a05c14b608971dd08b7c466c128178fb68319c122e3fe78b8e87c4c2f3a171293f3c24243e7227a295f3c5c7467cf179b0fd348f9e12120a909ef3c5db463ce08430f7582ecc12d6384c98f3c5db416063ae7044d831cc16d6384c9d73c9ec419252ae78bb687b947f0e080f04d988d9c49cf17ed04b582dac17660c730f758226c6ecf339b042149d9e19260d530529836d266cf0db9104648d9e2eba356716b3c7ae43f6d356791e38210c3dd609eb06f582ecc3f660c73064587e2c13560aeb040d85c6c1a961f0b05e58240c60cd3867955387d0c2e253067864988234199a0e6505f2824942eee37270fbb827d4798e0bf5045682e4c13461fb7111385edc12f22aa70b8987d0c16720d589553c22c4142e0917058b85e6c14b60b5b065d8369c1176096d0598838b46be137278fba8b89c644e176d04d187b74444e1f290bdb831241b6e0ca91893c7edc18c609d31d234b89e1a520b3906ee85edc134622269913cfd1c3f6d22278b9187d442e261731058b82d6c11752827847187f44404f088d05988289c6f8f179b069d49f1e2fa20dd11a1e831c2678f37a104b648f1e192616fd04818a46c3f061eeb05d9824ac13560aeb0b8d82e4c798e1f7704a688234698e1fb69e63c25943f460bf49a63c324c1cca0be51fa382f4c112a0cd49fa3c7db41bba0bf504e487ddc11c61fd10598834ec1176179b05ad87fec120e1fa7058b838e42e3a1713059187e62748f176d064987b743f4617d304f487ddc176e1fd1060282cc44bc222429fc3ce21c527608b90b7e890aa770f0c93069c8c80c6b0e3d87951d85a4c40f535878bb68324c485623830f7e8294c12260e1b048d87ecc18e60e0b06a5837ac1ab21f830ba482b743e5138878bb68210c3dd60deb05d9831cc12d6091b0bf68d41c1a720913121582b0c5d853507845c8a3ea4a0f0c93147d8a8ec13a61693103d8facc1c26091305d185b0c3d861f770fdb85ddc2f6e0a4d054982684116e1fd10fa88a40416620a5b069d82cec3e7616bb0bdd87a1c170e09c706d38225c2f36085b04ad8214c17360cdb0ffd8241c178e1fa706b38211c184e0be70bb38cd2a51f7176d0649823b448561693062985bf41526168304218938c1bd6177706398246c1c2609130bd182b0c3f6e1f770bdb829342e2a09a1045b87f4452020a5b04e38225c10a60dad049a8a3c240f737cb0bb64feee10021f310bb6888ec18c20a6104b0828dc3e6e08b3185d823b45976084304f5837ac3f660c7304158246c11720c9312158244c1ca60854965dc324c1172242b05298a2ee7d660912985dce4ec10861eeb06f582ecc18e6092b048d822e419262a3b07098374c17a61ed49c9dc33f45277176d0bf6825ac17661eeb0fc1822e467062ca2951dcf32c6395323b844d82e4a4477176d06498876c3cfa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1677054f82f7c107e5f20a170c5db41926576105218350c1b260d3705fb87a4c75c609130fbe8286c1c360bb30fd9836cc119609fd05d7904843ef25ec0abb0dc5843e620c930bdc831e418be79610b7889cbc42c609130fa19f0843da616ef06ec8212412d245619b4187cbaf2c30a9305968214c1c0a0a1eb8b0c20043e62176d06499d18412fa0d7d051b87bdc46e21eeb05f582ecc3ce60db30b79824ac2ee617b1117883044152216d505b095d02e8c3176d05499c184165a085304e98a8ec11da4040b830c5bc44e5e0d610629895fc4c626fa18fff833f4108609eb0fd98facc10560c6b0489831542d86082ca9d0c200418020a930fff8203c2ebe0bff04ff82bfc3e6e0e3f1adf83754133235af0b8a8a77c6ffe68a10b78825b44e5e740106b085b8412660c6d06298268c5b5e09810be88bffc19fa08c10fb287e0c6b360a810f86827ac114a17350fd9822d472e168a1845887db42d060b2d067896884565a0b68af90c2a4ce6420b2d07168214c19be09d3127187df413fa5a2104575cc863e6216f113978358418a628430bd8964843efa1ed30fa18244c45e27120ac90c210c3f2a49219a98827aae243091b063982dcc79bd4121840083004b44216f10b708260411820a810bc087e0449b95a21845882a4c165a0cf10429823a41a0a1ea8be10c5db43eda1f4304e187b0c3da60d9f0fbe85dd410862c910f7585c741766175d1a08500862eda0c9304b585c6c13362cd10bf655f063ffe177f047f82bdc3f3e09df04cc987041436091b05d9831cc12d60deb042187e0c19fa0a930fff895fc75820c53153085dbae3830ac30f61895fac3830913070987b0c5b5d5ec1850d8246c17660c730b7982b2c45e20a44bd60c22c43ffe08510728825443ee20d513da085dfc11fe0bcf0fcf8277c15fe17ef04df85ce413860913048d831cc1bd60bd527a05030612f23f5104ca87a542f694f41b3a087a645b0157418b6082a02ce831e9923a0cdd744afd7b41840085db4f9025441362085ce494824541342082f14104a0cdf3aa0c270caa83091313f082ed28a83176d06498290c12860d4305df8244c1c36091b0fd9831cc1a960aab06f583564176a0db50f4285a541b2a0842a520c36fc13860913048d831cc1bd6099911b85b106103e1fef0f779a102a88308010bb682a241312323d05675a10617aa67812b4097e043d32404196878b6bc5ced5f818f4c9de043d8628babbc0c37bc2d8628bab3c0c5db4170a17850b9c85bbc2f6e0b5705778ec0414b60b870b538369c4e5e09c50629896bc180a5a010fba87ebc5b5e0a110476833f4629a2f311c1882a445f2208e1065455a063e620c930bdc821e41b3e16ef04e18d88ae5033fbb069f82cfc67da2d80be40c203c2ebe0bff04ff824bc3e6e0e3f060f85efc3faa1e992040522061b3a17590675829cc2e954081840087cc4dc020bc3067e87c94a202265b042187bac13d60bb30fd985bcc125608ab0555823ac2f6217b505da836741b9a0b35057a85bd416922fff04ea8384415015101867e96804108609793d008a47adc032daf2d00825e42dfa291f04219e8065502169aad00c7cc419262fff0fc187bac176616f30b8d8266c2f62229f05c95d00619260b8706d389cbc138a096d062982fe4115a2fff3000c7e0c7fde3f310f754bffe6fe60c929bffc300415261731069d82cec2e76179b042d8296c17360cdb0bbd8329c2e2e0bbb05c38369c3d5209c5068282864183208530596896bc2de216e104c087d942fa20c209fbfc22c42ee216f90b9885aa41a76179b0bbd48dfe15260da7044b89e8412d9257f92158eeda72ff0a9319cf8b37c4cbe08d30b894b9fe15260d3b069387a9c142e173104b68b0fc2e252c7f845882a4c12da0af10fb8838b4165a09c5150f87a8c10a616c9070289732677f0c0105e885f04163217049adfc2a4c1a76173b1a2085e6c14b609330b8b8f80a6d7f0c01045887db41526173105988394412a21f7106a88260416da3ba105e887a9c14b6179b049d85f9c122e2817065d827ec150e1f1314cf82f74623e17930b82484fe11620b870bc38296c16b6173b0bd38dc4a647f08b10bb882bc466592c3f8469859d43e59243f84588f77c14b6272f0fb8838b42e620b3b045d8216c16b60be7058b8c58a7bbf173b0bf38245c2e623c6f0b894a77e3e6217af04fe8c834108608e10f7582ecc2de632df8bd888bc479bf0c1105484b37e1162375f052d85cec16620bf10bf882714535a096c9bafc22c4170e0da704e28202412d9235f84fe823847f612d5f8f98833bc46421f030bd888bc43f060a110fb08bdb417d5265f84588d1844f3e0a5b0b9d8ae4c16620bf104e28361c2f0e085b05ad82c9c2f4e1f2d04b649e7e15260b87044b8910a673f08b1048b82c5c14b60b5b05c3822ec5e25299f8fb68ba7c2e261fed0f514ba7e1162281715178296c2e621f71139748a7e100a391e9e4fc2a4c10a6349f8b8b883bc3e2d389f84588285c122e0b170bcd8296c16b60b9b065d8329c1b4e08bb0b9882cc43ee2251f90e78d412723f1ead0fe94a47e1b863522988fc30042e620b3110e78c4bc603e09c1058c4a87e11620b3b0b9d8216c14b60afb06d3823a419e2096c980fc30042f820a309ff7c7e0c3fa62d890f7549fbe17360cbb1bce831c267df0c010458837442fa20c71065d85aec2f360a5b069d8316c551a09809b77c22c416620d3b0bcd832ec178e0a27063885cd4175a170c9c77c2eb42e1a087504b6483be2f36085b0f5382a9c6a09276f8600822c4130e0d8705c385e6c10b60a5b05cd832ec17ce173b048b85cc4166217131c97826043da20c7104a88f1be1aa21ea29637c2cc41a76179b0ffd8241c7961306f8b988debc16613faf9bce8254418e137af84588c73c76013baf8ff083022575f173915db4cebe166224f1071c4f6be15062d4296d7cfabc435d35af9fdd85afa4b5f0a930bc98abd2535f09d105e88db3a435f293b13e74fabe2eda08dd0b6e87e0c3dd60bb306d9824ac679a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9305488bffc195a09a306428ffbac05346c93de4500a61c6a09d70f9f9bf26dea233cca7e4d9724116177c985df82a3418fd67c986cf82a34173d7bc9860085a0c126a1ec706e385e6c12b60b9b065382e9c13022f9304b65d72612920b58aae4c27f46cb565c985cd8316c2f360a5b069d87e1c158e0cc70b9887e9416e2380caf64c2a4c10a67809044b9cdc414b63b00a364c7ef4fce17ac98faf8337c151a0adea564c35dc2eee0a8d0fbb58b26d62257d10f4c99322b993213f3a98827141ca235bf0b9859326ac920e510b98834ec1676173b045d85e6c10b60a5b05ad8329c3f4e171705dd85a5c170e09c706d382c5c138a35bf34a494d26152617932b988258c4e5e274f06969d5262d060934aaa4c20043e620c6104b09a84412ad69498fb682a4ce293085305969f924dc92171cbf24c288c62421ed2b724c96bc2ec6274f169c5592611620a933a9883754c56247890bc995cc412c6276f121f8271412a20e05068285cc41a760b3b0b9d85e6c10b60a5b0bbd87fec2cf60afb05038239c4e5e1ea9042c833c41a5a71e1182651e269362175d2e3882b448712738986179cec2a7130e230b919e022871308010f988324ca61217010630829841cc20bb1051b834dce51209d70fde8e27c3e262cb318a68268c3ec6176305489cdc417ae0c853c048314c5ffe420905c95ca26180208b1054995c242fa21fd112c782604e6e2085305cd82d5c2f360d3b053d833ec142e17310f649302416e21f5305748255c2cf25c08ab84c2f5c713e4c0905328a44c1bae0e2d07118f27aa613176d06499b8241bda0e4304a182fdcd2120cbf0fde8e27cf2131f130fb18227ad2135109063f87f44113d5109853282fd41b561fb30bd98e0b2dc130a9335048ec043fa20a5b0b538369c112e3af4b504dcdc4f0120c530f8f87edcf811420986568ffbaf8130a1f36045702618923682b604c387c88114c0992d087db2e813098104b68bc8417354409a5b898022f0130a9337c88214c1aa217171be385cc2c0130c01045882a4cbde208c104c09d9c41736308f0bb185e6cdf22204f069d829ec19f60a170b9887b242e26085105b887d0c3ea60ae90b90834fc13de0aaf0624859e413fa5a0116d787c9491015ef18600965c42ec617d104c082e6c409e179b050b9cbc4dea2382cb978c27bc8ce208010600822c4152617630be887c4c2e26243f04c087ef43ea60b9b04f785e6cdea20d3b053d833ec150217310f6482dc415d20aaf17ff833842cf209fd1fd852dc616720aeeb9b8c2a4c12a21731069d82cec2f36085b0ffd85c5c140e085904298248c3db15971b8b883684c2e20b3eb8b8d79c4123e61718fde8e27cfce36f110f89579c61002221337a88ce22ece30c0104c08f0c414614671840085db412920e491e40529c62eda1eeb04218cf3419fa388d0b39571c618020a930598834ec2e7608bb0bcd8296c16b60b9b05e38289c194e171706d382c5c130208530596825b418da67b18bb19aec42e260e230b9a5aec62ec60ce50f865cec61002176d0b4487a2418ae0ab704a785f3c1c9e3b01052d82e1c138a0c05170187e3a93631f6d0b8e9ce443f4e086706338399c165a179b042d8296c16b60d3b0f5382a9c2d760d5b0b988947c166162b18fb687fb4ae627391051182cb4c962389f0b89592c6b2a231210f698e7e4152e16970f4b85e6c10b60a5b065d87f9c1676306f22a885cc2ae6308b1054985e4c5d3e0a33061982714170e1787052d82d6c2e7617a70b9887dc412d975318600822c43eda0a931389884fc595a09c504c08d6fc2e620b3104a887dc41aa209c105e885f4477420b6d052d87a9c134e1e7b063385f9c182e179b042d85dec13f60a87057d960c43fda2817051982f8ab0631f6d054985c7447421ec912d687d4c15d217930b548cefc187a36beabe8c7ffc2efe08ff041b82bdc179e1f9f04ef87a648ba209c504c382e1c2f360a5b065d85cec60de171ea2e8c300411621fff38c88394412a21f7106a899b44fda31fa7073385e6c16b60d3b06ad9a342cda30a930fea921442f265751286894b42e5a333af0b8254b463ffe5cd10fde836842e7d5cd1860087ffc3e2674d1850b82c5c2f360b5b05cd822ecd1a30981059882f442e3d50d18fff983463ec6171ea068c7cc416e609f3196f5bd4619260873128d8d66aaea31f6d0b8e8288caca25951189087b4c73f20a970b4b87a5c2f36085b052d832ec3fce0b3b1d8091546166221cf05f15654618020a17058b85e6c16b60b9b0ff3822ec13020b310be882f4417c55651860087db43ffe281715178e0bc2e260a5b0598826041a2e1e970fe08256c59221ed30fa387df4173a0e1504218abb42e7d48518fff95784df2150518fde87c4c2e7a0a170bcd8359adf231f6d05498214ce7221717044b87fb42f360a5b06f3896b2e7230c0105498214c2e2e1f17044b85e6c10b60a5b069d8205c18b63b01140b82cc475ae0be2b8c8c7db415261fff0b98834ec3e7608bb0bcd8256c16b61fa70b8b87d1c162e549106ea820d42e7e274f05198214cee22171d049e85f741229549185499d78410a61fff2f88830142ede6091120885cfac1231f6d13a79dc4459195f118fff85c7ade2309a32d0053c4612820864bb88c288c10fa0892b388c24f41c294711aaf08214af6231ed91ac482162d6237ac10b98834ec1676173b0bcd8216c14b60b9b0bbd87fec178e0a27065387e9c2e2e0bbb057d8281c184e08e70b4b82e1c1b4e09c505fc948441172092f29d05184613fa08431bd887ea2d42309fd04219248410a95211840085db4c8220a890b448253c2f9e0c2f1681824bac8231fff29d09bb842efe08ff0fcf8277c3d320bd5054987ffcaf8217ef3af08214c18a6257f13189b784cbc2172d046985dbc137e0dd90b61833f410923a22b6f0c5bc41ac26fa0baf0c7ffcabc30e050b8f5978615260d0506028214c10b208d30f6c5c7863eda0a930b41823a416d20ad315965bb866b7e0dd50f4c820042eda42e105e287f1415ae) (ReplayFast.packedGroup 6 0x4a8584cc90342e50b176d064987ffc3cfa097d0bbf8d6fc840a0dd50f7287d941306565906f5822d418e61fab0fc6542161002176d0fff98c142d121e8904a782f3c840a1ee50fb295964116a09990fc685eac17662a42b182c5db43eda1fff370287e7c165a35bf2102837543dca1f6534dc959642e3a08b50bae826643f1a17ab107087eaadc0b1f6d0fff947e4840a173f06c6826fc1aa2172d2cfc85c7419ca086d0446508163eda168305968d6fc12da70050b7883544acb20ce50b8e8b244dc720934b802c300411621f6d0b4182dc493f216a92efc9596419ca0bc1041085c7419060b190b828cebc3f3208a30f69839741bb15df99ba987fd4b3f22ad3065185dd43da60d550bd2567e659221f230bba527e62d0609e1049a547e63ffe1ee50fb295964111a08b506a885cb43f1a16f10bd587eac17660c730b8d837ac19260b930f4c9b3e410d95cf984d285c72d9f3271306ea8b372e9f30c01045882a4c3ffe17d10fe8826044b1e0b9b062d8c23c10a6179b052d8314c1a760a7b067d8351c3d4e1f6706f382a5c2e62085104a887dc416e26d790b8f575e62eca171cb6bcc7db43ffe168304b68ee84115a0e0d06ea906e43dca0e3517569a6e42e3a16a30f6485d747d461e990fbe8300c10860b690f75827ac1bd608a905d987ecc18e60a4b0495825ac2e360d4b0fd58246c3f1a084d2edc97ee4a0f21f1f23dc541e62eda0c9305218390c10255fb98f988324c2f7208790b778270c1ab147b9840085db497721689152152ee62eda17ed0b6187edc15de17993ae4576e61002176d064985f143f8a0a9f05ef820fc79460cd4b4dcc7db459220e150bce82e747d4541b9be9c90ae4e57266b9071f9dae619be0d8d0faf59ae6f572092f2d5c5eae6d5725ab98f4c9b2e2d5730acf06c68233ae5730bff05df83634197d42b98baf8367c1b1a099eb65cd0ce42d463ea30fbe8210c4cb61eeb04f582ecc3f66693906a59ef247bc22ead399c96ce41a7e09ef055785b0c1a9216790bac56ce61b1a177706eb8e0b2e673080f0f9b8e0b42d7d43398f8e934e2fa7309ff0f9f836341b7d4d398bb68324cd2720bb30f7587e0c12062d1ab49cc5db41926096b0b8d85fb417260e0320108327adc730dfd1c06538e615260a333d1c558e618020987184082e1af4730c0105499af6416620d3b0b9d85e6c14b60b9b05e38289c170e0da704c0827141a0a09330b86822342e6a1f65201c838b412d940398fff9ff662efe08ff041b82bdc179e1f9f04ef85dbc2e7e5bd9854c8b042d7b30c01045887ffc2fa21fd104c082e6c611e179b34ec834ec3d4e0e0d0b9887dc412da171eb4ecc3004152656590bcd834ec130e0b3104e285f441266575904c055b6618021f6d054987ffc92d2177f047f820dc15ee0bcf0fcf8277c3d324de9208c96164f8b24d5939ac85e4c1ac61f130b8985e742e3a276f0fee827141266575904c085f44404d57598fcd8396c611e085b04ad8389c3f8e3d38b9acc7db4bd9272590f8985c4c2f3a69590b8e5356618020a17058b85e6c16b60b9b045d8dc02d2b31f6d0fff930243e2653890fee959642f360d3b05989d9663fa2171eab2cc300417360bc70513826042e6a17d10f865c9663eda17632ca898e642e397c598fd38319c1cce179b052d82d6c1a7616bb06ad8d4bab0b30c010fff87efce5325ec93dcc9d3443ffe4c0929c4826fc151a173f0fde983443e257b99860087db43ffe7d9931cc9fb442e3963998511992c42e257d99860087db43ffe0a17070b8345cb2a2179b042d8256c545e382f0fd385a5c3e8e17310598826042e3a2c9106a887f04144609bf0f6982a34173a0e150b9f5ca6618020a930fff85e4ce9a26919060087db415261fff2a8c85cc41662095106a8826fc151a173f258c821f43e260893051982d8c12ba09c53b3882e1c3f820a5b0ba38385296331f6d054985c743f4e179b04c38379c138a1ea3051985c4aaa330a930b9d8a8bc14b60a3313305a4663eda1fed04b189dbcebc209c4a08cc300411621fff0fb8833c42e620d3b059d85cec1176179b042d8296c16b60b9b05e38289c3f4e1fe70b8b82bec170e0b1704c08271490321fbf3af090da290331f6d054987ffc2fa273e904298234c15a667b1044985c74ee22085d0b9f82ba4106a55c904d75cfa63eda0a930519824cc545e1f130fee822329bd31f6d0549839442e620d3b059d85cec1176179b042d8296c16b60bc7051387e9c3fce17170fad82eec170e0b1704e2983a4d1d216f132748234c10a60a3304998a8bc3e261fdd0686821d42e6964e98fb68224c981269690b8e5a3a63ffe16e104d7830d4aed160e98fff87efc8ed216f10b70826bc17aa576984fe8996c67994769854987ffc86d20a33068289d3c2ede2c110b9f50da615261fff042985cb411a609bf0b8993024151a0be3304885cfad2d3085d1ca4525a63eda0a932e648375498d20e510b98834ec1676173b045d85e6c10b60a5b05ad8329c3f4e171705dd85a5c138e0da7058b94d24e2914c69854998ac4f35217932b988258c4ede243f04e2825441a0a09330b98834ec1676173b045d85e6c10b60a5b05ad85dec3ff617170b3d82bec140e08e705f38369c4e5e0b170f549ec441a5a68a119f08b1faf3535ec9062982cb43d324ea8b8d4c7db416625c7120d4caf9c1a757ea99da685db2bd530bef0546837ba9d5349b1040087cc42eda0c93054985d74b8e273891c4f82b44981253890fa9974a4fa5217c5041282b5c2cee0a9f05ef820fcf5920adf0fde87c4c13464b2905d987bac3f060b0305c987c6c15361fb30f39836ac17e66328a594c7cc42de609ab3194c5ec4155a17f4be94c3684f2515d29860085d8c2fa21f1304c087ef49f927bc8bc94d24a4197e1fbd3c84524a6fc524ac90fde87c4c82531f630fdb5f8a68c52662904cf87ef43e261f63050f598a680527228a314c28dcf45323712d14c7bacd4530bb306d98cf32e45308010f988324cc0520c6105308275c17ae1fbd16598c5343e26))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe330bc988374a16a1ea913965b5d6152617171a4f85e6c130e1ea71ba75e5d6427e0b6d04e287a9c2f36171723da585d62d1a0acf06cf8337c177e09990fea822c488ea5c750fb885cc41a76173b0bcd8296c2e2e0b8738da82712b8eb272f052d85cec2e620e511d808347a88eb0c532c3a5e1d68f6a09c4ac3ac324cb40217a305d18eecaa0eb0d51071685cc41a76173b0bcd8296c194e0da712d789cba8f6b71b50b98839441aa255b521da5ced63e6e0dd70b4682f5a876b4db5064f5f6d6122a0a150fce821929b6b0b1f0b468347aab6b0a931d808381414b608530b538369c4b5d71b5845882a4c1a760b3b0b9d8d6fc2f36085b052d838d42ef60ca7057d8239c1b4e25af042989cbc1a0a09cd0678838b43d5271e12aa49a2d4a16a44b584ff821fc2d1a0dbeb45ac203c2eee168d0fbb542d6ee6a6f350b4682dbcce6a1eaeb79ac33bcce6a17aebb9ac5abc1ade6735850888c84bea97b35860082a4c3ffe177f047f820dc15ee0bcf0fcf8277c15fe1fbf04c685a342e7e09bf06a885cc41a760b3b0b9d85e6c10b60a5b05cd87fec178e1fa70b8b8309c2d2e0b870f9a8271417f20bd5361a826041b4a09750b9691c42b86b3be104095b0d613321f310fb68324c15261fff2f888381417a20c05042985dbc18a6172d2cfc88c841aea171d0bd88328c2eba08290fcc8b2cc675e0b9304d185c0c2d5a49a4a1eac7ffc3eea7c593fe294f942fa21fd137aa9c354138a0bf90b8f82a4c89aa0e510b9882cec2e76085b052d82eec184e0da7266a9cb54165a0e2d0429828cce6a972d5860085bc412da094104868303412ea7354a66ac2a4cde2a4be505198214a89ab0a93271c9051410a60b2d29625c356170e5639052d839442e761730afaac8bc4d6a96f558f638271c2f360a5b05cd832ec2e7621cf0b985ad5613fa08e12e0a5cd562eda343d071a83754fcaa0d05271c9015413325f1506c085bb413da0a370f7b833b415da23710fb78d8c473197e55854985a0c10a641450596839442e620d3b059d85cec3e76179b042d8296c12b61ffb05dd8239c17ce169706d387d1c10b216f104b685b846fe20e0d34dc8300c2d461ed2a02ac22c43eda0a9304e985e4c1a0a4e3904cc839442e620d3b059d85cec2f36085b052d85dec178e0a270fad82bec11ce272f0f548273419e271e1199c955242eca17e50b8e87d043e3a08492f8a95a54113e5a94ab4ac7cc4192617b9063c91582b52b08010bb698a542d12275d049758a5610de4c9505088347cc92a0c9ea64ac324c17262531134159256198616fd042187bac13d60bb30fd98322c4262169b14d0832a2be2b3eb105375bc5611620a93260a85e4c1a0a4e3906c0839442e620d3b059d85cec2f36085b052d85dec15f608e70f54900e46b7e272f06ea8273419e20e2d06969c78485727d39395c9c694153255491f889aae4ed72080111908e6b41aee0aaf047088bc4636209fd066097056641a0a90b60ac2b0c2ea54c15854987ffc10a64145072885cc41676173b042d8296c177609c725f285dfc11fe0837057b82f3c3f3e09df057f85cfcc64a0d8d04df52f966b7e0b2d169c54f96152616830598834ec1676173b0f9d85e6c10b60a5b04ad82e6c19b60ddb04bd85dec13f61ffb048382a1c178e0a27065385b9c3fce0bbb0b3d8281c108e0c2705f385a5c170e09c706d387d1c138a0bf926528d6fc1baa726520728214c828a0b2d072885bc43dc25765049a5039615261793049989cbc2e1a0e2d0b9a55d9618021f6d05498214c828a0b2d0b4083944162216f104a085b841c8216a920b287c34d3720e150b9a85c742eea083d05ee8328c16321f993968505963eda16830bb285c7419066a650b82830a41c721f99045183762d4cb0c05051482c62e4cb0c010fb682a4c2d0609a305198214c18a60b2d04b6822b4101a0a0d2fd2839442de21ee104a0824d41c2a69b9154157e96180209812bd287b948d8957a586499b29485727d39395c9069412a275a50b5187b4c3efa1e9924d28210c65461eeabad2c7db43fda09e306029c69415321f0324d2d8004192571a586b7825bc1b1a0ceea0d2c7db42de249f93d5287fb413c60c050fec87c4418417aa58fb685a0c2e3a16e3042c85b2415b209350b51825543da56ca586a88dd4a994b1f6d054987ffc2efe08ff041b82bdc179e1f9f04ef82bfc9a4a173f06c6826fc1aa26b2505198214c2e5a59f90b8e85b8c2e3d6b258fff98c941a0a5bd90bb758c961526085320a285cb4b04a16f0a692d1894ca4a4e3920a25949615260e513892822341266086ca492c8bc4152171258fb687ffc2eca171d2af082a4c10a6086d0b8685cd42e5a59f8a312c2a4c3ffe09a305198214c18a657c507289a0942e6a78250bb28278c17aa5a01060282a642edd7825843682c32b04b099934745a0963eda172d2cfc836942e3a176537a25ff162e2e258f0bcd85f44ef8b0d3b059855f1618021f6d0b4199b1416620d3b059d85cec3e76179b042d8296c12b60b9b05e38289c194e0c2704e387d1c13021f65043682c342e6a0d510b96967e42e3a17dd070a82454154a0d34b362c7ffcecb146c5859693d14a58a0b31059d8ce8cf98952c5860085f44121a7408be62c30043eda0d3b059d87cec6b7e179b042d8256c1c6a0b9b042387d1c13021f6534dc85c7410ca6f458bee838529e8b1fff045a835443f1a1731199687eac10d60b3b0b9d8375418e61e73042d8296c16360bbb06138369c2de2096d06b082034f50a0d750fa18328c5d5a0812a0a2c300415261fff3a7c82cc41a760b3b0b9d87cec2f36085b052d8256c17360cdb0bbd827ec3ff6090705438231c144e0ca706b385b9c2e2e0bbb05038211c2d8e0c2705f385a5c138e0da70fa385d9c1302085306299ca14930a0b2d2102825b43dca1f65045695964116a0d510fc685bc42f561fab06b082ecc18e6092b0b8d90612930b1fff047f8277ca10a0afea0c2c324c6b7e0dd52edc9ea14a10a0d93069b82fdc95097a85840785d7c3e6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x743db8f08cab41bc1643d845997f74655a0b51341ed42d4ee6a703d92bf8a38c4c627781057e885c2bfbb0de106689c7842db250b50b6487c744afd7bdd84588324c3f620a71361685ccc3e6608b30542836143f0a0845062282f548a5a76dd040785d7c17fe09ff049787cdc1c7e7e2d05c95fb76116217710578823c482d976ddb296911b48cda556d26ce91e74b9ba42dd266e834dcc93a0cbea16ec315cc93a08ceae6ec2b5cc93a1f5ea66ec7cc41162176d0fb68324cd4ba09ef04cf8275c1726171b044d82a6c17660c730f398252c10e60e4b05b582fcc2f624d5d0fa19aa742e620e5106a885dc41a7e62b105e1979729abb08b10bb687db49cba0b3f3fe29c354f1da0851072885dc42eb262b104a4979762e3a175d0bf65397610020aad18289e9748cbb178105405e9762da20e1121765a97610021f31064987ffcc93a0c6105308258417621eb105c985c6c3e36089b05d987ecc18e61fcb0695839ac16d64f9d0f6a85b5414ca09aca7cec5db412061e8318d085fb28f3b08010f808220417ee37810bdb85c6c11360bb306398252c16d6719ca6cec25442e620d3b0b9d9aa742f360a5b0b8b8271ce139719d845885db43eda2cc3189187d0c3d3a17ed0bae85c74d53a1731072885dc4c5616a9d869d82cec2e7608bb0bcd8216c14b60b5b0b8b85a5c1b4e0b17204e5927693da7b1d0b9885cec14b609c73a065c27615260cf904919cdb2813b1f6d0549930242e26171d37568c484aa323ea304295ec763e6208b10bb687db4192608510728825443ee20d510bb898ac42e3a175d31f69887410f2094f054f85bbc1b3e67c93f0e82f0c62d97e1d8bb68356412960d4b05a582ecc3f660c7306d9825ac1b9609eb06158c7ac2fd9621d864982a4cc7da0b930b8d8226c17660c7304a58392c16d65fed2df687d0c47424c09052d89cbc2f26389eaff6c5db4189e1eef05f7837bcbd5217ed0b928884ab7db08010bb685d641ab20a89111158fb62eda0c9305218250c1a86081f05df9df241ab21f4b0f3987aac124a0bb4a4f6c22c43eda0a933fe29c354f1da0e5104a887dc41aa217713158935642e3a17632604890fc3ea617932e949c6a285db1f31064982e4c3e360a9b0fd9879cc18160bf317395e3b615261731069d82cec2e7608bb0bcd8216c14b60b5b05cd82eec2d2e09c706d382c5c57fa09c529b682cb4e6db5349042954db618020a9304b689cbc12667e4925f28eb5ce351556d8bb68324c3dda09ed0f3e825f4146e1ef70f9f985b655da0b82a0b6c5cc41676173b042d8296c17760da715fe85bc28cdb08b1054987e9c10ce7c590bcd8216c1a7609870f5382a9c519e1730a636c7bdc2f6e312319418de0288db0e3535d687e9c10ce0c67073385e6c10b60a5b05ad834ec130e0d270f5382a9c2d760d5b0b9889b3c16616bada156834ec1676173b0f9d822ec4e9e179b042d8296c12b60b5b065385c5c1776084705c38369c3e8e0b173756827149c5a0e5123565bab611620a930578827e47012096ca356c22c415261f710bb8825b44e5e0c33392c896ba855b08b10fb685cc416620e510fb8835442ee262b10b8e87ef4be5a179b0fc38351c142e0865338887c4abe5b0c01054982e6c19760ca710e7826042f821fc12196825b418da0e33061994142865b09a706d38216c14b608470ba3821941c29652d991f973228a5b1fff0bbf823fc106e0af705e787e7c13be23893f16c226c18e6087319e6538b618021f6d054983914146608533b8885c749812093d0fde8388c11a60e15278885bc2d85b08b105499903414f20e450bb882bc419f216f904fc823c47efe1731069d82cec2e761f3b045d85e6c10b60a5b04ad82d6c1bb609fb046382f1c194e1fa70b8b8265c2d8e0c2705f38271c1b4e1f47058b8214c13a64e8d0f72826643faa0a930fff993348e9a1f9f3366825b41866274eb366c7ffc129e0a9f0fcf8317c2ebe16ef15fe85ce43e6a0b9f2ac68858c1b3e09c30b468244ac99b0a930fff823fc175e081f15fe825b43e6a0c7f061989d3c13fa558d05ff82efc2e72168d1d7151d362eda0c9305499b13457fa096d0f9a822b418660e33324689d3cbe2a414d2ac692534e29a794d8f3e835f463021f6ea4a6d2834125d714db0a69a2d4a169614dab2694932829b08010f988258412ae0d5704fe8c602ac9b080f0fbb836dc176e17b71f598fc342e722462a926dbcd4ec1a1faf339a82cbab89b3eb330e05b1363ffe177f057b82f3c13be09af0bf787ffc162a3eb33cc682bfc2e7261c13ec687dd4c71a1f8d0649827f410861eeb04f582ecc3f66171b0b4d8a47c1725638d8bd58dacc3f557d8d8fff87cd43f7e168d04df9563612ea0d7504d282a8af31b1f6d0b4189d3c12c6171d1890821f41126095d05aa834d41a294e8d8fff9123457fa177f047f820dc15ee0bcf0fcf8277c135e173f0b4c820d43ffe7fd932468280c6b3622c0b246cd0cc1801448d8fff87cd49c1a177f047f820dc15ee0bcf0fcf8277c3f7e09af0bf785cfc2d3208350fb687ffcea1a098d054682bfc137e0d75069185c7412c61f130fd68e782ea1b1fff370682bfc3eda1fad05329f8341aea0d230b8e8e78412c61f12bf06c7ffc522609beb706c5ce478554e0dba068c8faec1b21630b9c98702cc1b1ef70407835dc2f6e17391283528361002176d054485a244eb9420d8b6782cfc173e0c7f0fbb8feeae81b16830b8a824d2c81b62c92b6c90f54f66a6df535fa835441c5a17311996834ec1676179b042d82f1c17760847061382f9c3e6a3752b5fad8fd414fe0b3f06c687afac7eb5df50b5f82a342f7d5df584c688ab2dbeb5075345a912d4e76a71f530ba85b3c15be0b9f063f9fbd2e3eb175f05ff824bc1c7e7ef58fea82664116272f50fb885cc41a76173b0bcd8296c2e2e0b873c3a5cbd611621f6d054985a0cf2ea0e3536ba91ed4138a098706c382e1c2f0e179b042d8296c16b60a3b065d85dec13f60ca7057d8239c2e7617a7183785cc41662096d051882dc418da) (ReplayFast.packedGroup 6 0xcbb0b5d87aec2f360a5b04ad82b6c14f60cfb06a38209c3ece0de7062d85f1c11f609810f9a87aa43f8268bd070a879d42f3a0aa2bb49c300411620a930536829d4be260c71065d82aec2d7609bb0bcd8216c14b60b5b06a387b9c102e0d97062d8ec04192e0981042987f04ca260e1506998e7841bc55f13860087db413a21ed115c98260414b60b9b0fcd8279c172e22430bcd8216c1a8e08173289834cc1bc6093d1cf083852ca271f6d0b4182a0c73c20a3d070a5244e180208b10fb685a0cf0267cfd069382c9c2e4e1f270bcd8216c14b6095b065d85dec148e0b47061d8276c3df60ae7063887aa419a23a930f688350416825de2bc09c300411621f6d0b419578c2fe21ed111bf825b414b61ea704d38316c128e17470bcd8216c1302177b057d8239c14820d4105a087aa4bbc71f690ffe87fb4173a6f7caaf1c300411621f6d054985a0c18e23c9f065d82aec2d761ebb0bcd8216c14b6095b0fed833ec3d4e1f67071d835ec1a0e0807047d8334412da1f990f5485a0414820d410619828c43ed20c390ffe87fb4185168e3845882a4c92c60c71065d82aec2d76179b042d8296c2e0e0d270f5382a9ccac67735285a9f3f412da0c6d04e985e4c1bf229013ab185e1489057563951d8e7b479656563854987d441bf2179305168d41292c708b10bf89d98c57261f51052d8221c1b4e229d06fc5d98eee6a50b521318de7415f20b9b062d85e6c14b60d273e7e88dfa84c7446304b68269c10b61f0706fc8314c5d5a703ca231c2a4c2da67cfd06fc8229c16b60c86a831c22c415263c932f51827147762098706c382e1c2f36085b052d82e6c1976177b0ffd85b6c1076167b0473831c460de1ea9132f8b37cac06379d042c8314c11a609cd3a1e9288cd10645231756930f2bd4708b1054982fc418e20cbb055d85aec3d7609bb0bcd8216c14b6095b05ad82b6c3fb60a7b06038349c3d4e1f670b4382a9c11f60c970f549848c12da09cd3a1e9a20c8a466523051687d4410a62a7104e99530cde6a08b33191975f412f20b79059758c8ebafa16fd0421827ac3f66169b0ba99548e15860aeeb291d288c824545238f988324c2f720c790baf87cbc11666ebcb091cbd3c152541238549827343e5a08d33a1e85e4c18a668830b828a40417b22ead361e5288e10021f310630829841cc20bb1051b87cdc1bae0d5705eb9ced411661f03170e8cfb43f054823845882a4c1a760b3b0b9d87cec2f36085b052d8256c17360ddb065d87eec12f6177b04fd87fec120e0a4705e38289c3f4e16e70ff385c5c132e1f5b0b6d820ec2cf60afb050387c1c184e0b2704b38239c17ce0b8706d387d1c18e21ef13aa187cd4133244c3132f8271459be090504e682b4c3d52463d2ba19a60ca9871f3704599552289870a7907229bd0cf9fa096d11bf822b46c661ef920a695d0cd3056f43a8019680c8e8657438497822cc92994743840087cc4d3060e6105d8828dc3e6e08b3375e9a5f412ae457d2a7e8890aea870c01054983744175a096d3ec19580c145a259d04298923c9086396d04c085d441b4a52431b3985f8411f20c6939219090cb08638eeb921c2b8c58dd52439cf085d941c2942438fb682a4c2e3a36730664831a41ad20b5d0ff282234b0870a2904198346290870c010fb687aa42e221681185787d941bc20ce3057182c342e3a0859043a831d43f6a0e15042e82e7413b21f6906fc5f60e152617351b779f3f43e5a0b0d04e285e4c2eca598385028278ad3071f3504cc9940cdd06618384828d8cc138a5e83be7e825b2dd071f31064982a4c3d525a032f818997c138a2cdf05028273415a6463d34419dff42f0a1f850b429120c18f26ebd0f975120e2e5e086f05089ad52d107176d0649835f413fe0daf045982384d4215f038bb68324c14f20e453e7e825b446fe08ad0bd682be43f32216d36819e534effa4efd0b9c82bbada070c5f0baf96ef42e7216eeb281c7cc4192650032d019580c14f20e452301831e418be175f2dde822cc2e726ebd219e5580e4cbe0a2d166f5180e14f20e4525015680e1c7e08b32f8a5280e3e62176d06499a00c3cfa097d0fb782e0c46420a1105f585ec445e21e730fb08ddb2d00777fd0fc2973f45abd50038549824146c66396d04e2825b42da67efcbbfec30043eda0a932e9e829e41c8a5bbd237e93bf42da60a6d3e7e8214cfdfa1ed11cb6830243d526f3505e0823e4d17a0e150fcc8e784d0fa171d0bce82dd2fdfb0c0104c085d44f1f94efd84b688dfc6c661ef9379a51bf611665cfd3e7e825b446fe3633062987be415f2683cbe7ec993c15255cfd85499b3f6d2fa457d0429953f646fe09d304e693df2f1fb0da505ba903f4154608f9066c85f843e8140fd8fb687fb42f3a6f7d8b72838529efb1f6d2ebe85bf410861eeb04f582ecc3f66169b0ba987d0c75860b750bae973e2bafb0c9305c985c6c59660bb30f758f2ca8afb0a93066985b4c1ae9697d860087db415261f510ba887e6413021ed1343e837e42f260c53066985b4c42da096d0f3a822b46c6609a50b8e85d74a8fa0c93165982e4c3ff2086eaa3ec324c59660b9310d18bffc7fdd687d860085a0c3df22243124188dfc2f5a0d1105e08370414ea0e15041c8e7841bc63daeaddec30043e620c930fdc831e42ebe0b9f04598858cb67a0d9f375e87cbc44864ebd0bd685d4413021ed1060487f841a222a0d06378ee443f056ebd8470918429d7b0c01047c87be4448617ad295e83694d17a09811cb687aa2a57b0c010fb682dd43e860aa3040987fb42f3a09a3070a8287c2dca1fc116375a2f62d060da504d2837843ffa1ec90fb45fcf61c26091304d185e8c143e29e304e887cbc11f22c6ead9ec5a341c2609130bd18270c53c6433d8b77823e43e5d5d3d845882a4c4cbe09c5166f8314c17f20a05040489674120a08d30569821643d52463d050f9b0f4de6a50b50f6c822cc9479463d86009c7842ed20e4106f0528f63e62257f14219de042f6261c10f3c97b02d87b743d261ed90f4de69))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71eb8600822c41ba217d10638832ec2d76179b052d834ec18b6173104c08214416a25680a575d083414ca2163070985e8c62b57ceb860087db41ba20bad05988dbbc1a76179b052382f1c144e1fe70b9a82c34127a5f6b05e082b92bed70c0918109660a9ed708010f9887c0411020db10f7b82fdc1aee177706c6822e43d322506a1b5c20043e621ee5329587c0411020db10f7b82fdc101e08b3285587f54b75609991f59939ac8c560e35333587eda9cd71f77345a8aedc1c25666b84589f164ff8a1fd10598834ec1676173b0f9d85e6c10b60a5b04ad82e6c1bb60cbb0fdd825ec2ef609fb0ffd82f1c144e1fe704cb85b6c15f60a070f8382c9c12ce0b8706d387d1cea860c70add5d84ac1c6a099936d58296c2e7617310ba88ec043f6d6dab845887b6c2fb616bb063d87dec2df60bfb044382e1c2e4e0da704f38225c172e0c712b01829e41c8a1fb705498274416620d3b059d87cec2f36085b04ad82e6c12f61ffb048382f1c144e1fa70ff38281c184e09670fa39d50c3e6a6cfca855c22c415260b850bc28d9dc2e720a5b0bdb87edc2d760c7b05c38225c66c20c7106ea82744140a09c5047c82be41b6e085335aa85eb4775d652b8bb69b0ac1bda0bed069b82ffc116608b92b15584ae66c20a5b062d85cec2e8e1731366582cc2ac5750793315da8a41435462b86008cd8472860a5b049d85cec128e17470b9882cc4b857774b1d6b5b0ae180208b10fb682a4cc6963361052d8316c1876093b0b9d8311c128e1747063385cc416626ccb20659dd2c76020981066887b442fa21fc104e0831c4122a0a15055d87aec137626e10fce8216c12b60b5b072282be42e3a0dfb047d8325c5a2208530bae87a64ae8609d30fea9432c11660e1f2511822e4143e1f1f151d96c2c1ade272119e65f32e3f06363120105b32e180208b10ba88ae4c13020c710fe0832ec142a179b053a8c68aa197774b1d808327a8197774b060087db413021fc13eda5dd2e1802168105a089ab4142a16e506e887f44439e20c31e9658d2e180208b106ea838d49046173105988214415a27f8b06e89ff142fa21fd10638832ec2d76179b052d833ec1a4e1ea7062d826042ea20a4106a082d445d5a1e9930258314c193e08b336258387cd0956c4b86cf9148cbf721ef906a582ba43f661f7d14f85a12e1c9e1f1f0bab8bffc471d604b854987cb45bf97f8b845887db4152665532519826a490e6720b1e499f82ce6160b510f4c92c2c2f361fdb06038261c3d4e09c505f88341418e20abb0b5d826ec10b60a5b05ad82a9c100e0c67064b9848c10a6096d06298234c139a21e10424823242e3a175d21459522c11720c9ea145c22cc2ebe09ff049787cdc1c7e79f2aa45c327c3e3e0e1f050f820042eda7f0b0b4485b3c159e168d16815fc2ede160d1eaf85cbffc84116f0bb5858868cb6163bb7070985b0c4c6237e0ad85c5a34163d6b0b9dd98324a961727ef04585cc2e180208b105499c7cc17e21ed1132f8b37c138a0ad304c38361c2f36085b05cd85b6c107609811d498350415d17e0b845882744180a3bd0a705c20042eda0bc5041282b7c19be1eef04e185a34aa81720b853c8391411f21ef90f4c820041162176d175692cccc8e659f304e8831c41976179b2079822b49be608b331f992fcc2f8a0825056f8337c3dde09c30b468244c5ce209f4a5f9d97cc16ae73b52e2658fce1b7e23710ff7912d4138629d0a6f9c27fc3e6e0e3f32f9c8e3c120679f3bf548cf32b3e771f3064f822cc8de571f38600822c418e20cbb055d85e6c10b61fdb071d833442d020a30a379c22c43eda0a930f7885fc43da20df1207985e6c12f609fb0fd385c5c132e085304e99bacc140608830b8e87c74c1e60cdf3299583ce1c3e5f72a079c349c3d4e5e82afb9c274cb6e60a3705eb82d5ce76a3eb315d78a88ab6e71f3106499b9cc12da237f0f538296c2f360b7b04fd8265cdd660a030fc187bac13d60bb30fd985bcc2e36169b0f8f85ec4172617cd2a395b9ce192609cd3e7e8349c2f36097b04fd8265cdd660a030fc187bac13d60bb30fd985c6c2d361f1f05c9951ce198629b0b239c5d7c173e0d9f045985a34ad0148738600822c4152608b50fa885d44cd6617f105f8827443da20df12b018ae4c75da0981053c87be414b61f9b06ad8214c17f60b97042d82d6c13a60d7b07338bab43d324b33050f87db4dd660a03044185c743e3a7532b759c7db43e320d33069e828a2cd670c01045887db415260c71065d82aec2d7609bb0bcd8216c14b60b5b04c387a9c1bf60aa7062d8319c76020c9704c09a8cc138a20dd053c87be414062ead04298274c1106171d0f8e92ccc3d320a1f3a9952cce1002176d054485a2413120c4f1fa18396461ba170aba99c387c193e65338bb6822cc3f061eeb06f582ecc18e6096b0b8d87eac12361f1f0bf68324c3ffe241305c987e342f46552304095a8cee0660a92a519c22c41526603339299580c18e20cbb055d826ec2f36085b05ad8261c3d4e0aa7064b82714e0670d0530918ca72c06708b10fb682a4c2d066ed30bf882fc41be259d33d29825b43d4e09a70bcd8216c1736177b04fd85b9c3e0e379d0b54824641bf21719071e85e4c190559d38fb682a4c2d0609c5132f8261c2f26179b0bbd8f58adda70c01045887db4152616830638832ec157616bb0f5d826ec2f36085b052d8256c16b61fdb053d8301c130e0d270f5382f6c1c760dfb0b4382a9c3dce0807047d8325c2d525d5304e2830141a0a612305188214c12da168104e08cefc11a621e1064187fb42d915d53854983914f9fa648d1cc4825b2caa7176d064982664b40657432831829e41c8a7f9322919c94c9446465304599a38c16fa6ebd06d75194e13fe6f34bd29d118cf9fa379d12808349ae4a70a930fa89d14c57265053052d85b4c110e0df8ba29c22c418e20cbb055d85e6c10b617070f5382a9ccac55053845885fc4678e2b92bfc9c22c411f21ef9248985d44ed266b9306388ae4c14b6237eb5c9c30043eda) (ReplayFast.packedGroup 6 0x1723047c85cc45f920dd8ae13deb1c2eee6d8730e38296c18b6173b0ba38319c122e7fc704599b11c101e0db934e35ff1eeb8e5c470fb687c742e3a7dc704078cd9c1aee0a21060089ab4b7f60da5048a90f1e11ca0980bee3ca314137217b704a48a30aeb8f28c531839971e970e1731059883544d99569c7851085cc41aa22a52a8e3d6fec112561c7845882a4c2d760da7044b8ee841ada0a2d071692a1a8d8f4b8727235eb1e2eda744736c38a314a18e08b311c48203c3e36089b06dc87ecc18e60dab05b585fb42eba48c7300387dda918f08b1306382a4aa18f0a2123a35831ece8e2817052d85aec1b4e08971dd089b0c1ad96747847187eda8e8f4b4728a398c1ab68f17a304b282fd2968f176d0fa2836e413722d0f040785edc13860913050d8386c17661fb304b58352c155617ed206083562a28f4e4704079f11c3faa242b1f598bf829c8f08b11ce68f334e30e173105988296c2d760da71dd0835b43ee217f106385f11e17aa3bb6ae23c2f54601d6c4786229fe1c471174478bb6823b43e3a7d870fbb9b61c72861f2537c383114471272873fc3c5c6c686227a2b7c3d8e1c101e0a2131838a3143eda0db914eb9f164baf14b87860085e843f420980b1c3c5b0ce00e0912bec3c28849b0e6d8784448a3129b0f1fb72243825ac17660cab0f92895c4101e1eb926435c61e18ce09172ffd5861e11620a930fd38319c2f360a5b0f5385aec112e3ba106b696a1e1a5a092d2543c9e8418e17287845988e24101e171b06dc82ecc19564c8784da82ed4139a1f4319305121e3f6e4b070b99822cc188a2389040785c6c3e361eb905d987ecc11e60dab060d89e8c10c6410705fa829941aed4b07be0387d14860e630786d0835da860f28c50bb69041c101e16c335fd8386c3f660aab12b8836d4133a09cd126e8ee8469e217b6a083c300411621f6d1ce68f334749a173105988274417a20981072882d0418e226ad0b5d8dc142e397c078f5083684116e0d770b5c9ef746f263361277d8296c799a0c6728035c01e4fc22570a803c7ae4bff5600786b28b0dc13462516affdc7db4b7f63d8f0449824541a2a093d04ae85c72b7f7368d0fb65afee2eda0e13048985e8c7be163fb840082c8479857dfb840085dac3ce60b21055089632abf71f6d054987d8c16c659fb8b8e8288c10a549fb85de82ffae3f70bbd071f547ee1526397f0f9685e4c11a64c0905f153bee86d61fd52b7dc22c4ef76080f0baf82ffc125e1f37071f85afcd1f66ebb227d831c41976179b069d82cc43fa20c9ea27dc37441662531b069d5a3eea1f66bf50f4c8d6baa1f70c010458931ecb4f60c71065d82aec2d761ebb04dd85e6c10b60a5b04ad82d6c1a7609870f6387a9c1c760dfb062d823ec192e17310598827142ea23b0104c08c07c13821e992f3d833bc4e42382caf3dc2a4c41ba09190b5487be410a63f330719835b2b4f72b93052d87dec17f609c706d38279c66c2099910998fc4298f708b119ce822c418e20cbb055d826ec2f36085b05ad87a9c154e0c9737dd9a8cc7e216fbb854c9a8cc19dd77bb845991a6c116a6ebb39dd8253c133e5ebb05cf5ceee1002176d38dd82a242d121e8904c48315c156e17cf06178233c2d9e098d168182e14460571bbaead906ec3d3262baa0ddc7d7c131a0adeaf5dc2634bab56ebb84588c23cfab60d3b0b9d85e6c14b60cbb04e38369c66c25b3b063858aee116250bb0638832ec2d76179b052d834ec18b617313ead85d447602091f04c682c7aa1771ef115c98296c110e09c706d38cd8499b65603053c83914d6765b3b85d68c4cad677635b39ad9d8ec448608f90f7c8274c46fe09cd2a9d914ec13dd553b84c682fbc8a77493b3c9dc210c3f0616fd17ff524ee19261eeb04f582ecc3f66171b0b4d82e4c2dfa6c14bb1dc7cc419265bdb04c687abc17ae1f7704fe8210c3dd609eb05d987ecc2de60c8b0b8d8362c105617b1057087ea410d20aa90f8199f6c1bf20bef0629828b41a920b9304b687fe4115a4020b3edd466c139a0de5062a56f6e10021f310bb6835dc13ae0aaf059f827f410861eeb04f582ecc3f6616f3064585c6c1b1616cb041585ec415c21fa9043482aa48db6519b04e6831541882099d065251b6e19260df904f78314c145a0d4905c9825b44a621ff905d1822b47fdd4cdb8549830b4a3365053166f88dfc12da0b31072285e4c18a60bad069d98d6c2f361ffb048387f9c3f32216d0bab82c7c131a0cbf06bb9bf22e6b70cbf04c6831fac6b71f3f04c6821fafab7358106005756e3e620c9320cd822e43d326e5b24ad85ee418f20c5f2a2d5256ec2b61ef71fdd87cfac2b77d9b31cd835dcb89a09eeb72dc20042eda0c9305e285f14153e0bdf0faf82f94523609cb05e585f2c17660c73053985c6c1bd60d1b17fe5516e8a46171504589be6c18e20cbb0b5d85e6c14b60d3b0b9885d4476020a1eb7cdcae4cac060a5b0722823e4448621633f9e908341ba27243050f54e6ec24609c4b1cdd98347f75439b9b19825b2fb3708b10fa885cc41a76173b0bcd8296c197609c719b0831c4a3360c2d3aa45466e46fe0af9166f5066e2eda0c9306f68290c1c860d3705fb8f56c197d469b840085db419264f6b278d837b417da0a4307218250c1a6e0cbf05df9cae43fc60a1b070d8346c17661fb30539836cc155617cb049282ed417ca16c1232e53c6e1002176d045c9cc6c1512168904a785f3cd5722d02b98dc7a64c635531b8bcd94faac63708010bb68324cc7d6521b35fa9186c178a17c505ef87d7c19be0adf05f28cfb4139617cb042182ecc14e6171b068d8244c1c260a531a415186e841a3fbb069f87cfc67da728123a05486e10020c01045885db4a7d6179b069d85cc41662085106e887f442fa20c710b5d8296c18b6098105a891fac178a08250faf8337c3dde0d8d3aa051faed7d6091f06c68347ad7d73fbb04f787cfcb89953ebacf5822c2c7d708b10fab82a7c18be099f215c92bace3d60b31069d85e6cb3d70cbb0fdd9f3ac18e1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61b6bbc7c20043e620c930f80822043d22099106c882e44136216b70f3b8380412020cb10b5899a3c134617d306e982f4cf996080f0fdb89f3c2eba1fa3151787ddc14421ea1045b87f441661568f9b389dfdacd1f628f166e51a3e15267fc518479f56c10a6173b05168cf1ac51f176d0f75827ac1bd60bb30fd9831cc1356096b041587fac123617ed0bae8a3141c627f0f051098b5afe1f1fb7350785edc1442570ebb87c36644485570f8fb682a4cac1e1fd13fe29f164166208530b8e834ec1676173b0bcd8216c14b60cbb061385a5c1b4e610f0bbb9443c101e08e315175443e13860812b087c22c4145a096d05d6831c41aa27edd2cfc5583ef41e1f76b307c5cec2e8e65c6bd07c32b41aca17f4b507c2a4c18b259f704078288452026437052d85aec112e1e9738eb8214c16620af9069d822ec545e179b05ad8238c3f4e0b1730489f924145a4ac8bbfbc22c4152616bb06d38225c18e22df104b652fde1a760b3b0bcd8216c178e0c270f9a82dd2dbef701725c382c8c10fa65f785cd8224c2f360a16acfbc5f8c10261f43061182ad4116a0d8d065a9a2d41aee1fd1051087db4152629013fe29f16416620a5b042985c741a7617db0b5d831ec3ef616fb0f4b82be42f36757705e38289c3fce173533bb831541ac208e106db8232417fa0ce90574836643d516777845887df413fa1ed31f51836dc14da36ef063893bec161a5f6b06cc87d942e21757784588a3c477420bad0596831c2b2ef176d064982a4c11da1f1d0f4c954dc101e08b3359b85edc3f6e2901052d82e1c1b4e08970f4b9cadc13a61693042982be4bf6e2cdd0f75837ac17660c73048587c2c12364ed7040985c0c3ff216c324d285ddc115a229cafdbc7db4192609a306e982e8c3f061f7706f59f1643fa20c730b8e82cc43f560d3b059d85e6c10b60bc705138281c108e0c2730db85ddc2e6a0d8d0f8685d941aed61b7860087ffc116a1f5130e3828b419461f8d0bba87b4c1bb21ee50ba0829542f4972b7b85b8b6043dd60deb05d9831cc1216092b040d87c2c1cc64ed7067a823d414221f0304ea5c2de2eda0c933b9b8ae0410860b93064e970d42e3577378f75837ac17660c731d618246c10256b3784a4970dc3d865e6705ac82ecc1a96090b0b8d87ecca46e3780aa9bc5f8cf06e54370bdb82524bcce0bb3048585c6cb86e37813b1b82d641a961fb3291b5d8de2eda1fff064e82f0c10860deb0639836843f560c4ca91bc5c2c13d63f4311c082f22b86f2b8104bc827ac61ba6ad6aa1bc7edcc86f1f6d37eb82a4af06f1f6d0549836144712171b05d98252cd5ae17b70fdb9bf5e52026417052d85aec112e71d70598834ec1176179b05ad82f1c144e1fa7058b85cd42e3a4c090fb18248c4e9e1f13042992b243fba0dad05865c75e116209d105e8831c4f7ba0cf904a28a0329daf0bb705e4830143e520a4906db8366447b96ad78bb694b5c1cb172d78f4c98b5aa5af1e9d06ac58b5e518a43972ccb9205c5a1e094524ab822e41672080f0bdb87edc52020a5b044b95d5c2eba506705d9826aca4ce09a304718dcdaaeaf176d064982a4c2fda096b05b582ecc18e60cab0f758226c3f060843058182e4c18a62767042985ddc16c62226acabc36dc1b320bb6a4abd599c2eba506705d9824ac13560a6b3b2b9bf9c101d765786008324c1526242b0b498314c3f6e68570f7296d1c3eee7fc50fe88214c16620dad0571834ec2f36090705238289c7e5d68578bb68324c3ffe3de70fc1827ac73da16fd1f5987ecc1c2609130b65820ac2dba17a3072983294135a0c55044882752872f2c010b8b8225c192e179b052d82d6c1a7609bb183787edab32f176d047687c74bd2d71978f81828442fd161978fc29b11a832f08b12d4382a4abd2f729706ea9709c3e7208b9045b87edc101e17d506bb9c05c9c8d7297a40b85db4192628c5308b8203c11723203151d85a4cd62e1ee51f598384c122609a315db87a743eee1fb71fa187f44144209c905988941c1a7609450bcd8241c12716b178bb68324c19fa2fff1f598210c1c2609130f7582f4c576e1e9d05d98fd0c12161ecb049582f2416ca0a1104ea5845e14426fe7044282ce42f6e1fb706d0835dc59660cfd0421827ac3f660aab320b85ddc3e4a46e704da8268c11c60dcd0fbb97c2c6f0164178fb687d44444e17310fb1906a2902f1f8523d35c05e3eda4b8706ad8813c16b61f631a265bf9e2eda66672b3387c74fece17772b738b6043dd609eb06f582ecc3f660c73048585c6c15561f0b0f92826d4176a09cd06e687d0c3d3a378117ff88e847e860a5b06d3825b4115a3fef0ffc82f22adcf09a3318391b9e1162274f1ec78813c16621731052d8b2cc19fa1f250b5d85a9c1b4e084310e7827ac3f660aab04da827341b9a096d1bc085fc413a60c6cbfb3d189c3eda0c9331838b2cc19fa08430f75827ac17661fb304d58352ce2ce09a3209485c743f4e7c590bcd87ddc1a760df50b98832b43ea20b93125085edae2cf0c01045889d3c7b1e204f20335799e2eda094b0f758a43416b15667927385db2cccf176d0bae823b4a0ce0bb304d59aa9ca4cf08b1140b8e0bc545e0a5b059885cc42d760da710e787ddc1aca09f50fdb822b413a228aea833c7bac7bce1f82a033c296c166217310b5d835442ea257a7863887b44130147a78bb685ccc3e6608b306c288e24d88e080f0b8d87c6c11360e3105d987ecc18e60a0b05858252c13960cab0f7585fac1a160dab0b7582dac964e17ed0bae82884e54e08b50be1931b4444e6aa784d199d1c6e6d72a78bbb822c44e360d77048182e0c13fa0db73d938fd0c6c4217490fdb82edc18b20c0506cc9ef74ce4e1f77161b8268c7b1e2c6f052d827446bc16727b3a387f446ddd7b278bb6827743dba3226a593c5db411da1f1d229385ddc2eda1f25067e82ed417061e9d0f818ff0a8a4f0a212313839642f6e1f51111385cc41a7608bb0bcd82d6c3f6e1fa7058b89214c1223464a313c212412920a490bdb836dc3ea2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x717f86e68330cf4fe25f10f5a5f9fe19260b9305d1832b4bb721ef50595831cc17557a7f8b7e8373417296a7f84588324c152616bb05c38225cb0fe0b93062985bf410a60b95068282734ff7e09c4ac3fc324c13a6169334f7822b4bb71607f902789d3cbedd7fbf91bf85be418e16fbf864982e4cbb7209d30656822b415be69ef3fe29f16414b60917380f8f63a877f0c9304219b3bc4f616dbf840085db4166608b30fc282114188a23890b8d87c6c11360a9b05d987ecc18e61e7304b9823cc3f960d2b043982fcc83be523f06e282f142f8a1fc50f6b859dc12ee1f4f0f4f87b7c2fbe0c3f071f87d34d17d78bf8444962fe749a46c6b45fc22c414421ea10447822241b72741f251f829bcb67e08e1389f822bc3f620d99223656cfe3e620a910bca87e54182209cd0f4185ec419aa0bcd04568337c12da1ea706d385e6c14b60cbb0b9d9537ae27f1f310458822443ec216d5056a85ec43d0608ad0f7882e5418e209cd065d8bc8412d94a3f850887c0c2da9523fa11f823dc6799423fae1f87e5c67995c3fa61f831dc67994c3f840087cc414424bdf19e685a443d22099106c882e442d6e1e7704fb85fdc1c0209010b5889e8c111208cd396b51f7e2eda0dc90f818a2042fd94bdfb1ef9865cc7f643deb1efc36e4435943df85c787ae42e1d5ddf85cd8316c1ab6179b052d82d6c142e0897073396fec409e08933bf79ffbc91bd41df86bb87d7c67995edf8bb6827f414922c9abb6fc2004dcde176cb36fc324cb5be1f28bd6fc7ae41c9d5adf858587c2c17660c730b8d837accb3d42df9e6887baaf9bf0d3b04dd9537ad9bf0d85100488e22e9bf262916005537e2e9a4c1eb26fc300411620b310b988f53c803d48df845885aec3ef60bfb05c385c9c2d4e0da704f392d7cf6be0c7104828d8caf6bf08b10fd885be4a7354b5f85499a7bc12da179306829f7bc3e595d5f845d85cc2dabf382d37a8823f44cb5555f932d85bf4192608733f548d66c18e60e03191d5457e10860cfd2fcf5057e3daa1ead05c95797ef7ba4efab72fc324c1256171b05c987ab416061ed4bd2fc2f342f295a5f840087cc43ffe0d01058085c0410c20c6105308258417621797052b8235c2dae17d7041b838dc166e0a01055887ac43d324f9ebfcfdef74adf55f9f8bf68380c4f614f9f85109327c8f3e08891c6251e7ee73e0da10f508275c119a0856b9cfdf67c188a23891ca285c6afb3f799f3d0f8e312db3f0dc906818adb43f05559faa0f8215acb3f08431ecd87e0af33f176d064987ffc3d4208573c9d87bac17d60bb30f39824ac14d6096b0bb985fb4152209030bc285b543daa0d6505eb826b413a616930bab85ae4ecdd4c9f8bb682a4c3ffe0da10f508275c10ae08890466833f4641a0a910622826142f0a084304f587ecc3ee60d4b0415831acf43e5921042a83894133a169d0f9282734105a0dd705288314c2eb20b5704dc87d442e620d3b059d85cec2f36085b052d82f1c2e2e0c2706d38214c12ea096d06d687cd2f43f0cc5160085c5c112e0c970bcd8296c16b60d3b04dd8c1bc2ead4c1fb2b785cc2e83f0db927235507ef7ba436ab20fc7ae42ead441fa0cb835b2f03f378104e99de3ad03f5def06385207e3e26701fbff78224aa03f1f133bf78224a803f0d512bd35ffbe3eda0a9306b185d8cb3f577ef8fb682a4c1a460e233df7c5c7412c60852b5f7c7db418ce09170f898224c2ec62f80bef7c5be413895def908182a4adbdf0a17058b85e6c16b60b9b065d822ec6a5d59efbfe28b002d3df77f704828890ae3df0af90fb682a4cf8b27fc519f78214c16620923069d82cec1176179b042d82d6c3ff60a07058b8216411264c0912f685b62d9df08010f9885db42f8a1fc50b3b82c0c3f061eeb05d985bcc125617b10f5683352fedf0e35272357dbeaade1730b7b7c238413fa5920bbb7c26cc58020e3f0b8b8225c192e7fc50bcd8296c16b60d3b062d826ec2e62556f32b7821449c15556f9fd7822c2cadf08b115c98354418e1596f86029f82c138a0b3112f082e1ac2df08010bb685a243d122182b737c2a242d121f28bb37d16bcb4de59af045682eb4f39d5a6f8bb68283c10ae088f31c68faccdea20b030fc187bac17d60bb30f3985bcc1256096b04cd85dcc2fda175d2bd78296ca79e0b8f1aa88368c102616b525e755ebe3e6216bb063d9cebc2f621ef10f5698f3ae75f1f310458829c42ce21e71063882814175a0831060487f84152145afbe9794cbcb35f0c01045887db415261fd13e2c9ff1451e2468f05988214c1a760b3b0b9d85e6c10b60a5b05cd8376c3f761ffb048382f1c144e096705c38369cefee568f0b9a825b43f620a050b8682c3411a60ad30b69827142dc608e305e085c74f9d609810b8885f943fca1fe905ae820e415921f98a997c283c10ae088f37e45f4be3e6208b10bb682a4c115a0bad3ce78283c10ae088f31c68faccdea20b030fc187bac13d60bb30fd985bcc1256096b04cd85fcc2fda175d31e78296ca79e0b8f1aa88368cf996229f040982fe43e0a0c850ffc85ec41a1e0a710638832ec1376179b05ad8261c192e085325e79443c196a0b0f06b882be4138a0d990bb08243a979f1fff1c1687e32a79f08e3140b58f3e3e6208b10bb685aec18e20a710bd888a7c2dba0c1104ea5e73e180208b1054987f44f8b27fc505988214c1a760b3b0b9d87cec2f36085b052d8256c17360cbb048382f1c144e167b05038211c184e169706d387d1c18e20a7115fe82cb4f7ba0945058187e0cec9e1eeb06f582ecc18e616f3048d9f53c58de454f04a885cd482da610f065185dd43da60dd90ba0839a42d917d4f8f988268c11c649a50709820143e6e17b0a2a7c30043eda2c6f049c87c3412a2604ea8a7c20043e620c85040285ec418c20a6105485d93e3e621f6d0fc187bac1bd60bb3063985bcc3f56644f04d185b8c141a49a50b8e9a6e4100a2d2f0bd85913e18021f6d1637824e412a24f8f0b9a87c34c09f0b3d041085c74130208a31ecc53e3ec21e) (ReplayFast.packedGroup 6 0x9fd0477981fc175e0c0505b19dc3ba5430a2156508cf341b660bb3050d8284c17fecb2106d0bd284197daca186dc82ffccc560a12fa50dfdbc124233cd0450836cc2f66087305d987ecc18e6097304c58252c3dd6084b04f985a2c45e28f2104488284481a208ef0554829c543820baf06ccaa70414b6c3c1044f63c8611620a91047087d84175e0ca91fe087bc5d64208ef06cc9ef745bc2a9c0f590c7c0c2ff20be8e590c3754146a58bf065f6cc862eda0c935490834e55a420a43072182fdc131eb8210509a8f0417fdad218f4c82f556a421ef763106d487f24208770f87824250a42ebc14110614877a820ccafc90ca315de81b921d720838d5d2419921d6608cf33d24361872dfd6a48610021f316e108375414428e210f48826441b220b9106d885adc3cee1ef705fbbb8861c0209010b589cb5b1c43c6211ae2b98836c430c6f15068284417d1e6219662aa8834c4332630bb6718862eda0c930f3e825f43d1e099954608a243544309996510ccf3514430db30439859cc6b360bb30639879cc3dd62c5ac110c7cc419261fb917e677087ef8235c546107b08618ce091728e3730861b42099ec610fe0843cee1ef705fb822dc13321f396960710861972c02104987e086598ad820dc10f0d041435d8218bb68324d20421e7d04be87a3c133296c10fea82e0b204309997010ccf3417aa555ee010c23cc15e6342305d9879cc1636091317e18eb0b9f830b2304919efbbef831ea107076df062dfa0979148f65f0617aaaf4143e0b43045a2587c1ede085c3c15720b0eede0c5ae413720aeef5e0c7ae4143dabc18fe88238c58de22271b776cf06c38e0a5b062d9983bc78308b905ff68f063d72089ee1e0c22c42d760b870b93831c5eb820a0504e88890c16c62c6efae0c23e4a33609c52b018ce7c4cbe0a050582b9b04e3de0d3b28fd85e6c3fcda9c18b9d85cc410a2089f1480965bc103e0a7906ac687063e6208b104fe8210c1b0a0ba90fd48312415c2081f0bd88227c3de22de1148065b0786821eeaf360c22c416627bdd586061b061766202cfd60f19041389bac186dc834c3b58317d50bb68e0b4dabe16731acd879cc1206288ce960c20043e621e9104c883644172209f70bfbb73061c025c26ce60c203c199a08b6d660ed3042eda16731f688e2336983176d06d9859cc17661e730f758286c2ed60e1304898ed0c193a2650d460d0b7c1705c8c185ea9557cc7f5f0c185ea9e4eb61830bf1063874306e3820912c860c59e418921758d060c22c4152616bb06d38c9042d9a1ecd07367bd06aabe33ccd7a0c5db419260a1b048d82ecc18e6096b0b8d837aca2be1f82c3a0c2a4c166228f1069d85cec1b5a179b052d8214c19767576d9a0c5ae4143dd341862482564679a3cd104a570d0617660db331fd7f506b8560c00dea0c2ecc6ed1dd418f3e899333a8333cd0b398b7344e41cd4199e6836cc10e6167305d9831cc3ce61eeb044d85dac691a21531acd765063eda0c67048b8f63cb7f61f631d468224b62830db92c5f74506177a092ec8a0c5d1ce30de14184588f334e30e0a5b0b5d8369c1ada9e4186d682eb4d03dae41871a9861de882ba41052d85d1da48196418429b1904ee22171ce320c2a4c2d660cb304296e90618b62cb1052d85aec112e41971dd062906111e16b92a0f6c90613725f6ee920c30043eda0d15048a85a943d4a43c70b8e6f1062e2a9840ee20c5c55d7019c418b798a10c17663382e620c3825488222f0fa20c5aec1b4e0897220f8ee83c8834a3f0537691062de60bf305d9879cc3dd60a9b21df66107d702b78157c0822cc47120e3f0b8d87c6c15360bb30fd9879cc12e61fcb069582fcc1b4268bf0faf6be06ebfe08af06ccad603ef039781251f6de06605a08cd1e6265e061926092b069582ecc3f661eeb0f8d9967bb7030cb906de9b96bd7030a212c7f91bfc1c7e302d0f729d7fc115ea1017ac088e242e361f1b054d82ecc3f661e7304b9834ac17e668befac0ec6056b030a6f050887c0c947e092b069587cac17661fb30f3987bac15160c4b0fc1832a416520de8d8c0c7cc4bbbe94810b8d87c6c15360bb30fd9879cc2f560d2b06d582fcc3d42088f3a0fa4a042f62497f066f9c59c1346b281069d85cec2f360a5b065d85dec13f616e706d398bfb65030b310568af403250308b10f788304488da0ad50638822b4155a0cbb056f85e6cff8a7c59050b8b9fcb7f6701eca40f340412560d2b059585cac17661fb30639829cc12e60cab0bd587bcc17560d9b0f5087cc41162088f3a0fb5c0414b616bb0fbd82fec1b4e09e7317f85ec43de2446d063875c0619261fff0b9d8319c122e3d8f059885cc4b7f6089304d182b4410a21f435e809e9fc92fe0bb505c98213416060cad28a787f4b7a031fff066f83134fab60bf5056f734063eda6a7f052d85cec18ce09171ec796fec11261ea104479befc18a616fd3d3f82e5419be09cd3ead8ae4c1a463c9f04b185c7342031fcb0415828ac17661fb3053985bcc1256171b06b9827ac3fe61e9b251f88e2414de5ddf1e6287cc41162741f460085ec4877e1ef1060887cf488da0ad5372f831c4155a0c53065d85aec15be179b052d9ff14d7de0d270f539812b18030a710fb082a443fc2c801052d8319c122e5bfb04499befc3e8616fd0bbc87f342ea5c8018600822c4192616bb063d87dec17f60b870b938369c13ce587f063882e4c120a3633062985bf42ef21fcd25af8e5b4512e0d710ba99937c130208510fa18369497ed75ff84fe82384e5fe1fcb0415838ac17661fb30f398322c1256171b04f585e2c947e2389042182aa42e5217a8a37fc5f8ca9fe71fb0f509507c111d72ff84fe823843f2962ff8458829c43ec20c710bca82414139a439aaa7fc7d7c13420dbd3fcf8223ab1ff0c8d2bbf87d7c1342088f0666835342e9a0e3f056f8337c1b7a2912abbfc7cc43dca1f4d07268b18c1c7e0adf38bf9f9fc2e361f1b054d82ecc3f661e730fe5834ac17e6497f0bd883044155a0ad4a4bfc7d84f4bd)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b8737b7bde04115e0a6f06cca29041c3dbad1856f85a3419bec8d159e06ab4785a216c50fa282f55388222f14968c2f557881e2d184ab836641aadc2d18f50bd34419120a5704db87d3c1c1ea0d154f082334199df4d1ea68ad3463faad850ea68e4345f7c20dc504bb8223da1a208cd070f85ae511a2e8d1bbb7bc3445801c8d18b5c8387b11a30a212f2f7c346112e31d125c3743466e9a6e5ac868c200581a2176cd068c28d50b41c0d1854485a245a05ff5184c288bc42de60df305d9829cc13161e8b1dd17dd4614221f0341c885e0b2ea3301104b979d462f7a099ed3a8c5ef43ebe1f3f61287ed4718a209d6dda8c3004116217910b98832db56a38b513183bcd4316a30da10f9f7cd461b42099f7df074d46177a08b971a8ffc4553c1a351c8a08296d41818351865d85aec1376179b052d82d6c142e0c67064b9207beaa3f79154f06d5462f7adc50eaa8e95447f46555f1448695462ed61e730b398a243f2a32389044d831cc10e62890f4a8c30d43d3208b10b8aa99442ffe09b30b898285c1c2e0917058b85e6c10b60a5b05ad832ec164e0b8706d3822ec16623d4f742887ec4713da65185debbd038ca31f310b798322c3f1617b10654bac83d4a3096b05b582ecc18e6098b0b4582aa578c192518458834242e120c70e128cd2342ed6fc518f39859cc6799dc51ad14bd14338a3310d5c287b146ff8a7c5936f79207b18a317bd6c287d1462edadd410649751461a7608bb0bcd82d6c3f4e1717058b9407b70a38a21116076146146e0d372d2f7a146180208b105cd832ecaf4df051b183b3085c0a2905186d0832fbc0a3c0513d14b6b0380a31f3f7df060146116216bb0fbd82fec170e172706d38279cc3060c70fbc8c7b95fe22ad9105fb82ffc1366b92105ea87a64b45208430fc1827f43e060baf0477836643d42098f06dcb0e44d45217aae1c8c7ffd732183918f7582fac17661e730b7985dcc9249ad918bb68324d4b221e7d04be87bdc17aa5a2904c169647e322087705ea87a65ac21b991862682134116a1f75246f8296de9218991f3088a243e32309995648b32457242e1918f50820043e620a930fffb72441baacd410f488364412020cb1045bbc304c71a0db90f75827ac189a084d2cbb82ecc3f6608b50fba85c6c2d36f4913c0f8296c18a6b7c10b5d8225c10a617b7303f82d8c3f6ddc91ba0f82f54116eef40d648c26cd9923080f4648c30d5de81f491860087db418b6173b06238251c2e8e0c6776108f63c2e620b312dfdb424413021fc1070a8257410c9d091860087db42d020b41070a824f42dc9ff118bf187a653e21df118508bf1833e23af110f7b9e8a35e2308010f9885db41926d21106eaad8443d220d9106d882fdc1c0209010658bc3055e82638d0f75827ac1bd60bb30fd9831cc12d60aeb0b8d85a6c3e169911345a85ddc171a08b74b088a03cb2ee17ed3c0f85a4c2dfa0cc306e68204c2ea61edd11e887ca332231fff045a87a84116e1f8d6d088a03c2eda0c932a0f965dc2fda781f048185e8c1aca0ddd0409838a41b92095311af9655b6c23562b6b08f9844679996118662967bbcc230db30b3982ecc3ce61eeb0bb5a9883b4230cc5160085c5c112e0c970bcd8296c16b67cdee908ef045d82216b90fdb87f556682089f77a06f046518a35c51662bef83d823bbe14df0b404419760abb04dd85e6c10b60b5b069d8351c1c760e47064b85cc416622c0159e0bf5053fc20d9f0b4682e7ba02308b177f0acf053fc20d9f0b4682e7cff8a27c743a067f86ac56e020f7f0cb0042e2e08973fe285e6c14b60d3b2a6fbbb85c0420bbf0b46831fbf7c31fd565106ef8618b674df7ed066f861162ade141f0834ec2e7634410bcd8296c2e2e2c0159e0a7904d16983e18b9882cc4439e68b559e09d37ca9bdade1865d82aec1376179b042d82d6c1a760d47071d8391c192e173105988b0056782fd41345a6a7873ec20b3306628b00413661717044b8325c2f360a5b05ad834ec18b609bb05eabdb83ddc317313fe2ac905bec18ee1c170822dbedc3176d0649beb8414860e4305fb82ffccc561fe2fd70c20043e62fce10f48826441b220b9106d885adc3cee1ef70700824042d620a21396b60b861212c420fe70c5db41926d8e10f3e825f4105e1fdf04c187bac17660db304ccb36843e7e28910f4792e1c60de1f1eec70c7a659a820b4f0b4f85d7dc1c21f0f0484832e50a428220f070c28842e627fc559209537d7742df618428991cb3ec3b3210718be68417aaa7615db085adc169e082f73b0c26659a81a7618f3b85a7c3fbe099977a06ed862eda0c937a30acd843cfa097d0f7b82665a741b3618f4c83685b8c20a21060087cc41926ca210bdc87ee418f2099f19e6824841c6a0db30bd9859cc17661fb30f3982c2c13161eeb06858212c2ed6b621531085ba411661f850baf836e534c2090305c1827f43e5e0d993dee8287c180ac3c12cb7aaf0414b61ef90b9d8251c2e8e3b0176108f63c490a17310b4082d0481f99a618bb685fb419fa244d0f9783664f7ba0bc9050f87ca4b2de0949047c85bbbf8c31f0306f46f18613fa17a8ee30c7cc41b626dbf4630834e52f818c618510b0e83e8c31e990510b41841a720db90b5c87c7c10021f31443087a4413220d9105c8836c5b9818861d83085d7dde81b061d9a0b8e83a0c31f310649bae8418f20877062fb3084e83e541f0baf9148c1b3208b30637822e5f742822119e6832441b666d9f05d9929c3f7436a2906656ee862e720a1f148085bbbd743176d0649a4e843cfa097d0f7bb4e86b4520b82c9d0f0e85de81e3a18459a648347433963375e70e86100295a10f987f68611620b9b16568b2c42f36ada18bf89df139b43176d0649879f412fa1ef730b6656863d22099106c882e45dc4185a1845988ecbf343176d06498290c1c860d4304c98364c17ee0e2f051f82665a5420d390fc2822143faa0a2171e083684197e33cd069482ce41b6617b3044f8207c17661fb36ca087bac10960a5b04219c65c2d76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2389044d831cc16d68970d344eea242e3dc689862d898a51211fa898633b022375134b874f048316c1a8a17450b628296dfba1f2898fb682a4c3f4e17174b2078a27418261c6d144fb08528623d8ec144c36e4f17dfc898bb68324d7c621e7d04be827fc11660bbd2d148360b6913176d06f6a8f0417fe49fb045982885c6a1f8898bb68324d92e2a20906f682fb414860d4304c9834dc17ee0da1065f87a85fe11c089f610957ec7b1dff0984c7b2c84f17e0e352d14ae8250c120a110f81bcc24152233cd04508248411c21f610bd9821cc7f821fb3063985fe41096168b1d307cc2612e60d7305d987ecc19161f8b06c58352c113ecd0905c187e0c13fa0a851d3073427f2120baf0654a1bc417d2df11040f87c14110a092904ac7e42613fa08e179e882a141b0a71970494821a312131f6d054982e6c1ab6204f0bcd82d6c3ec60b63050b8399d8c12171ccf04c2a4c970e701705cd8316c409e179b052d82d8c142e08976304ddc4410a586098477828859461ba0986228321445e2d2090477b2dc594620baf2eef92e1ba4130a110f81bcf452761a209840085db5e012c3f106e282f142f8a1fc5041282b5c2cee1f4f054f82f7c3d321715061aa61041442090911788223c3de61fb306958c0b59462e440f804c20042eda16890f448315c156e094f0be7826655fe21f8f0f50abbc4141daff1861ab3fc63e620c93050887c0dbe221f8b04258312c17661fb30f39825cc3dd61ef30f8d87cac45e22389054885e0c3ec216fd054a9057c2f61c3f18f4cb35c5dbe216d70f3b87f7d7c61edf1faf88295c2d6e082f5f187d7c61b420bd5040087cc5e6e2c1f10630829841cc20a376c28a87c447ce08570510b28c41aae348d0594835ac60e2df10d0f8cd73412e5c1f1ea7887bdc3d4208b77978b3bc4176eaef18510b4cc39de31f03727888e2529e1b6f19a46b9ec41ad60ca90fd98212c17d186f1b6fb8a40411f2c831052dbf7442d4e0a050702abf43e5e30a93059c87edc2f6ed94136fb8296d906216bb05c385a9c112e607f05b18214c15f209c50502abf43a9e3ef715db8653c61442c8f0f278c5c6c11360bb3063987bac16d6348d05c191f7c13fa3620e478c324deaa2348d0594825ac1ad60b6b05d987ecc18e61eeb042585a2c1136dd70f7b8c5db41926be3104be82df414225a29168682a1417d2c771842587ecc2f6633ccddb8ef8c43ede1ea10f47828859a61cb7184fe82385fea1f37184eb835dc3e7e1ea141b882a3b46e31f6d67e082a4b06e30a214ea0b54c412dddd718bc1827f42dfa0ca916ae735c63e620c930fdc831e43eae087705a785a7d98420a210f508cf343e1e17b3651887ecdff61c9718510bf9c312e3348d7df07c5c616161f0b05d9831cc186a171b06f58dd9b02e30bbd6c287f9c7ace20c89052b85adc169e1f4f0417838bc1a5eb6718f4ca7f43ace3f2710ba7b450594e1a671854885e0c182208d5058185ec410aa1fcd05c96a9c611c2bc60e538c7a84bcbe0a0ef938e11c588e209994e38838fc3e6e080f04ff82ffc2ebefe310b5f671c61166e4715a388368413ae249178286d1c6107e374d45e887d7bc8e30da177e882a3b88e30da1046f611c63dcaaeb15ed8a81c41b8a16d70f3b85a7c3fbe0a3f0737824fc1532b130f038c22cda6a1a07184ccb3ec41166bfb0ffd8c212d6c41bfb1cfd882ef4ab3d9fb1e9a88223ce3f65e5ee7d8c38fc3e6e080f04ff82ffc2ebebe30f3d8c324c19160a8b0b4587a2c17661fb30639829cc3dd6084b05b58326c2f06d3d113d864ec63de60df30fd9829cc10961e8b1d306f6c61c6295b1071f87cdc101e09ff05ff85d7c19de0a995f18656c611660cb942d8b16c6177ab4d0c2d8c266593620dc50f3b85a7c3fbe0a3f4e58726c61002176d6f58a7cc4178a17c50fe2820942cee0bdf041f9c7edc3a1deb1854f8317c12bea6b0d758e6ac43eae0a9f0b4f85d7c116684b1569887c3b4d630cb90484bd54504423fa318088332b356308010f98b8ac4110209b10f3b87bdc101e8b316f9878ac799620dc50b6b87f7c147e093f5658a72c613320c356aa86b2c7a6620c8ee658c5db5f16216ed0f76828dc13fe08b34258b4cc43d1d84b18718a7cc3f16308010f98a2cc50e6280b10b808318414c208570f9b82664186ad85111f3a5d447f4580b1d79882e3c111edf318459a7cc657660bbd71a86bcc6133209090fea820042edabe3105e285f143f8a08256e2061cc62eda0ded069b82ffc131e08b3065c927edeaa18b3187189797c93f6d530e998c5db5aa621eed04f6828dc3dee082f0fef85bfd9a6209ff5698c2ef4bcbdcd31e51887cfc2faa1e995aa8754c63eda0a937498824741a3a0b430ba182cdc2fee0a2f67e87a4c7a2620c89052b85adc3e9e8130d898c2ef51921d131ef18837142dae1e770ba7a04c61332be30ff18c28d50fa1be31e128a3243bc6396312f2fb4504e3f6348d05de85dac3e6e080f7e28658c79462dfd11816830d41b4209d706bb82665f7c2fb511ec6a9d43946308b13c5f9fdbd9062e2310fd8911b3c46308b178189c59dc86217310598b10c43da20c710b5d826ec14b60b5b0633bb08528630c973bf7790c61a76edd16a28710c61802175104c082e6cbbbe179b069d928cc1661c831be2c96fedd8a1f031c0288296c18b6173b0633bd2442e620b312dfda0d44439ddfd186d08233b3fa30bbd7df07bf4649225e5ed7e8d848cefedcfd1861f87e4dd2a1f7d184b582dac17660c730f758226c4712f0c0c3e8c266538a1fbd186d0835dc13ae099f0f4cbef8357a308890466825b317a3178d6dc07cf4611c209fd7ba874f462eda1703150085e0c3eba089d0bf67f7462d760b87044ba4945f581edd199f396feb5ba308c551a873746177a0dfec6e8c20042eda1fff06e282f142f8a1fc5041282b5c3dae167704bb87d3c3d3e1edf04ef85f7c187e91d104448f31323a3302d70e8eab44191a1ea10447b7b44198ae8d0ef68e3b441baa0e356620b234530818ed18feaaeb447286) (ReplayFast.packedGroup 6 0xe570f5b824bd6282c7c8e9f4c7ffc106eede8f1f4ed3a43d32bde9043087e5d9d11bde98fffacba59bd2ede9857b82f3d06d1cde9daf485a443d6ebd48daf4eaba5d5d2d1e944f482ef4117276df058587c2c17660c730b8d837ac17aa3766c4f4c24bc13667adf5104747a61002176d637482f142f8a1fc50412859ddadd2f889069cbdba41c7e0db91e627dba62fc60bbd48e875ba613660e3f38fd822e5c3a1c6e9df18b6ba41366d351040776ba7f112d35110fb7aba611128ae8d574c31dc1a9ef688c574f1f24798aebc8d974c20043ffe0b010b8085e5c11ae08376e74822254851dce9f674826cde1d1ece9fc4482f55b0a20bbd320f87cdb69d308010fff83264158a16c50fa2b43a41a020b010b80821842f2e08d7041bac3a5e1d3c5b10f9b6c3a69c8e8428e874f03a42d221eb704bbaf8c381d308010bb687ffd5ad2a369054487a241cae0d4f05e7a5da4125e4e4763e465da611720bbd3b6f82c2c2e161f0b05d987ecc18e60c3506c5837ad54e208430bc785bf41b32616f0fc768da63ffefd6941b4c277d7c61fd69c744af8c43d3e1715061abbd235ad308010f9887ffc3e0208810f4882e443f2e0c77057bb4d44101e4e4770a0a4504799a08b70fbb8296c3e723ba130e3bd544139a17770f9e8d2343d1a0d1504b58389417660cab04da739a611621fff043885bdd76a239cd0607799a61baaaa690b4885e5c3d6e0a776d34c25dc1bee1ff740986a9a797521e990fffbd1a417721f57066b821dc129e0a9f0fcf8317c12be175f045982ef5a6a28991044487c3be8d3176d064987ffd90d20ded05f68264c1a6e173705af823fc17fe08b36dd4a90a390d308010bb6bfea4151216890be7824bc116608b905de99b7bff539ba94fd4a05c43e6d9fa9dbd482f7c1c7e08b338fd822e51ba1b7a9cbd487bddf91197a98fffb350418ee0af70407822cdd792dba98444b4d43375308610fcb87b5df911cba98bf1a0ea410c21f97072b8335dc7531ed751d4c24dc2e6e8130c1d4e36a4177208d7063b8353c3d3e0e5f05afa04c31b53f82904d9838d5e3520d390462836e43d721e9904008287d8f9287c9068085c04146e0d3742147c6a63e620c93751483264158a094505a2a3aa42f721fb9063c87d5c10ee094f054faaf231d5308010f9885db419269aa9054485a243d120c57055b85f3c185ef4c8cd54c20043e62e2a90b80831841cc20a37069bacf25b0a1e2a9c154859dc107eef48c154c5db5395216ed0f7ba6d233953176d0649b04a414860d4305fb968a51252c4296418bc0a580520a5b0f6d87dec2df617fb0b538369c112e1e9772948207d1a520baf06cc823bc3e06089f6344abca44e9e2c6f73e485cc35e530a930fb182d8c10a68b290f9e96fec1a260b830fd3bb7243efa179b0f698fa8c3fb60d3b1d4985cc3165308b10549bf4a5ff9208d30fd3aaf442f36ada106367f4a61802edc9044982c5cb2a20b5b05209757b1a5309fd0470859e41892878904ac794a6c0fea9292dfda8dc411260a17058b85e6c16b6dac8d494c7e9d57120e66c494c7ce41672098f044f8207d9062f0296724704a610021f315f1887a45d792c8317814b00a414b617fb6b1482ce57451d629e77882edc1b320db768e487d0dd092ba298bdb981fd1c921fb6f514c7a658452095f506485aec13760a5b05ad8325df5120a1ee114c5db5f1120889192085aec13760a5b05ad8325df5123cc563e4a90a42dda0a374de4690a6518ac4299662a10a6718abe30fc14c7ffc2efe08ff041b82bdc179e1f9f04efb9d83e05316bb04dd8296c16b60c675144bd2438053173b260fbd243ff9355fb0f8982c5c16b608bb0b98b9f2416618fc985deb2303ef930c351686af5043dd597c98f62a8303cf930c0114d7822c38f931ea1050761f27b79217370ffbad223b7930e1f4de4c7c7dd79328c55f186af2786921f2f06ccb1dc56c41b3c99a46825ac1ad60bb30fd98262c109617290594af185be22e2d0f6e4c2005259208810b4887bdc17ee32415064b47241b6e0d9905db87c0c1422cef10fc2822156de2f7d1531087bac1a5286c0e8e4c5a0c135209fd04708a31417329d490b74bab25ed92a9e170c88210c2d0aa3a0fb64c7cf4691a089375288285c162e0c490bcd82d6c2f6edac985cd822ed6481eac991c49b37c2e36172905d9bdf443dd65edec964c20043e62176d0649b8324151216890f4487adc2f9e0c2f1920bc025e993cff10fc7836642f1e09fd0470aa9c4d9be098b06c585e2c17661fb30f3985bcc2e360d7304f5838ac45e2a670f064c7a858191a0c99920a88238193d9497ca4822257a92a2094da4bbd261002176d05e285f143f8a082505efa6104188a0c851178b482414decb7106cc822bb3693176d0649af8c5dee20b7d0fb7968a41b322d0d06d783615869308e111669a8a41315bd4984bb837dd7c619d498600822c4182a0893050b82c5c2f360b5b05cd822ec970e17910fc8aeb03f2931e8f0447af8c3b293176d0649837b414860d4304c987fdc131e32412d14be224168abe49060a997dc970dbe49d824be9241672081f044fb3926c0fe8e49e34487d8c16c6b241069d822ec2f360b5b058bbca23f4930c010fb6bd5443e7a0893050b8385c1a2e0b170bcd8216c12b60b5b05cd859ec3e8e08bb592085cc41662081f0428ba124175e0d990f54823bc3e0617830fbe833a41a8209810f6487f041aba0e14f424c238413fa16790624a1e252181b04986c287e15671208ef06cc82ebc11c209fd7dc48224c142e0b170bcd82d6c173608bb592085cc4103e085106ac831250f132af105a57ee26b7f6d3410fd38399c103eab898bcd82d6c1a760d5b59206ce26180216830b74828443e061ea905cc826a5331208930f9e96fec10fa0b830fd38399c3efa179b05ad833a41a760a7b06adac9042e620d410f646662611620a17058b85e6c16b60b9b045dac9042e620b31040f821441ab2089f04a58274417660c710538b19439d130e574744c7b5d7c61f6898f4faf8c36d13))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x167f05bfb8d673ab217d7047b8273c3dbe1e7f06bfaf8c33ab3080152ac832042e9e17cf061783684119eaf9905dea26634ab3176d0649a59641bda0a4307218264c1a6e0bf705af828fd20a21ee54f2c82ffc1166ca99064682334131e0cb95c108304b3cb309b30fa6b8a65acb2098f06dca7824113dd6598718b10a32cb30801552c85c042dae0a3757cc85ef413aeae9905de87cdb54b3176d422c87bb43dee0e5f0fef87a843d1e08897e2c87b9516a1fc598f9f82335c5324b87062d8296c112e2c0105ea968a45a1a08b304ff836e53692d4f0c22ce61643dca302d6c2cc5ef55f3198598400a416411021e7706bbabe64177aae990407641673d32bf99402c87d7d7c618059df18bba64e3f5bf99d7cc87d7da732ae99071f6be663ffe9b99055b85d3c139e0bcf0fe783684119eca990fa682334125ea999050766e6797320e3704fbaf8c397331fff49cc820dc15eefbe0e9ccc22e593319399e1cc85f5c11eebe30e1ccc20043e62e9990f488264413621e7752cc8203c11660da13183b2a64191a08cd4770696662fc6b9990fa6b6a641aedb999ccccb2a641aed99998f72aad43d333b4d15f186a6661166b198e4ccc22cde3318999f74c824bbe333ce997df06c6661972176d60cc827b4146ef7c8e0ccefa64177af1713b6f6fa66177ab4d147e467a661b8abe30f74cc7b955d331f4d654c73a662fc68dd0c74cc7ffc2dee085f057f85a3c1b720acd534471a661b4209d740987ea661b421f3f7de876a6613429cc0cd4cc21843f2e0cd751d472a661442e298c54cc7ffc3efe0cff0b3fbb2642e7de299f64c8310c166e17f705178357c187e9c998b7fa04c3d9331fff7334b7c6417721f57066b821dc14ee094f054f87e7c18be095f5f8cb81c42ebe09b3414487c3dd782e14148a082e7c14b6e28906cf87a3553c2a5511a466fc66111235c4ef8cc5db43ffedb1906f682fb41a6e17370ffb82d7c11fec71904448b3138e33e07105ff826cd05122cc4ed8cc5db419261fff770c87bb413da1e7d04be835f4146e09370f7b837dc1cbe177f0f4ca34641166d3510444bdf243d1d8d1984ff826cd05121e8f56e882f557c3291411e66b850414b6087f06d38ee85c5120d6d04e6836fc115a1e8d54f087cf4122a0d15063283895bc31be198f5ca6f23bc330b95168083353dc33e3e90599822cc108a0c4511c48226c18e6087305b5be86411aeaae8fd0cf4fa5a032c419450c8395c125e828963e4628673832fc191a46ad3454432080f40986886712e21f9716b3be223f8331ed7071fac50479899c19846282224798ae41948a08296d2f9208610fcba25c3c8331f3704078cf33883316910bcb87adc12ee0c0f640c82225f2a20cb6e40cec0641b7263fb065b6c066c7f6ce68e80cc2b143e8acbe95ff485a442f2e097744b86ffa61002176d4bf482f142f8a1fc5041282b5c3dae1677496865fa6691a87e9043087e5df7c187e9edf4ada2561d21f36edf4c7cc41362080f58a0baf2397d3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x81d986d082ddbfdb31fff5e6cabb641886db59047f6bb663ffe9ad90bbf820dc13be1e994dacabe642e7e0bbd1a4682bfc159a7dfb0b4766b67aeb2c2d9796c87a843d1e9b58f96cc7a65c6b20abf06c787d35533217fee16cc23341b421f3f634c6f3663ffe167d0bef87bfc3efe1e9957cca6d64117e1f4d66e8653672eb2f8d90b3e85f7c3dfe8130fc6cf63641b9eeb58ec6cea36531b31f4f0717b2d6351b3da690fffb3d642efe08ff067f830dc13be0ddf0f5087ffc1332af9905de85ef515328e990b9f73d67c752d7596dac8310d3931d759861fb6d632eb31fff043085e5c14ae0837071b82cddb6b31e9971ac66d663d32d858f5acc25fc3d328b58e5acc20bd02618b598fff87f5c19ee) (ReplayFast.packedGroup 2 0x7ffd17b20c89072b87adc129e0bcf0fe7828bdb6b18bd98f9887ffd7bb2169106d887e5c2d6e0af704fb85fddb6b1bdd98fffbe764169e0a9f0b4f85e7c3f3e0a5f04afb9765cea2fa98f2ecc7b943d421f0f0466b2a63f3b394d94cec8295d31b199d9d4ec87b5d3531a9d98fffbfb642f2e09770b7b837dc3fee81d90fa6ad9c4181d))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [23, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b4 : f 4 = true) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 41, 54, 65, 77, 79, 90, 113, 144, 168, 193, 206] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h41, h54, h65, h77, h79, h90, h113, h144, h168, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b32 b38 b39 b45 b56 b72 b84 b96 b103
