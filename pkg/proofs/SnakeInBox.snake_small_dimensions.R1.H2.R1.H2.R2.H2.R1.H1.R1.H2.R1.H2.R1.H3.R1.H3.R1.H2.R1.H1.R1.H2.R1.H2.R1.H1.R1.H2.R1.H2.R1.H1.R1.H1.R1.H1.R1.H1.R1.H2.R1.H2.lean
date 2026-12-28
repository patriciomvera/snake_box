import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9329238147) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)))) (.fork (.fork (leaf 114908697059465) (leaf 120899075936032527735685256)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 122713866609000723063652486))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595979)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 12550643867)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 30239724216359)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716168319113))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 64324987297813))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926090784102505085681668) (leaf 97926681115943859833552900))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 51132727140421) (.fork (leaf 59928551661581) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323533))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 139034586759936223286427788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232238784527) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)) (.fork (leaf 1761367) (.fork (leaf 103367511405016791359471638) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 141302345490641)) (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65427854876743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722499121)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440295513) (leaf 66528306077785)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8523833451)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980598971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4309257) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4243795)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680)))) (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33c999d08778a47930a0b0fdc4f726106608aa96e4c7eac2cd608330599829cc18e622c890e4c200417120a81055885ac4149216d70eeb8dbc2459320b106444f32613da0d5d0f2e8932612c638c99fc882e0a51931e63051e87eac10660b2a97a4c30045dc21feb0bf58290414a208b1064d87a6c2bd60c1b04138361c4dc131498ef582fac2f353e498bf5829025c931f7113244d9261a461e629324c23c41a453a498400827b4166a1e210f8e8222410562449841982eca70931fb104614a12618420bb89824c2d942d0608ab0b55820cc12660a730425882c4112923899eb885fca7b1309630b1c87eac106617f29cc4c20cc531317f30b1c4c62616861de290c4ce78415353e898bc485fe412a208b1064d82a6c2bd60beb04ad8236c61121ec89244c2dc43c9138898ff585faa51131dd50eda4c226135a0b289044c79b415d93f09998487eac10660a0b0bdc82a644c11330984f68238c3cc60963041e8270c2f720a0b0b05820cc1466317104b58c4c24c1308e30fd5821ac18d608330519878cc14161e0b0f3585bcc3e160aab0fdc85a0c16ca1de50b328778c180a0893048c8b7c6190a17a69af8c238c3fa616330419878cc3f56317106b5894c26de326b10f8449bc6416208889d78c778c13860d529978c7a041ae21e489e78cd3c42d052cf18419879aa69e308e3045582aac10661e330f35831ac3bc609c30f3149dc619521fb89db8c7a042ee2337185d88792246e31fd31eb8c20cc62e12d7198b8820cc14e620b118e88222262e308ab0b41485c616ca36709f38ca74413d92e718ba1821c26ce309ed0fdc8282c2c1608330519822ac3f560c2b12e8491c612c6165d0f8e4a1c613da08e30b2e8350c57621de29bd8c2544193608b09dd8c79443d912bb185b285a0c3f7208ab04198282a6b63096b0ef1496c613da0a730f39820cc3c6608ab0fd5828ac4ba126b19558884c275630c8d06c14aac611c60bb30fd9831cc10661e330599879ac1556166b1a98482c6171209690b34879226e6308e30539835cc10660b33045587eac2ed635318b41894c63cc6096304e18c4c611261de29098c27b41766285104f6831cc63a20b330b2e859ac12c53c3185c48238c3b920bc9044a82d943bc60d431b084ff461002086106b087a024fa309ed0fe9834cc10660b33045587eac3c5625d184b187c7453a3165d0b414c7463f661e33055585a0a5da30d430ef14db463c660a2a9368c29547ea22751068c8319245a315ed0b6e8a34259a308010ed0829843d0138d184998352a51a309dd06294c3462c061f190b5c4fd462bda0a39069e82f624ea30ce30f5687e4c141933518af68854410ba0d5905ec830e41a32163d18a8c78e41af121518af6820d42e32080d0fae828e274a331c113e08d08444a316b30f59820cc16661e6b0f5588c8250a31f1d0419820aa40a316831fc8cda4418d52f9185e187c726f23093305f949e463d362611060d87ab447230d870f764f6463e42098896c8c7fac16b61ec892c8c7fac14b53991859087cc25323087518c8c2aac3c66094a9f48c7c743ffa0b829b48c78cc155526918bba82032752330410f644aa46133e095104c748a462f120ce305ad879ec130e0a27177087b242dda08690f368295410a617129d88c593c12a20b3e9988c59443ca20b8e9e88c5e24402208b1064d87a6c2bd60c1b04ad8361c43c12e118f3d829526c2317fd04c9498462f120ce3064d87a6c2bd60c1b04ad8209c1b0e1ec90b89879b42dd920118600834845f412fe18ff585a6a6fc31ee50b8949f8611a60a549df0c30042bda0b550faa8267c135a1eed13d087fd273c30beb0ffd4a78611a6171298f0c79b42e2521e18f6487ea42dd92ee184c38289c4dc33a010f764eb862bda084705e38217479c30b630f1e87d8a69c30c010af687fa43d4e0c97067b8203c146e1ff90b088aa0417b21feb0bed48d8610020b890f408792414421e6905184a5861a6a0a5905dc485862cca0bc505a24b98615460b630600857b42b8e17c70af58306c13d617870fed8217466821759061c8fe862dc22fa18bf0829026f430ad50f7a49e866c421ffa9dd0c28cc2c160bb899d0c28ac47431e3306b54f6862bd6168696d0c30042d0e21410af5827841022262090d0c27b411c61fd3115089f024d4309ed0471829cc638222a18419833f446012ca18af687d7415ba1f629c50c2d94177128a198a08360c7442081504b582dac146609330b058302c5081232198a08e8827a4309f11690c279418d1352184008d004171139218f19858ca524308010bd08e102424308f505ba4f8862c7239009710c2fac1275362185f587a1a4c4309eb05204e88613da08e30f418360c19fa2c218b698778a6843080105c48d7043d021f510bd0828c449820d690f2449f0611c61fd30b19820cc3c6608ab06b58ab026b830b890f308a30449821e4898e0c238c14e60d73041982ccc1156176b1560cc5043bc616d306c14f3062f1208e90b7487b2249831e690668828c251830d6905c8858c24183085b052d857ac3fd6082704c38ad06740216ec99a0c57b41afa167d042e4b506171208e305248778a728316d30bfe82e0a62830ad306c1485062bda168704c3857ac3fd609eb0bc38296c2fb6085d06c4859f457020c389c20c79843d0128418b1c82ee2608315eb04ad481063e3a1e810f1582ccc1a652781841987eac3cc52b818600857b43eb20d3d052082b04147125818b1487bb273031e7d061c4a6063ffa1e8298c0c57ac3fd609eb052d829043be209889d40c7ff43e392a8185138e80471012281860085fac14b60a410af8826227103169b05ad8261c410308b10f988bc062f1216ed0f7687ea412521ec89980c57ac13d52301845587a0a7a030a25043e85b626a0315a50ee28225272030af90edc4a40616ca08789880c2d64148121018f648774414812e018b3282f94180a08849d00c900419c52a018698829e419712201840082e241a5e3401940087a02480315d305e985c4a500316330f19879cc3c91) (ReplayFast.packedGroup 6 0x3d958bc48338c2fd637290ff5829b416b60a27177089a143d9136959c22820024d2b080105b08b392552b080506a24ca562fe60a0b1f104f25610020ba10b3087a02492b334117c24e25610b60a5b0f2d857ac3fd6161b0bc38209c130e1fc712d24cc562df61efb04fd857ac3fd60c1b0bc38209c130e17c712d24f85616e21e6504a24d85614e61e730419878cc2be60a2b1b5285b62582b0d6b1aa24d05613ee177d0600857b43fd2081904fb820e4105a27e585ed85f6c3fb615eb0ff58306c104e0987177085f1c6ac929e584f685f7418b121e58519827ca7dcb354506c14bb966f2216d89b72c57b4143625650b0d825f414fa0a47042e4b39618c21e809a72c20043d0208e11472c7f4c106617329072c29cc3c913f658bc4827ac2fd615eb0ff58216c16b62ee106c48b5962c521ec89ab2cbe142dd9256584f585fac6e5215eb0ff58571c144e2f851770499963bf217f90f874a9963fa616330419878cc17661e731378491963d920a6d13424a19610020c2b0b15878ac14660933059982a2c16160d330f40820143ee209449ad2c5b34117d25a58af6820b43dda16ed17c28fa9614fa097d042e4da9613da15bd17a24ea961712082b0515820cc3c660bb30f398ec92494b0b330f1587c72514b0a55053d825ec2bd60c1b12c287a6c11613b258f24882c42ee208889192c2fcc628a08889692c2fe41b1d35259d2888f14724b09ed05de826f43e39212585c4820ac14561e2b0419878cc16660bb30f39834cc3c9220b11fe885dc4161128258b5987acc10660b330f3587aac4e8927c58600857b43fd2081905ec48f1610560a2b0f15820cc3c660b330b59879cc1a6634209f62c56b475892ec59c90835aa6d8b3dc9053949b1610a20b289d62c25b419d92ac58671827ac2fd615eb0ff58249c144e36189c62c5aec468a0aa3056248316189a0d4c9fa2cc1e42df52f458bde87c726e8b16bd0bb149d166a8a0b829da2c7fac144d2b458b1987a02668b2685059448d16173616bb0ff8833126a8b08e305698b082728b083306754a5161ae21e8098a2c24cc10e521458f2c825e27c8b0d350f404b9162e060d789b22c7b242fa21f309d22c7df418712a458458886243fe9224584b682bb2788b1e510ffa4b11655020a751222c7fac3df5384584b087e844dd235f10f404fe1614da171297c2c338c3ec6176306c98ae1616a6171299c2c78cc18d61e629ec2c36245b0b259115404d6162c360a4692c2c30042f1209eb04ad88616148208510f644ba1614aa0ae50b8949a162b5a17129d42cf72417052a858ffe8cc42650b1feb0b4d822c2790b0c2d0f6f4b21617120d690f3487922710b09251a704a21610b615eb0b5d48216100228490fdc4bc1613da08e3067e85a0a760b170d044682dd2660b08cb05e585ab42be92d058b6c878cc3be525059fa882172720b08010444832245c9222049f02ca64417052e05851c8fd444c0b0b7d042e4e81618360d869502c26b44f21320584468300a440b38490f404f016180208270513857ac3fd60c9b0bf5822c47ff30a5105204bfe610020b8919dc87f9412d21669103c8bbe419021f11044885f9c479208330fd58af227df31e7d042e4bbe641620a730b39879cc12e60d730419828cc3c660933059982ecc2be608ab0fd5876cc13e6160b05158302c2ed61e6304b18f9c4100209ed047185a0c19fa08930ef18270c3b8615c30f8e824043e020af10f84858e417720a590b6c87c14440128798b3687b2260f315eb0413481e6100209ed05f485fa4154e20b11dd0859ca6773080104f68a6e43c021701040e858745c3129b984f68238c647235391f9c8e0e42dfa0bed060e85a0c54b208ab0555820cc3c661fb304448322417623c589f9cc200417121f11044885f9c14020d0113b48b86440a233089a9cc2004171209ed0471833f470721f110448828041a0227691f848b8626473080104f6824043e021fed050e8d06270730801135882224191236d905d889da454b235f10f4085884104231d910ec8238c3f56096304498a3a263b3317110ecc20cc141629890bdc4db665eb22ad911c4858e255b308e3106c87a4c2c7217f3041987a2c3f560ba5186cc5c1412c520d9930c8e62456b12f59912c895644c32325915acc238c2f161fab044a8258c16ca313092acc27b411c61e931e2c820cc13561fab04b185c142cba08c2952cc81644dd1325984198f16244b33d711e2cc2e2414e60a0b0f24835944ee12859840085a04439120598400827b411c617010f808ba6419fa1ee30b41822ac155608330f19876ac3f660c6b04448b9243cc52e998400827b43e3a26b10415830ac1112083305198588411e21f71041087eac2c160bab14808d9226e3308330519879ac18961de30401877527a3308e304b187eac10d608330519879ac11d609930ef14b8663bee34189b0cc314c2e25261985c4879ac2ed60833059985e2c1ae624e89a0cc2004171209ed04718dba419021f11044885f9c10921f1d1358885c410560a2b0644820cc3c6609b30fd5835ac12c61de305a1821c26dd3159f1374c200413da08e30f4087f4c4fa20833067e8c5c249d31e4906b28225251d30bb304d5832242f6208c297b4c200443421e8093b4c27b43bda0bed0bf687fb4103a21c9109889f4411120c8911d48200417120d01047887dc441521dc917d48258c3f56086b0635820cc14661e330f35823ac3f163c3097d4c27b41a86165d18948c1245a521e6291d4c200417121e810f8882244109221711d5485d0c50e208710f35820cc13653aa984718258c3f560c6b0419878cc3cd60aab0ef185ff42d0530a9850285b12415308010680835c46851372984f585fac2bd61feb0b438289c56813d2996788778a5a5308e30ef18348c12d60a3305d54c4a618d61e3305558f9c25c5309630bae821ac1466092a9514c7ffc3ece1f8d0ef34f0a613da165d1ec44d0a6171225b10f244e0a618ea319105c14c0a613661fab17388258a5f931fff043882ab42b4a099295e4ccc246ce1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9630f3185f0c3b862ddc9341c2e24567a20b11d81878142c0a09a504b1879243f56166b041982ccc3c160c73060282dc42e113b0385c48a3f414a62afd0ee1882f412ca1e630419821ac3fa60c8b0415833ac14661f450bb987c2c12e20b710fb8833c43c92360d0bd887a142e86159f0400827b43d023fd10f8e8790417ba082906a98a3243e5a0bad0b1a822fc617a0ced0b43857ac140e1ec704d18233255fb1faf06028782c16160833049987eac2c562d6c947ec238c46fa0c050f058342c10661e330fd5835ac6312096291bec2004171209ed0471882f410660c8b0415879ac3bc60b4304b1821ac18d60a6b0b35828cc3c6609330599856cc3e160bcb047587e2c155608b306a5831cc3d0a17b10fd8879243cca0b711a8087d1411121ef90be188af43caa09550f80823843b6a168d06418bf22457b09ed0f8e85ff45c523d1917e482bd4150530bd85e687b7a417b0bb30fd58258c3cc60b05042285c22567b08e30539879cc1ae608330f1982ccc3f560d0b0bb58258c3cc60c051b1ec2d0c61e9263d9eca859b46e512a3d9c408e2244fe9223d9c4e82c542fca0c150b5f893746bba08ae981ec2ec410521e4106444bf7613da08e30f39835cc3c660b33051585dac5bbb2ed10f8e4d776171208e311ba8778c3cd6096b0bb5820cc14660b330b8582a2c1ae608850bd8879247c2a0a6e926ec2004171208e305718e9b43f5e162f17ce8594c13863c5d16b6820ac18560a2b0f15820cc14661e33059982ecc2e1608f30f39834cc110a17b10fd88adb43c913c5d84f687eac10d608330519820ac3e161f1d0ba1832125f3b080105c4827b43cc61fab0435859ac10660a33059987f4c14e6082b059587c2c18e60c85044285d0c2f621fb10f8e879243d020d71051e87f041111389d85c48238c44da37ad05718e9b43f5e162f18b6820cc3fa60a730fb9820ac16560ceb10588b5b410d60c6b0b35828cc3c660b330f8587e2c15560c7311768c074110a08950bd885d943c91301d85c487794134a1e49064785ca447da17090b548354a47db080104f6876c43f621e8106b8822242b423fd10fe0821bc3f1a3e890b41828f475020c6e9176c2004171209ed04718794c2ca609c3044a87c74134a17430f24885d43f622b6d8f40835c411121dc10ad44b5b613da09630f3185d0c13861f1c98b6c5cac11561fab04b185d0c4cdb324d0b414e9b612ca1dc313c08d3d244db2f0506b787abc11560cab0419828cc589a1f0b04d285ec4110937ad8400827b411c63c2d041987f4c14e60c8b0415879ac41621de311ba858bc1a5e2c4d0ed28f4b43e3a17c30f3185d1410d60c6b0b3587dc414661e33059987a042ee60aab063982ec419121e41041485a4c2d053d2d840082e241a8617fd04b18b8a47a32086b1e6482bd417920a3316e48312c7fa20b410aea4f0b611c60bb30b8585e2c2e5608ab0fd58258c3cc627cd04498c5c24f9b0b8904718778c12d60d6b05b585dac14661e33049982ccc2c160a8b06858302c1ae620b11b2687924719a162f1f26826942f622e01044a4e336419a163905dc8cd32419b166519a64fd3613da16f704bb82ddc769b17430be187c72669b0b891b26879247c9a214d044a859142e1217b1045748536671a08ae9f26c8834134a162e9b26cf8542c5e174318b88c936640a0d829126c56b418a53c4d8ee18798a589b0b8905398322c7c2a1e489426c29ec6602204d9fd0830027f1b0ce30f3d8289c4bea0a549dc6c32ec1376270c99c6c2e243bca09a51a7a8792410660b7105d987eac61b217089f46c22142f621e489b46cea4414f5268d8b468300a751b39f504714aa3611c61e93054989322791b08e30f298d2363cc6248d9fc88360a711b177904bc85cf42e05208d85c48a3a411120aa90f2449c36140a0ac49d86c82c4561b35b505394cc36621a0c009186c82c412120a7313da822124a1b08e30505879ac4769310d8f98822c417a23ff89706cd6d43cd5360d85c487eac5b9208330bd888392441b08e30ef1879ac12d60833051985e2c17161f65044a4ffd62bda17db04238b8124feb0c010f988e95467eb0bd1052048fd62dca17d1052a88f543e6125f58fd285c4a73eb08ab0fd582e0c112609629f7ac3004102209e1052049bd6144e3af593428bb8255eb0d1905204cbd61a520a54917ac236c16513cf58ef18200c150534f584718322c3cd60d45187ac770c3bc520f59fc2833b27eeb17d106344bdd618e20a409bbac346417b127758bc485a6c16b6364499bac5f443d91237585a18eed45cea09629abac78d43b6a094b14bac78cc15560d8290bac258c2d0a2e758435828cc3e152675860082a843e421f78993ac30042f121f31045882f442fa221849c3ac26241b123075860087cc411621f210fa0829024f6b08330b854eed6104a0b430ad283212476b38a10ef14f6d6104a1e7696dac2544116135b58419822ac1b0539b58f4d8e8143dd931b58400822ac15561eab0419878cc16661fd305398252c3d662b34965ac778c696b33a10f8e492d612321e849c5ac2564187128b58412822ba616b15c10520482d61ab2085c9f9ac57b43de216c50662822f43d452b358f408a484590a08750510828c26a6b1fbd0f6f494d62f8a1fc30f314a4d62c9e3a55062882a6c5c421eb89b1ac30043e620c9b0af5827ac15b60a410b78831a2686b17750606490d62d863ae09c1ac5e2445221feb052d826242f520ba90b7682954170e161b06bd48f5612f60c1b0f4d4b7562f2617129aeac2fd4138125d58bd485bb273ab15ed053a824f41ae921d59d0085e24104e1e270af58586c10b61f5b0bad87b241aa20c71059482db41b1128d585c487eac10660a730bf98282c3c921639066887ee266ab178904f585fac2bd61feb042d85a1c16b60d8916b287bb27cab167105944b95619721eb9132ac7b7412053a558628822c254ab0d8912c88bb8244ab0c01061683624131216ed0b60830243c9a0a74902ac5e2413d617eb0af587fac19360b5b0458859443d91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f304b18798c14660d2f0ee1825ac631135db84f68ceac12c61fab0435831ac14d6166b0419828cc3c660933059987f4c19660a730f7985fcc3c160b4b066585f2c10561e6b067585dcc3e160bcb049587cac3f160aab0459831cc74b617e70b6b830745e0a20b1057c85be45a253a5b98cd8b66c57360c051a2d8e50c70b5345b857c85be44645385b84008ee6c61c6232310ba87ec4707217c10f404ee6e77962a2a95cdc200417120ab10b5885c225b370a151ccd8f14c3d2d399b86028b7c44161319b84f68deac79d61ded0f4c830f43b321799168d85a0c1b06249b0573882c24937080104718ac6c3d0223eb04a085c24188a08950f498c812563717a719028d4041b0a2374968dc20043df20b15060a8986c140217a7064287e147f460888930dc2004171208e30fff87a0447d609410b8482dc419e21e490ae88d10c57d61de3063685a4c760a0a8295f5c238c15c625ea91f5c2e245b92088905d8892224bd7080105c487ffc1282170905b8879242ba2344306568223415060cf504864f3ae13da1f1d187582be42df20b1516894c3ae100208e3066c899ac41622d130acc89ba42cca383905a0825042eba17090bfe858e43c8a1de310b88c5042c1a0d529335c2004171208e30f88822441a0217a7062c885c42cca2ff90ef18d4042b4a09090f424deae10020b89055887ac45e8533ab840082e246e263573139582ac42d621eb10b6b8caac3d2d3eab85d9831cc10660b331279859ac789932ab847182d0c68460885050a85c2417660c73041982ccc10561e6b0b358c90a4e57080114a58d4ac5e0a20f3055585f045a09352b84008a72c2f4e3bcb1515882c43ce636150f1985f0412c22b449515c2004685617c10b1088c942db1342b9815820cc2be636951e804c0ae10021fd30f7987a042cb2096114dc4ef2e100209ed041e8d7c413321e630f40829ac12c22ee494e5c2004168617431e618f4042f82096119658d7c4584532cb840082e2413da08e30f8e830ac14561e2b0519878cc166609f306b5834cc2cb21de30f4082d943e2208911b384d52e142a090904424e52e528608e294a5c5a6419321e9910798e92c168617431a294e92e6e161fe504b4859a45f1608330af98f40412c235210b538359c6b161da697c5c782c191624f304028770c3cc60b450535878245dc9358b8bc48338c2be61fab1e80894d42b42176104d387b9c3ece2a2905e68a8f419361e9b0af58306c12b6082706c385bb43dda166d12324dc2e10020b8904f68238c4fe60a0104248c82c3cc61e450ee18291449e6083305d985e2c2e120895181482a4c5969320b847187eac10d60c6b0419828cc3c6624f304c587e2c15c6096505d2822524fe708011cf98798c3f560a6b0419824cc3fa60bf31eb94e7ce100208e30f228770c148a24f3041982ecc2f160889044a8258415261e8117628778a49e709ed0471820ac3cd62ddc9079c20042fce2f05045582aac10661e330fe9877cc7ae71e8104b08f4026ae727330bd38c38c3d2e1eaf04f68f1cc41620a73041987eac3cc6083d0ee18bf7278e7080104f68facc107a1e450ee18eecc4d62159914dc89ba4128217089dd9c200413da08e317718350c2cba1de316b8825ac2f820a3304f9831627d6708e30f3187eac10d60c6b0419828cc3c661e6b0ad587e2c155620b304b28910c3bc520b384718225415263e71046149cce10020b8904f68238c1686174314c98d08c68a638d31369820f469e237311e788aac41b061e630fd5821ac18d60a6b1191820cc14661e33049982e643cd60ceb0f9587e2c11661de305b2822541aa609a50b828300c191217090f4685a342d6216a90470828043c9126d38400827b43e3a0c2b0519827cc10b20a590be08816271a7080104f687f94142a3c5310a9820cc3f561e63041e87c7418560a2b0519878cc13e61e73052c8340441612153840082e2414e61ef3105887c4411220d0111e487e6278a7080112c982e2268a709ed047189d0c3bc61dc30f3187eac10d60c6b0419828cc3c66082b0f9582aac3e3a324d1e784964e15621eb104424a64e2fce16d717828789411560aab0b55835bc10661e330499829cc3f660c6b0425882c43cc60a450f228fc4e112a17050b844dc4e15f216f9058a85f94182a37c30b5f8b84a5a2708010fd5859ac10660b330f79831cc42460c589709c2004171209ed04718e38c16860d43064985e9c61c62ee30f3187eac10d6166b0419828cc16661fd305398782c1916082b0bb9831cc100a1f1d05a285e6416e21e811a21879225dc7080104f6820f43c8a1f1d0415830ac10660a3305d9827cc62c538e391d18838c61c71e250b174838e100209ed04718f98c3bc61e6b04b5820cc14660bb30fd5827cc3cc6083d0f228c58e18b217c104444f98e13da1dc30f3187eac10d60833051987bcc3c160c8b0ad582014168a1f71062c877b411853fa3840082e243d0208e10f8883244191a090c91d1c238c684622a30ef18ca8c3b861e630b3582ccc18e63aa30fc282c142e113aa3844287ec4414532a39791827b2454709ed04b589d0c1466232304f98798c107a08589051c27b45c462f2391918798c5ada083d06158879410b12323840087eac2cd60833059987bcc18e61f991091c5f042c4208889711c20043b861e630fd58f174106617990fe98b08e15ce1e809a11c238c2e161f0b0419828cc10561e6b04358c90a6f87080105c482ac42d621eb10b8485ecc3d2e0a330f85822127387080105c48dd0c2d021eb10b6b8fd0c3d2e1e250acb8e9b44e862d409e61c238c2be60bf30419824cc10561e6b05358c90a7e8723750f4b4bd0e42ea1e969ba1c2b9c7085274384f6879ac1ad608330f1987eac145609631da68798a72871e2504334a50e3c160d0b0585820cc3c6609330fd5835ac2c56324396b68778a44873da104ad4f10e12c6363d0f314d10e607a08009221c224c2d05384384f68238c19b21e25111e85afc4d06162f0697820143c160d0b0585820cc3c6609330fd5835ac2c56) (ReplayFast.packedGroup 6 0x1feb0bf58296c13120d89183a8c0bc19361e9b0af58306c12b60d8712ea87b226e5f0bf70ecf8ccbc565f17d30edf4ccbe3b7e342f154087fac2fd617db0bc783004445e17a51d6787cc411623a550f9c8290411420bd89117c90bc605e3d850b5b4d0be145a16b69217c5adc145a27ce9417c76a43d91302f8bc4830a4600d3fcf86718e2dc6fc23a8e93e7c5e2455023d851c1a87fac3d922055052d8256c131229cf8af58326c60e921cf8bc48f61413120a29183a8eb3e19c61e9b13088306c10a623909667c27ac12b621009267c30042bda0c9b0b4d857ac3fd609eb0bc385f6c18720a39058c8346410ba1f5905204d53e2fd617db061c828e412b22af490a7c20047fa220b105da85b54109a1e8104788593411120bc50f114d13e139a0acd0f5b4e13e3caa09550eda4c13e13da08e30fc18210c17fe16630f698e322571f17891a4785e944eea1feb0bf589fd419360a9b0af582fac12b60b070f64876b441113a8f91fa82954514a097b05e88306c500d348f860085e242bda0ce31c07834a43c520a290576822c416a61f53064d82a6c2d3615eb05f587fac13d60c3b059d85e1c3c360ac705e3878e42ef20bd105208cd041ac616c304ee857741381380f93ba831943fd61dbb05dd85fac2bd60beb04ad82a6c64e933f78b438cc046b4d3df78443897dc6bef0beb0ef5497de3e0e08870af582fac19360d5b193a4bbde3dda24950b7649bde2f121ead0f7685a1c1b0e15eb060d8256c3d361f31045885f44776120f78600857b43e061e950ae98e804184e38b705f5820641832159d0b9d87d1c5c8929778b6182d8a62ef35a713fa87bb4193630411c53499de3d6a16749d3bc7fac2fb627c4993bc209c3c4e15eb0b0d8326c2d0e175b10404a1de105a1dbe983bc33c43e892077854285d0412312fb784f68cedc12c61e630ba18be42676f3cb704f648ede55021feb0bf58d69c3dda38a704ad85e3c2bd60c9b151e4bade3b860b71053185c24160a0b44995bc27b45ada3cb78ede87af43e3934b795cd85c5a496f30bd045f4e2de104e0a270f13857ac3fd6161b064d85fac2eb63274959bc2e2411c60895149b8778c12ca176506028fa32526f0b431dda8298c2f0a0c04971bc2f6c4f89363784718ac9c47ce0ae30f8985694168609630fd5821ac18d6166b0419828cc3c660b330fe9829cc1b16082b0f8587e2c15560c7316038c75c1006088d05c14c75e171217891f2b878dc3b4e1ecf10588ae9c112a3fd1053285b3c3e1e095104588326c3d3615eb060d8256c104e097b1d00829542f4a1ec9130885ca4179a1e490fb28573c2f620cf10b844f95e13da15ed06c185a0c191a0bfd0bfe87c7417ba3a171fcb822dc146e0cb70b1b8d05c156d3f9790588225414ca1d9f134b8e804104e0a270f13857ac3fd6161b064d85fac2eb608b11b538c9d412a20c76934bc30042bda0a3f1b938e25c3fd61fe9040c85f6c17b138978af68dc9c3fd617eb04238cc3410ba0c9b054d87a6c2bd60beb060d877ec17761ffb04bd85dd414aa3617040682f543dbd361784a88794418c93a178af685a9c1ace1f6706738269c682f372704a887fac11620847064d82a6c10ba15eb05f582f543bf61ffb134848f9e7296342304718fa9c111a2067041987f4c14e61f730415879ac19d632070ef1821ac18d6166b0519878cc16661f2b0fc582aac18e616831b3382b9c171209ed0b5b882c41806174304ae8aa9c112a09a50f24821b41aa622ed0ee1830126ccf080105c4827b4156216b10f5885c5c57361f09050a8d52c580e0b5d06014819e2e5608ab0fd585a0c12c6174306014ae9e10022dc904448d8343f6229449ad3c5a1c1b0e15eb060d8256c3d3632749f53cd6d4491a32069b53c57dc133e32749d53cdec43e1d2aa785c48779412ca176519a34b29e12c60bfd04a18bc9a714f17890671856b410a623f50f644bc9e10ca224c9b93c5a6c4eea3b278f28822c2564f26b1066c8767c4a4d3d278f0587c2c3f162f469293c200417123bc7044087c4411220a0106808229c5ff228271e13820cc4c0d3c2784718282c3cd61de305b287ee2504f0b4304b1831ac14d61e33049982aac5c0d3bc784f68238c448e0ae30ad282d0c12c61fab0435831ac10660a330f19829cc3c16082b0f3587c2c3f160aab1d108b01c5e8e0c8d044685a0c2ffa1f1d05ee8b51a5e8f0b891058822542cca0d6519a3c30143c9217b105424b51e2bda0a37065b858dc156e095104588326c2d3615eb0ff585e1c7fea3247858c82172448f34231c4385adc688f09ed04718ba1c3bda174312d88258c41621fab0635820cc3c661e6b0fc582aac3bc6168305b28f0a4112a367104d28274468512e8799438c81c1066172b0455899b2650f086b0635828cc3c661f2b0555899b2710f080105c4827b43d621601058085c5c50b22b9b050a8d52c580e0b5d1303820cc105632070f8e829ac69e209331703ceac4116608e09303c5ccc11563ab104704c81e11c6082b0f358c90a580f080105c482ac43d620a849403c7a6c3e6130078b148e6d411613ffb8600828e4187208c118804efee104a1e6295fdc2e2411c61f2506024f7ee16861e8496fdc58e44a1935fb8400827b411c609951ce18d76c12ce1f970b2f824043e021fed050e8e9ec3fca0a15058a825a42cd220b10539859cc3ce60d730419828cc3c660b330fd5827cc1a16176b04b18798c7cf61dc30ef182d0c1a5d3e7b869785964180a230d177c4e9ee64f61e250fd74c9ee11c6303b155d8258c3f56086b0635829ac10660a330f19824cc3de61e6b0f9587e2c155608b3066c831642cca34190697822546a0209a50ef18a354628208e1134685a0a55770cd91c5d4caee661a0a9b13c882fac135a1e51117a4e2ee11c60d2f05a1888ec2cca213b0f3187eac10d60c6b0419828cc3c661e6b0f9582aac3bc63141190285a0a427708e30ee1879143bc61e6b041982ecc2f163f12911dc238c18b22d1304f98798c14661dc31ad84c0ee11c60af90b7c831645a26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb183a5658680c271612cd082622e2c30c010bc482a842de21ec90b14828a4f4c21feb0bed8211c8cc33341061c5e98619c61e7b04c38289c14aa29e1067658986100209ed0fee89cfc3b6a0b41043a5d1863ffe381f05ee8588cce4240a121d085efa90c30c9b1267941862bd6178719a0501862bda4ec10bb182d8c11ba33410bc3857ac198e16c2bdd0c256c16b615eb0ff58571ca7435da12c6058e861b1243a1b29082622fb4359a106c4576862cfa1762b6d0c30042f121ec90604831c42f3635f705205668610b61e5b0af58586c2f0e1fc719a085d8afd43381f05ee963043fd6169b05ad879ec2e0e09873390902841b120989060085e243ffe64a10520831c4e1421ec90f78825bac9430c010bc49e2863e4216f10f649228618520d30b850d088418e2178d1148502862bda085b0f2d857ac2c3617870fe39c302ce4315ed04f58286c2bd6161b0ae38291ce18153218f789bb02c64309ed047194f042c461de30f8e8200c750a082ab290c30042f121df13f6056486dd820a40b490c30042f120ce327e08363484420a410b78877c43d9276218b14828a419da0a553d10c234c12d95a2193f0833b2d4431e5b34108586c14fa1fc70bb1508862f120ce306c48262418e21ec905d485ea414aa0ced2c10c214c3b5968218af68216c3cb615eb0b0d85e1c3f8e085d04be85d8a9f8317891c4a99302af8315ed04f58286c2bd6161b0ae38291c7d4a1762a9e0c308c703d63c18fc68aa0287830b8d16da5f706178e58c1053e85d8a9b830c010bc48209c144e1e270af587fac2c36085b0bf585d6c1b1209893f60c290413e26ec1863887b229d830c010ae385f1c3f8e15eb060d8586c13d617870fed8796c14823a6f056083622b98317c31c0f5b306178615c319ff5d3063be20a40aa60c5df412e964c186c48bb842c522290ac60c57b4108e0bc73860c21742ec608dd05b1503062bd61786bfa0c5a8414815f418af685f6c108e0bc729a08cd0410ba0ca30bb156d06118a0be50ba252d06140e73418af58216aa68315ed1d378cd042bba1f62aea0c2f1412896d41847196904703e530104128923411c6414104498360c19560a330ad58230a828309ed04718218c3fba09c3139f8360c3b6a08ab1b8c832aab48309ed05c1822ac1066082b0f8e99104104a1e96ae20d9104703e248d04b185d0c3d2d644184718837cc6020b830555878cc18d6096305a187a5a80831789067191a04114a0ca50b528299c3c3e0c9f052a87b4c2cf60beb049d99a04eb02381f26c08befcad0229bea6c0cd57c13d97581b3408d7c441be518105fe8200c3bde168f04a887ae2a30309ed05c182aac3c660c6b0f3187f747c0a56819490898facd030825049751a0610020b8904f68ebfc2e221f1106488359c2fce1fe70b0b828041a020d170f6990c043bda4b0105c1832ac15560a330f198312c1196094b06359540413da08e3106f8798c12c60c930fee827d451114b01847195404a60320df3180c224c4abd430184f699404503e34bf1c148f324aa0308250bd359406b402282505c1822ac155608330f198332c3e660c6b2b00824542c4a0a25061887d82ac0308e319ff8798c2ca60d0cad00c2ff413da381f0f2e87ff42cba0ce704d385e3412a208b1064d82a6c2bd60beb0efd87fec491a35750bba8258c3dce0c0d0b12826b4114e1fcd13c84effe10061de295ffc2094165d33ff970f88c7a47ff080104f689cfc4f820d83063a821d411560d35041987a0410561ed50f8e4ebfe2d7e3cfe957fc20043b6a0b411ff74f3fe3b7e1ed3183f899fc61fe3d7e947fc20944c7d30ff8400824d44e7e0d830eda822ac168208331ff782d2c42413d7f84f68360c11560aab0419878cc10560c6b0f8e85974516a0962933fc27b4697e281f193fc27b411c6273f06c1821d419560aab0fee8a2fa60ff29bf19df8a2d44c7d2fbf8fe9858cc10661e330455896fa677f29210f30858cc636a1e3312dfcb054170539bf849a87c72537f080104f687b4c17063e051c14822ac10661fd30415824d43e3a2cbf8f6a8f912697f09ed0f2e89cfc18e928bf8519878cc2b560c6b04318efec403d273f8b258252c10661e330f3582aac7dc92d3f84008238c126a1db505a087a043b8217c105868594c1479263f847187b4c7ebe35f1106f82b8c551a3a8d041985fcc14160d8b066585f2c100209ed06c182aac2d561e3304998252c18d6084b0f3187f741786083d0be1876d416821e810ee08d37c171216390bdc87d9413520b0c9a6fc2e243ffe08950586822a418d920df9a788360a7ebf09ed04718b87c463e0ae31e468a07c13da3cc91caf8d57e2cba255f92468258a72bf0801047182e0c46e208ab065582aac2d5626950419828cc3c660933065987bcc2fe60a0b05a58332c1056098b046582f2c12960c6b04258cadc3b6a1e630fe08594c3b861e81052c87904493e3c9f0afa82dd41a1a2dfb05c4857443f120ba49e4fc2e243ffe1fc90b564927e17121fff044a858e452c22b1f068682dd42bea15c90b564ac7e17121f290ae848c7e13da08e30ef18ea341066082b127987c7412c63f911ca04b87e13da1e6b06b5820cc3c6608ab0fd5828ac48e20b829a0fce2044b2209889c0fc27b4503f1f1d1ada820aa403f089304614ffbe10020d830455820cc3fa60ccb0f408770412193def8ad4879225bdf36ef0ef14d7be3f8a0bae92f7c7acc16661eab06c14c7be2bda0ce304fe877f416f136ef84f6879ac1ad608330f19822ac14563e909677c5e242bda1f030f3687ea47f1a1e391c464fdbe2f8a1e6297b7c30e41a320aa105204edbe2bda2d6f06714cdbe2f1215c712b78ea425adf0a430b2182d8a4adf178905e387f1c3fd6161b04c38796c2dda17a904c44e9be66820a389537c96041b11326f9837889be1a4a0925043b4b1be19c60be30ad68891270df28a11ee48ca5260df15ed0671896bc6e5e0a430b2187edc2ffe17d305168e20416c61feb05e3496be2f1215ed0ece82e743bfe0bb70be9828b47102) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9890537877c44a6a08beb4e4c27b43f56086b0535820cc146609330fe98332c10560b2b0f3585bcc3e1608b306a587c741aae1edf04008238c126a1db5043a82d047f46091906808f7ec5a7e1de2bc64ded24182a08af04f685d0c12c6086b0635828cc3c661f0b055587a1412ba0a82b3a4c355c8c12348cbda4c22bc2e86255eb5a4d01043dbd4b498f868c0bae6930c0105c4827b42bda169b04c3929241a620ced058c85d4417a20bad0520827ac143615eb0b0d8216c148e0989042e825c417ba1f1d0615828ac14661e330479879cc7bdd4a498b4d834ec3cf60d31065c859e414a95c498bae87a141a560933044555126171208e306c1822ac10660a730f35833ac3c927d090ef15012611c61e7b04c39e98414aa0ced0f8982994175a7b8986c19d8247a5208aaa5c4c300419c60d89042d8316c14b615eb05f587fac13d60d1b061d87c1c104e08db0f3d8261c12720a550f72859e418f217130ad69614416520d510520822d43be209a0ad44c2df47df16a89906f8e07a95130ce3042d8296c418215eb0ff58234c104e3af4a644c5e243cf60d7b0ff58586c14b60b8715375a2262f120a2906948a952a1131789200487facf4c216292a04836229e1317890f3d8261c14aa086906765ec26f0a20d8d0f9f5ac262f1258c1205087fac1b1216293d305f4262eca4e08ae84c209c90120c26a684c5e242b8e0bc70fe3857ac3fd6161b04f58256c3e0e09870f2d83624131216293704d948475894e0984368354aec130d8306a98e514115546098f61824945c1a1ebf37f8528262f120989042d857ac12b60807050387b24189a166d0ba65502618b61e5b05f58586c158e1fc714bb520262bd60beb0b438221c758940098b6382f1c52ed5ff18412826badfe354b10f4a85654dd627bf0b3f8c3624b2e20988bdf8c5e2419c61fff24f8834b4165a1e7f281885f4c3efe5cc10f378e07c17860bbf05f8826249682174cb4f8c2094155d49f18600857b43ffe6af1040c82864181e17d31d0085c3c184e5cc105f582ddc3d760ac4b578c27b411c6707134b885f4c7402082705138789c2bd61feb0b0d8216c3c7617eb0bad8362413121db13290965c4cae2167f047794f04c64216230ef187cfc3e3a082b041985c2c11560b8305fe8224c3d260d4f05d7877143d0a161904a8826e2cae35cc11c0f82f0c2cdd5971b23885e22d2e31fff2d3887bfcb982096f1c0f87ffc178617bf05f88262410b615eb045d85aec61515a7186718774c13a6171304138289c2bd61feb042d82f6c2fd60847223882622c8e353211140511c63ffe0c4f06008e9bc66822f6eb838c7ffc80e22b2f055f501c613da1da32e608e07c3fba0bc306c189cfca86215d31d00830b43f9a0c2705138277c3dce166f05f587facc4c208750f5d8271c2fd60cbb18da8a3fc18020a0504478ee347e6a0b5910ea82902dd6315ed067187ffc3c8616ff0be985ffcb9821f6f215887f3414fe49d10ed750ac6703e0bc3053f82fc4131228850b62552c62bda0ce30fff970c43f3a1e430b098585c2dfe62311c0f82e242f1209ed041e8360c1156083305398282c82623b6f0bff9730417861f6f053f82fc41312085b0af58256c2d7616c505328339411ca1ec906178272410f209d10f24504c6180217890ae387f1c2bd6161b04f58256c3cb60d8904c49948414fe1623242887dbac4630c2d051690104107d5c31bbe8940c43ffe6431055f550c63ffe0abeb218c30b43f9a0a2d3c289010413be49d10b97540c63ffe1e7f0fe6828b4177e1f7f24e882abaefa31789067187ffcc3a2092d06968203c3cfe0ced04c387fac14b60bc704c49c7443cde0bf105df82abc93a21f7f1c0f82f74b18149d184129b302e3a35cc129d087dfac3a30bf73368507463c921e651a8057b462e2608270af58b8daeda30989144287b12cda315ed047187ffc86c24c510ef387bfc4f825cc104b796d441312085b0b2d857ac183609eb0bc387f6c8ea2381f05ee8270c10ba0d830ef1822ac1956083305198782c3e160c053a7051d463ffe53510eef56d463ffe0bf10bdf82f0c703d53518400830042f120989042d8316c2bd60beb04f58256c117616bb0bc38786cd8a21ec91c0f98984dca21e8106388c2d2dca308010600827b42bda0bdd0fee9898410ba273f0eda87a0419aa15c112c2829042e3209c0b628c339461514c51a8288e07ae8a308250b97551463fd61e7b05138ba12f0a34041061f5614619c60be31f62521463de215f12c9054146180217890af68238c19c60bdd06c1822ac1956083305198782c3e1640413e888308c2c4617c30ef1830fc2cfe1f132948827c43be27f1126e0836242e26085b062d8296c14da15eb05f587fac13d6095b0bc38786c130e0a410f648217419da17190fea824a4138152918600857b419c60989042d8596c2bd60c1b04f58281c2f0e08270fed821742e260b7d3670828e48123171905205fc46180217890671827c43be2461126e0829042e2609eb0bf5829b42bd61feb0b4382d6cddc17d1186028238c80824411061f823bcb4220d8904c482fc43de2167f04118778c3e266e110ff59184445016e11867182d6c3cf60a27277085c4a8c230c012df085e22b4230c010af68216c2cb615eb060d827ac2f0e1fdb042e82df414720c390b8c8c402882315ed047182f0c13861de30f8994384f5c25fe1357082622bfc30c010bc493784e7c2166f0af887bc414825be18560831c45b223ff4b9f0c3004ca421df105ad829043fd60ac11ffa537862f120ce304f585fac2bd61feb053d85a1c16b60a270b8993b842cde0a6d04f89bb865aca0ceca770c5e243de20ae50f64828a414a97ae18af683624d5c3085b0b2d857ac183609eb0bc387f6ce9c2085cb670c29b4116a08ccba70c300416fa0a39061c858642e323bb5052082d642c5d50e186008338c10de09df05f88262410b615eb0b5d823ec140e08270b89829b415ca08cd04e287a842d69436184719fa84a7821de30f899ee84fb4259613a30515863fd6) (ReplayFast.packedGroup 6 0x1dbf05378770c80915ff9862e9dfe43cf20d30bbfcc57b4e7f20833045582e0c17fa2f270aee82f62e7f308e30f35833ac3bc60d53215494f0411dd4df9867185d4cf3f155f98600829ec63021e7abcfcc338cadf20989042d8296c2bd61feb04038281c3cf60a55277cc234c189a174cab7cc30042f121fff0ef88290413d615eb267c8216c2d0e1e4d06c4858a419da0abea67cc300419c677790af58216c14f60989052a877c411a60a410ef58206c17d60c1b0b038301c418977798600827ac100e0a070520831343be21f4ca5bcc57b4114664d93cbc8217286f3178704238291c2bd61feb0b0d8216c16b60a1b31d05e5e61986623905b15a5e619c60a5b205087fac2ea62e10a0bcc238c3cd60ceb06a98778a9cf37ab9269c5d9e618020a4127609c7628cf309eb2404877aab4f35b19353cde1e4a8614a798638836243cb6161b0fe3831c41b12085b0b2d857ac183617870fed90262f0f30c0122dc8260418e20d89042d8316c14b615eb05f587fac2e360827046d85a6c3cf60a552edc85e2419c60be30f729e98412527db98fe8834c2bb730ce30b89856b44b0a0b28aadcc330c59420c52a2dcc338ccc7251b905f1940e416465088a8dcd34e4b1724b590ad699ae2bd7317ad3b045bae679c215eca75cc290419da3da104f559ae6c5721df13d5ccb6842cfa633906768306c150e096cb15cc300414827cb984f58286c2bd6161b05ed8571cbdb164b986008290462920c08ac5cc300419c60989042d8296c2bd61feb04f58201c140e1f0704138261c148217130ad6833b412da0c4d045182ad43e99633986008206c3fb60a410fac830e29a7315ed042e995642f0e1f8704238291c2b5a15eb05f587fac2c36085b0b438221c16b60a1b06c49b824131166398af682274a07265590661856b4c4724d0905b1588e6c9b22ca106298ab14124e0d270593857ac17d61feb04ad87b1c18b667f13a6c83622a0731789067182f8cd612175305a9829543cf60d7b0ff58586c14b60b8706c4858a419d973d98bc49322414aa4a8906c4858a45dc24dd98ff59d7662fb60847266c5976614aa45d9853d879ec2bd61feb0bc39b362e3b309eb050d857ac2c360bdb2f6cc291c81316ed986008571c178e1fc70af587fac2c3609eb0b4d8796c14823d91069858b662cb61e5b060d8586ca1316cd98bed93366178e4098ba6cc2624ca4215a2b26cc30042b8e1fc70af58586c13d61ec70f2d8290413121df10af88568adeb317630be38306c3fb60c38b3acc29f42ec60abd0ae3857ac2c8d4b598af68338c2e26655904138289c113a15eb0ff58331c486955598f90834c2cab30c01067185c4c104e0c270513857ac17d61feb042d8271c2fd622813bcc96302ecb31fff0f869f664b4b20c8d0eef569662bda0ce3362c829f4cf3217530f9e85c4c7e8a0974b62cc30042bda0ce3042e825f4cf3217530b898209c184e0a270af582fac3fd6085b04e385fac4502779984c49d3042b45679986009a8842ec657c104c485f1c148216a1060d827ec12e97d998600857b43ffe0c8d0eef90664124e0d270af582fac13d61dc7052099c64b932085ca0ccc30042bda4a99042e829f4b9320a4104f595f042bd61f3d0b7d825d29533097d338c88b442f8e0d75060d827eab9330cb5053e825d4650a1efaaa4cc3624c933085b0b2d8796c2bd60c1b0b0d85e1ca1331fdb0fe3902662bda334129a085d8c187208bd042e55c6619820a34b38cc330c12fa1f62bd8cc7cf43ce95b198fff9a8a41b12085b062d8296c2cb615eb05f587fac183609eb061d85e1c104e08db049d8351c1a4e169b0f3d8261c3fb60a5505329b0643c2a5a19041285abc95121f0d350c56866161e4b68b50cc20943c5e15af1eda834bc3d2e404131e085cbad8331df725b49806482521fff280c510662bda0ce30f8187ae419721793132a540668e5216aeb00cd2a243e1a52e9057c9fca4a35269a90fba9cba497d20b292ef485944151d4be98671856b42e261ee5049c989a43e1d5de98af687c0c16520ced3d3082eb43e2656e904b18250c18a66ee90f878340c4b0a1edd04ac82f62ddd315ed045c8280c4a0956e98fd5831ac10661e33055582a0c3ffa42a8b974d61a41a5d52e98acf981a417de53a904f68338cb1d215ad0b898294c67fe1ded33a4563a616527a6106c887c4cd5123cc923b49dda43bea0c5304a18957aeed30957202098f042dbd47698fff87ff417065269065552da610020c010fff820dc113e0bff0aff87bfc1a2e0cdf254487c34a8d27b093c2887dd41a9e4b89313482ca4f4c2404906c8835443e264609052087ff42b820d8313e087a04195609d52934c28cc660962698bc4857b43e0615ad049493ea44caa0cb8aa34c338c15f20a2f3f548353ab0d3412923948567cdb526ba93034cc13c17fa1e4f27d49bea62ca20b28a7d4c5e2419c615ad049485c4c3d721ee5049c5aea611c67da90af194ea62dae404131e082f7afb530bef2ed4da4a44abd6da9867182be4fe5251a934d49baa4151e7ea90fa75a6a619c6082f3f548793aa3530ce3052785f3cfd531ee50b288cd12dd5317893454952a412520ced3d3082eb43e2642a90419822ac3f562ca7054150aa613da08e30415879ac19d63af10f8e552a619c60b290ad685c4c3dca09ceb454c5d0c3ffa70a984b1831ac3c6640a9855582a0afe536f29198882ca2de530ce30ad6826b42e261ee50f6751ca619c61fff047f82bfc19ae0c1f062f964a415f20bcf062787b942ca20d310b8982ca42cf217930f5c564a6491a7128b494c2d0c2e866a88b894c258c3cc617432304504a63e1a4a893b14578a63ffe0af9193a82f3aec531fff062785944116146298fff85a34764e093eb514c5e243ffe1db10638858a418526c29055f570a63fd64a48b614c76fc3bee16bf04df8567c96920831181787e34bf921e150412878bc3d2e40410b9757f2617de78c933a482be42df20b150bf283054115e0c0134e48355c15ce178f04e79cd243fd617eb052d88a041482))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x837044f82ffc2bfe0b0f068b8337c3bc61e6b04198572c826a0c3f399a8296c3fd61e7b0fc69a22495120a54b99ac30042f1215ed06c48262418e216290fc68fd945dc20a410ff585a843df608473d92825d414ea0bd51f7c504d6136a3cff0fff91794149a1dccbb1ac57b43eba1edd051c518d6d62a72553f2a85afcffaa6235050b99b52c46b1edf040082e2411c61fff336a87c441922164906248778c12d60a33056587f2c1a1a090d0f1a831b2ffab0801054085a043bae2d410f4b879ac1ad608330f1985c2c1456178904f6857b478a62c0704a182d743e3a0bdd042e9a7541b120c710514998e2d3ab085b062d8296c3cb615eb05f587fac2c36082706938261c3f8e7ad4b36ad7354c5b20d88bd6ac57b419c66eb905b1821748b2a2ca134bc8bc9c2e255cd58bc4857b43b620c710b14828a4cc72085d05ee82fbc11c60ce304df8778c3cd60d6b0419878cc2e1616330515822bcc6aa09431d709bae43fd67a6105f193422c6ab080104f687a143bd2159f0f8e878643d0215c13b3c51556171208e30ef1825ac2ed60a330599823cc1ae63deebf2ac5e2419c617870fc390de42bd60beb042d829ec2d0e08873b1083622e4ab0d8d202a85e1c3f0e08470523857ac17d61feb0b0d8216c14f60d070b438221c16b60a1b06c49a48413114055bb4a8216c18b60a5b0b2d8796cd44215eb05f587fac1836161b0f838209c11b6177b0f3d8261c13f61fc722ca82954962a0c7138ca516562f120ce3069482194570a0cecb8cac5e2419c616290514833b4f4c20b5325bc96142ed2b17890af68362413120c710b14828a4cc72085d053e952542bd60b7b0b7d8571c146a7b190bb15525618020ce304f58256c3e0e6521052082a842d424f150676825b43ea60b5333ac53c563d0e098705f587fac2ef61efb051a879d2d62b688939ec52c56180215ed0671832542ea61713338c82174dd721f3d053e8364c3cea57190594564563ffe1f0d23f287bfc982a1ddf2a4c830042f120c710b14828a4185245d9052a9d9642f0e0a470af58586c10b616fb050d82624148216a12a60530562f121fff0b469cf94127e0c9b0b4d87a6c3ca215eb0ff58306c2f0e0a5b04bd8362418e2162905149d96414a947e5b44494992f7cb6de50bd285e3ad7cb0b8d045852f9652ea1dcab9f2c7c348c5153e584129c4a2c7cb16d7041b87a5c104a5c40b6f2d69e4d4f275c52a189a7948bcb08bf0edf82b343dbd69e586ab85afc15ce66e5233285fdc173e1fef063f95b94a4ca52e4ab72c2be4bd4966e5844f82ffc161e0cdf293294b9415f24ea4a972c5e2489ca162906c48216c14b615eb0ff58209c3cf659a4a272c5e242bda0ce30f81979941b1a496525528295414f6167b0f3d835ec2bd60beb0ff58586c1736095b061d82cec3e0e093b06a38296c170e67f106c48262419da0c090614825b43ea60be3133a9209292cb0ce30413974242bd60a7b0b4396882bccb4c890f76829542d0e15eb041392a928ccb1df705f78567c137e7ea53632949963e1a4c89052a92a24605e0d88b632c5e24db4a60650b148362410b60a5b0af587fac104e1e7b281282952c0cb0c013d3087fac2fd60a5b06c48262418e20a411140822bc2d420a6f0ee287f0cbb4a69a505a18923418c55da5ac929ec92db4b0ce305f187c4c2b5a5d0934d293224b34b4aa5052a5a69611c60d8d051f95124178615c316f75fa9615f27aa4af52c573cad4a1f8ea752c28bc1a9e56a58fc68ff3c7eca3176bd52c273c3f1a23b71fe752a961802178928128362413120c710b14830a41aae16bf3b12992e42d420ae70af696c9411de167f38928338c3e7e77250f8985c4c3dca6224bb92c238ca8920a230b118b7baf64b5d250af656c9619c679250f7285c4c3e2608bf053787f0ca8915d25977087fac3ef61efb04ba829d419ba0a34bc92da494117d5925b892857b2d24b15ed25129c4961b1a2ee10ff587bec108e0975053a833747df17625867188a0415ca1feb0b898321c130e5850a512c29bc3f864dc53112c57b419c61f030b898234c19da16870f43857ac17d60c3b049d8351c904b0939172a85e3aa04b178906718216c18b60a5b2544857ac17d61feb06c6830ec3e0e093b06a38261cb0a217133d3087b9412520939220c85e3a9b8b1f132a245d7163ffe4379242296d143be272c5052a82994157e46c506388362418b60beb046d8338c998a7b450ba985c4a8d8b0ce326fc99e142e2615ad3fc25cb163cf655f90ff5831c414b60d88ae62c238c5c1a1de2a662d83143dca4df906388362410b60a5b0af587fac2e36169b34225831619c61fff0b8999e1418e20d89062d82fac11b60abf3da2c56b44d895b4586718262410b60c5b052d8596c2bd60beb0ff58306c100e0a070f638236c3cf609870fed8295414ca5431254487c34ac8a76450b8999e142b5a5244bb22d3be419c55645867187b0c2ea617130f89856b419da0bad31225491618e226c4b122c57b417de16bf04df93e142bda089d04d182394139e0af93dc48238ad08b08513edc52116104e4dc10af5877c410b60988bfc2c30043be2094d275c53e1610ba1e3d045e830e2cf0b0c0133428262410b60a5b0af587fac13d60c3b059d822ec3f7617470b4d82904180259853bbc832841a615985860087c0c2ca21e393bbc82ad419421ea10b8182de42bca0a053b6855a16126a1e0cb342c30042f120ce30fff877c417e20a4126e0827ac3bd617eb0b89857ac17d61feb0f898326c10b60bdb05bd85bec2d0e0cc70493821ec1b1215e50ed8858a418524705055f55c161ab23980b382c7cd410b9470586768bb84175a1e4d0f86944141b1a6504b182c27b411c61f8304218318ada0b080104f6825541aaa1e0cb282d641445a20b7d0f3a564162bda085d051a879f43ce951058b5f82fbc137e159f0edf877dce80a0b15060a878543dbe0d570573822bc2f1e178d25249cd24147e16190ba187ff415aa5c48ba02c238cbff20ac3179382ff4170608ab0419879ac3bc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ef53aec50c764c7a204cbe8ec9594ba3b204d368ed376455014d1d8bd282952ea3b1f8d0b4f554762b8e17c70af58306c2f0e521cb48ec2e2418560a2b0519878cc2c161e730405879242c7209d10fdc558768dda3924b30ec338c8bb20a55043285c4c104e5fcd0513548763fb633413e0e5087615820a40be0ed7ab474de6c1da7c6830e2983b090d049a87c743ffa37a0a20edc7b4ffda0d770472829dc12da0af905518dd149f997fedbf76825b4149a5ded0419822ac15060d8305fe82be487da08e5049c87c3cc7db16510f5c50fb62bca72ed0647577b617120a730665876ac19d61e4906a98248c14de08e531e68273ae3db09850af2856e495d941ed858a8ec32fddb16bd1c9285d8c18561ec3051982bac1aa546ed8f158ea9416666aed86998ff4295db62ed04b65cbb61802165130d658bb63bee58ed058a882c414e61e730419878cc11560a2b1c928360ab1db09ed36b68ff441ac208610fe9830cc1a6635210419828cc16660b710455823cc15d61e2b0ad48354c724a1751061182a0c1a622a850f8e5b5b6cada0d5323d68912419d5656d85c4827b43d860c233d1685d8c2f0e1f87062385af42bd60beb060d8266c2c0e0c070626911b410660a730fb9820ac3c921f1d05b89deb42b521fb30ba8878cc1a620aab154282a0a88db0bb30b259deb412e20b710fb887d346a4216350b2085ed42ce216d53f945deb61a121db137d485e3a8f5b080105c48354c15d616eb0f75828cc3c660b330619859cc1216168b06798792416e215a90fa283424b39a0c21040287ec43d0161ada524834c41a3233f4af56c571ca0c20c010af68338c2b8e17c70af58306c3f761787041387f6c2e260c39051c8219414aa15e53a56c25641ab2478cb256c9bd419c544ad8b0282012f15b0c8d04fb87c34111a15f704d687944736a6be4bf96cc0bc7b095f2d857c859dc18ee27c50bd285944b85217dabd96c7c0c2fb61e471d2252cb62f120b5b0f9d87b242dca17d10bbc574b62b8e1fc70af58586c13d6095b0f2d98e82f25b0b8904d28792410da4e092be68308ce459412da4228e802fc5b15ed0bed8211c648e0bd8bb16d218418a20d30b316d27342dca3f8cbd16c57b410ba334106ac9bd62e45b0801105882dc4112a15a90f6887a04ad9a1e190fd8878141a120d6105a085cd42eba1e0d0ffe82dd2c05b0bf906a7500b612b60b5b2fe6c57ac3fd64bcca7e6cc5047b924dccabe6c27b410561f1d0611905e2b79b1dc30511859fa979b0bdb0ae38211c813163cd84f6821b49c1209d10fee82c329b9b080104f682fa42fd2250ca2e6d9264dd9a0988ace6c2594168969cd847283312939b1789067182d6c130e0a270f6489a1419d96ecd8bc487bc45b225f40ab66c7bcc19160c5904a25eb3613da5acd84b18597415054acd85fc82a5ae59b0c010af685fac2fb61efb04238217473aa1e7d04ba832d4197a0a410f60820e2d19b0d1535a652336161209150f845433652ea1fb2b066c5894ee9940cd8bc49b93419c55f4d8f6485bc414814f4d865a82902ee9b3cc91a5f8e0a2ce9b1f35045a821743faa0a40b5a6c7c546a8a1e6b12248d2dac69b5d4d060050d362dda09ad143c575362bc20c110520535363fd6084705e390932ca9b085d22a6c5e2419c617870423857ac3fd6168705ad8289c5dc216ed3726c26b43d5a31e10f645593611c615e30bf385b5c5e0a36c5105852936180236e52926c7b843fc20a40a126c57b4889a7dc10fb1825d41aea1f3d04ee82172889b3ea50af65e13610021fa104b087a02909b15ed06718328c3e46404d842e8330c2e255f8d8b5b87b34117d4f8d8600857b42eb20b5923c6d024410b97b8da7da9a6343e1a22910ff585fac14b60d8904c4996342f1221cf052a8e0d46d19658d8bc482ea43d9229cf04ad5a636c31a1dbea4c6c25e43c7217390698586363da64c8ca0c6c24d416197e8d8400827b43caa095506778597c153e273f0eda5ea3616866d050b298778a951b7eb5052a5ca363bc6080305a18f462851b63e520205f2363df20d82ae46c56bca0ea0800a646c355c137e5b750efb9503415f216f90f7c8567c17de1edf3a86921141802178f04e79a034aeea15eb064d8266c10b60bdb0f1d8341c2d0e0d8924da879c43f4a1f4105608a80417b1750da2f285afcd01a08bf051f96436115e710d0f1a9b832e21b08e304b18798c5f6e0b430ae18cf22dc1b080104f687eac14d608330499820ac11660d4b0eda821d42daa0ad50fb087c742f820bc3146453036178217c10fa25503617de400d22f28567cd691580db6608d232d01b178d11488d07c7b0a279122b05003618020ce32422967d44522263d0ff58296c1b1209890ef8994841482095b0fa082b042bd61e3b0b4387bb42dda0a6d0b898214c2f2609b90bc7567d6180217892bba857ac10b60d070b438262413e20bf10ef887b2416b61feb0bf5829042c82159f0400827b411c616bf0f6f82b9c14de08af0bc6926d43e26248d13e08360c3d0208ab069a820cc10560b2b0f3598ed43bc61f1d0ee185d0c18c557758bc48256c15b679750f6456dd63c2a08250be28f6d43c5e0d2f0bc4929d43fd60b5b0b6d87b24f2ea45e5234085cbaf2eb0c010af6827c42cda098925048216c2bd608fb04038281c3d8e0c4d05a687cf4b4ea0ca10b5a569d618d23d212f5a529d614b609893e3a9179417e2162ebe3ad1a04e8a15c758bc487e34c7823d851a0f87fac2fd60a5b183a8873c193638351d48541d640ee0c84b03ac57b42fb608471ffa95c14648d4fb58fc688a443fd617eb0ecd87e6c14b60afb0f7d83624fb6a0988b1dac5f0c2f320a3cbedac79c4180209810b608e75414ea1eb504f882fc4ca422243112a526d619c61dad107a546d61a0e16872b5a506d610060992bf5ade88419c55eb586728268add6b16e5167782954ad6b0ced335ad608419c546b59ada8332af56b6339042e56ad6491a2534b55ac5e2411c6094904e49ef9415a616d30f69858541a2a17152c8a950c48c6a) (ReplayFast.packedGroup 6 0x612384128265a824758230b8a8d5144f821e6b04b5835ac7fa208330519878cc2c9608ab0565828ac100209ed14c087c74126a1db50f4185b5411ea46030ee09b272b0474b430ae2824941a4a1e2504719170cbf0656c3069b824dc4e865bc30ef18200c168670a8ade1c27b43b861e630fd5831ac10661e330fe98332c10560b2b05558b4fcbc0565c3b9468238a8b8772c3043b5e70ea386085d06ac82de4e387163d061c5470e163276350b5c5070e2bd61feb060d827ac14b61e9b1c3a55b0e2c4a4a02b361c256417a27e2d061c858f43ef14ac38b1c8f09ae58708e31fe8821843fa60c330b19834cc4f8208330519878cc16660af90b25822ac15660acb06b5878acb20615b505418200c2dea08f50ef1937743c1a086d0ae856d0e85ba28c8b5a1c35342f3d4b43a181828243b3e41830ed185b9c8f060cbf0adf87afc9c864f830aca82f4c740208270af582f6c3c760947290185e3cbc870d190628826e29c870c010bc493e0c7402082705138789c2bd61feb0b0d8326c1336085b0bf585d6c148258430bb68362413121f212450879c2b0870c010bc4822c43e621dd10f9087b2418521688afc1c9cfc3c2a553ca7c1d0104bb3a1e150fe69e3728f070c010bc4857b43fd20819060c8203c3c1e0d0f0b4e85674f65a1feb05ad87cec144e3a01202082be4be5a16770f6485b942fa20978a0c1d5c0c17ee4e830f5f9c20a9d07178906718584c2ffe17d305168edbc2b8e1dc705e387f1c2bd60beb0ff58586c12b6159b0583879ec130e1e5b211083624ddb20c290f385c20ec1061dbea841c35043d0960838be9828b4a63a45d920169f2e4e3fa6d3cab81c30042f121781054885a44182e0917058b85f4c145a757ca181c5b9c2d6e3fd113e082be43c2a4a030ecf82fdc3d7e4902ac81c76d4fc0609eca481c56fc3b7e17d304e7832fc8bf97e03849a9780e3e3a1ffd05415380e2f9a0bbf3e5e5580e180274ad0af65180e10021f61147287a02d407095905205280e7fa25fdd3a1e5480e3e06763504815080e3e0609790bbc835642e054c03868c8314419715403be9e833e415f20b150b8a878542bd25ffd0be994774aa7a1dbebffecc1e419355ffdab7e824941a4a47fd043b954f4a3b947fdb2fe82ebcdbfa51dd0b258352c106609330fe9829cc10e650fcb6fec222454ca08731c6897372cbfb553d329e517f6a1ba178ebcfec5e2419c608a5065282952e3fb17890671824b41a5a15e704078217c1afe177f217e55bf6a3ba164b06a5954f4106609330fe9829cc10e60cbf327e50bf619da168704c3857ac3fd609eb10269d762c9fb15bf0f5f983f2f1fb33f50698563f61a764b2d0bd298fb2e1fb0889287ede5f4191160fd8bc48338c9afa08a506528799c2f2e0cf70f778233c193e168f052a829ec3cf615eb0ff5827ac2f0e17db102691d729afb16e732be5d5f61a622fe13aec595f6e2fa1dbea2bec7964d399797d840082e242f621fb119785c5f617ee0b5729de585f62c2264990f445f9f6a63a7cb92016974f29cfb50dd1026827ac3bd617eb0af582fac3fd61e3b053d8251c2b8e09270443828ec144e563d052a92fa4ab727a60a23ec5e2416b60a3b0f9d879ec2e0e0c8704c38231c8f7a77bd37dec7b249f7b16e516775def62f1209490bd292a328f7b0ce33316833b417c61ee5268e876b2a77b1d9f3ede822249b797dbda2de936f2bb7b1e37286e858da9b7b09cf0bc785adc2c2250dca2dec3224d97a44bd0af68273c2f1e08bf286e8813413d61deb0bf58286c2bd60beb0ff58586c2b8e08870513958f4148e089d06be9ec74ce417cbd8ae7943743f1d6cbd840082e2411e23b70aa5eccdc43d0164bd8bf588132897b17cd045f5e2f610021ef913e08a4849e7a273f3f1e831d410ea16d5051087a029e7b1f151aa2879ac2ed60833059985acc2c960d730b18821d43f22179111b05f4f64e7e51dcae9ed1764da7b1feb0b838261cb279553da76e827b2ca7b0c752e6e82b54e879593d860085e247dea6ddd355a8262484425f4cbf1edd8f4bc7b2b0d16425b8f62b8e0a4733ce5d8f64bde0a30ab1ec57b413d60a1b0af58586c2b8e0a4719a0821742ec60b2304518fe34cc5a16e53f5a5d0f613da1fd30b19834cc10661e330599822ac3f560d6b0f158798c85ba1f1cafeec27b4cfba0833045587eacb59967dd8fe98ff4487ba094b06a5878cc12660aab05359eb3287bb0801063a8b2fc10e96ddd8516992629bbb09ed0fe9830cc1a660833051982ccc3e960acb0f1593072a3bb080104f6831d410ea0ad50b6a9a3729dbb164b04a58352c10661e330499820ac3cd60aab05358798cb1ba42dd84718270c79e95cdd84008ff4418ea0875056a85b5474921e80bc6ed6434117d58ddbd6687c72d1bb0d35386e52376d56a7b8cb86ec24d4408150ddbcae92184f0ba17d10b72834c4f6ba1feb0bed8211c8ebb4f9d362e5ed762db60a3b0f9d879ec118e0a273bce8295413d60a1b0f9c857ac2c360bdb05238e9ba8abb0d0317935e5762f1248613c2e87b242f4a1651069882f44d8ba1feb066d828ec1a761e7b05a38289ce5da4a49052a827acf9720d1925f4857ac145a099b1f2a5b176180217eb0bed8211c14820d191d375e1762bda095b05ad857ac3fd60bdb04238cd0474de0c39058c882d29f3b33411c5a5de7618026d9d0bc459e766682471ca3cec5e2412a217310be885dd43d9209ad060687fd42c060c34aecedaad4c3196d9da8ce87b9414aa17a50f6485f4459de762d0634829041542498ca8cec5e2419c617131fc687e942dca72ed0f645da7690c22db4ab4ec57b4e59a0b7d0eee835d2b53b60cd1c0f827b44e7e0d83043a82aac3fba3384ae4ec33c411116c9d849a82432993b6ab527da5d27610661e6b1aa259276105a449da5268cc549a9a3880b44ec3004144e38b70ff587f843dc23e48bf8ec314414815f1d8f769bc76819a16eca78ec300415c20be1052059c76c95a1ec8a38ec5d8cf63b1f630af68338c2e4608a3202654c762fd6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17130bf88b482ebe71e070483857ac3fd6169b2cf9c7cc4116249f3852887944a3e70c01166785e2283e766f30430835841aae5af30400953cc3d0166f3ad79876fc3da67432ad79c337c191a62a2a579c5f341aae159f2679923ca85e71f1510588db1496e56cf38b469348a99e71edf1fe8953ce191a27c0b279c2394158944f3869291982f1e708090634563ce18760b3b37c9523ce3dbe70f3bc99822faa1e71ff906929f47466820847052387fac2c362a81050d881328ee708551d009fff42e616b738f50825d296e7088d06c15cdce111a580ca9b9c30d42dba0c0ca1b9d0f8cdf461feb102683494ebb17573869299762aae75f9306928d0528ae71e511df05e5ce3da61dbeacb9c30042bda0ce30488961cc6e4e17130ff587ab42fd617db042382904661a0bd104ac8326c153615eb05f5830ec16761dfb0ffd911cc3c720979054a830e4ae0a2604a239c25443c063434ac39c7b94180215ed04888dc9c3fd617eb042382904661a0bd104ac8326c153615eb05f5830ec1676093b04bc87de43c720b03303a8254410ba09950b0182c64137165b38415828ac10661e3305d9879cc459171b3985e898f4409a6e12a0d9c7afc17ee178f2b99822fa9d6737270ff59ecb2ad670d2538fe59ace8a9a33413e8e5eace2d1a7322ad59c5e243dda2f490b438361c2bd60c1b04ad87a6cd9671f31045887744776154b386929e2cac9670a270ff5992f2f167769d0f878dc9c3fd670b38bf585f6c108e3a6f19a09580c18716f3384138e2dc2bd63aa6ab99c34942f9a769d3d99dbe8c40995b3386929da72d66717890671824b41a5a080f0fbf881342fa609eb1ed082bb2ea675c532a19924cc2c4a16b6bc99c32343c6a273f043a524ce137e1df70acf85adc155e1ebf3719578ced97a0888b719c5afcd6a61f2f3a1982be412ee204d2d19c27ac2fd615eb0ff58326c16f617fb05ad82fec2f1e479d04e75d0ce191a5a9caa19c2094a6a6159f0efb827b411c64ed3047e833f42fce16d70b07825fc17da0c1d0b7187b8c3b6e585310268258c3cc609eb0bf5857ac3fd60c9b05bd85fec16b60bfb20e9834fc2d1a0a8320f6822ac19560aab0419828cc3c664a52a0e9dd54c15f217cf23ce8293a9da76b533aa982be4162a0a3f06ab92b4c15ce68d2a569c2edc136e0a370b1b878dc409a09eb0bf5857ac3fd60c9b05bd85fec16b60bfb23ce5a34e11c6585320b18258c5ada0b430ef18c81c1ad6176b0419878cc16660bb30b19835cce1f96b538fba85a3415ce4d22a9a9c27b41a3a0b1d050b8775cc60a58530bdb5d54e3bee09ed04719094c3c3a17e70b6b82fb4183a16e30f718bc143b6e564d0455832ac155658530419828cc3c6609630f319294e3fa61dab0ad587ecc7209425386469fa34bb515c53866682734689e0bb70fdb826dc146e431cbc29c24442bdd58538fd5859ac6c1a08330599859a43fa60c7315d357e4e122209f6b7c9c78e412f14f93847189d0c78860b89047187eac10d60c6b0b35820cc14661e330599829cc3c160c8b047587e2c18e620b12f498778c12ca1dc3044a826943c920b710b84912b416895e9385c482d0c2b4a080304c9822b483a146938afd8586c10755a9386009924c2bd94a939a2382d0c2b4a09630fd5821ac18d608330519878cc14e63d26b249c2064710944938ffc9784af127551335515624e3e0615f9264e87a542ba63a0104138309c144e16270af582fac3fd60c1b05ed85cec3e8e17eb04239d44c7fea163b2b8285c0cac063150b689dbe8cd9454d1386888329aea270925303a5544e2f2a3a011ec282624539e0826b489c5e2419c60b5b04c38f304125a0d2d0fb65784e124a53e2b709da84c6b4e330d2df18eb3acc270c010af6835d4ce9a0974b509ccc346576302f13c85484e18e658a2b109c794414a22100be09c7cc4b8270ca105205b04e2f120ce33009824b41a5a48133471823b42f2a63e2a409c3154172a63e30fb65804ebfc60b952e718f302bfc715ed267197b8c2f2a1e7d05be995328fc709e9049282622b7c709ad0f765af8e2f1216ed0bd48cd52a7c74a63264e58f8ef9460986a1f1c289cf9c57de38600857b42df609fb0afd857ac1836161b04f585e1c2cb6083b05208262415425a89061c5fb8e6b0a0a1aaf71de18cdf463a0104138289c2bd61feb0b7d8211c97456ae3853a85bec3df615eb0ff58209cf9c73a0126d15738e12b6426305ad5338edf466b62ba71c79cc86c626a0b271c338c19ee080f068797b42d1c717890671824b41a5a080f06bf85dfc3c7e0ced06c685a1c130e15eb0ff5827ac2f0e6362b5b1d298c9b46454d0ff598d8e3df67ba2a1b1cdb44676d7d6393508b212bac708010f408a39419c1756385bc85a5411f165638f76826b466dd7963859d85cec2bd60beb0b438356c184e5f1ca0b1c20ac14561e2b0419878cc16660bb30f39834cce1f97a6385fc82e3ab4c708770616830fa94c708551d008209c144e42638af587fac2df64ca2b631c5e2416b6098721a687bb2c8c70a6d0b3699c72f0c70d8d22a69368cdf461feb0f7d92e8ac0c70ce30ee98274c2e255fa3b6d19be8e2fd637290ff582d6c144e40cd17705ee8e2bda6da32d4492e8e180215ed06ba825d417aa17d52ed1d3d3410b96da3aa51830029b470b5b04c38289cde3a2ee0a2d1c30042f126aa3054f9ea8ca63a6ddd22ec900b43fd6098906c485a6c2e0e098721109e284ecf17aa3866f87ef4e5456aa38fc69fcb4b8e972a3a64e97672a5471ea9048658a8e3f7a7e8ca151caa04f9471feb2e51c7bec99456ca3a926830029947569d1ffa5d28e1646085caa51c778414220a40a251c5e943d9178a3b25688a42b147784d056c91c8c2db170a3845b82edc3f6e0877051b87c5c2bd21f8d324e5dc8e2cee0a2f3391c7e3489394723840082224191216210ba087a02e647159f0efb9b48ac6470c010af69790ccd860a40b691d50c49a470cd905f79948aaa4708f50f415948e1aae78bd2a01856842fde1ff90af482d5c8245) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x593b0b8b82cdc194e0c8d329d856849615653b8ffc8ebfc3b46306eac9dc58943f8a1ff9221d908ec87c66fa30ff585f6c165e0c8d2d1d85c3c113e0837102690102b47766b3044b823dc4f8a273f0ad09a12a84770c010bc485e043f020a910b4882c5ccfb61730a21dc7e9c3b7e17cd0597825dc3c5e0caf3c9985684ed3a088eafedc30043e423990a7edc2b9cfbb60b5735ad59f6e1936169b0f4d857ac3fd60c1b0bc38209c178e0d87177b5f76e180217890bc087e04152216910f488264419920ac90f938599c182e09170ffc85cc419360a9b0af582fac167617870413824ec3ff615a70af68338c81b617133dad8217417ba0c8d326d82e9c3dca0d5904bc5936e15f2273f10d09c12c7fa215a134058329c124a5702a06dc7ab43c060c0cafadc57b4f6b6085d06ac825e4eac60a9538e15ed6e2c060b190b5c5ad6eea560cf9057c82c542e2a1d9f05fb857b419c675ab252d87bf413fa15fd0efe8344c193a1fcf1d888593cb1fa1feb0bf587dec409a08b1054d82fac12761ffb0b5c820341a320c34a52dc5e2419c6771b2bcd93e6c2e4a08a50b528765c2d1e204d0b088254413d617370af5878ec14f60cb90eec824bcf3fa68d30be98327a9f37204d0bf0968caaf37479b0adf90e6a8f370c010bc48338c114a0ca50b528304c99d608cea1cddd7ccde667e8b1d00952cccb3660eb0f875966e2f1215ed0671825441162498b064d82a6c2d361e9b0af582fac3fd60c1b04ad82b6c18760b3b0efd85e1c3c36159b046d824ec17761ffb0bed825ec2eea526b3cb587ab4135a40cd049c85c4c3d9209e535758346461a24c030b5c82174132a0bf513685dc6e2b425d1b0adf952ccb666168ead8dc7f4c1a660833059987eac3c560963195b8c622ba370c010af68338c3e065feb0f0982f5c153a099d0bf18204c185e094f3799832346e4e09510ff5822c42fd617db0f238326c15361f7d0af582fac16761747049d85c0cc8360a4105e882564f65a0a950fbc5906e1a320a3904ca82494bc8657cb05fe8ff443fa60833045582a0abfd717890af68338cd0d64aeb0f878233c12a275f337999fa2c931608b1064d82a6c2d3615eb05f587fac12b60c3b0efd85e1c11b6093b0ffd85f6c12721775293587ab4135a40cd0b8987b2413ca6aeb26018346461a2099512825abaea3e64a6aa575c30042f120ce3307582294194a16a50609933ae2d1e095104588326c153615eb05f5827ac16761747049d9b6aac1d733f73af98e2dc6e4e1feb0bf58246c3b3617db04238cc34dc260c9b054d857ac17d6095b056d830ec16761dfb046d824ec3ff617750bc79e5ae2f120ce304a8949ac3d5a09ad206685c4c3d921ee50be8831a494d63351068c82654151209b905388d75294d77bf31b1a878b2a4d70c010bc48338c3fea0aed06068780c2e261e6d0f6485e94165216c136855a1ae3d2a15950ae99feac12a26fab04585feae3e1e168f107b5beae1802178906718326c153615eb05f5827ac167617470413824ec740216a5046785a3cdb57420326018cfd2eb570c010bc4857b419c6092d069685cb41626081f06bf85dfc3b9e084f04a8974ac3efe0c8d2b958568411620c9b054d85a6c3d3615eb05f587fac183609eb061d82cec2f0e1ffb0bed8361c181a0aed0b0187a542f2a085d19a88933c7ea20d590520858f416720bd105bc55caedd9608b1152282a6c19aa0beb063a87fec12960c0d0f1982ff481515d2b8ed183494d666769cba95d58ac3eae081f2f15904aca256793305df85f34c255512bb125984ae3ff256b2a095c7dfc3da6762aaf15c334c2fa61f7f3b15da02ca615562b85f7918aacc57582b1d00518aeed960cd30bca821542fa615d305e99af2c2b424c2b0ecb9a02c193d4c2bbbe5990ac3b3e582ab215def2cbf96680b0eff560ae2f1208270f138f0142bd6161b064d85d6cd9655fcbbde58e804d01617febbe5c783cc9c557cb867187edc176e1712bde5c7b5c17ae3a00b5e5c338ca61608970ecb8215c3dae0bd7041b85c4c104e0a270f13857ac3fd6161b064d8216c2fd6175b20e593c74bd9541cb9e029610cbd9774330b8b5bb2e2c22668aa765c2a8411b176cb8bc48338c849615a131259632c114a0ca50ecb833dc3dde091f0f8f87fe4d7160c9f0f699902c7fa21737049296a2ab1977f4b06af8237c8ae627910ffc8aa4411617f4b8f5f830042bda564b26a587fa410320d0f0b4e8567487c61feb0bed8791c3e061ff913e287f641a4a1f7ca6a5c56fcdf4643e322a687fac2fb61ff9060096acc931609ad052889e4414821f310450913ccd0161dbeab25c2004112e0bd70b009612c191a08370f699ed24da81624baff99d82a8497518b31c58225c3b2e08570f6b82f5c106e584b2ff99b82ab0971ff921b95a12e10ea09353825c27b4434223ff21ee8d2d46a895f8b9db785ffadf1715c705e3857ac3fd609eb04c393c74cac55b8b85169ae2e3ff20d25052a8a134eae5638b84f694c2c6a8a1e6b06b5820cc3c66164b0b19828ac191a087521ee8e6fa931708b1150296acaa3171da30f6991a2cad157e8b8b438361c2bd60c1b0f4d967caad1774330b5b59a2e2fc27532a345c28242fde528aad45de7f414f61e7b20e1825eaa5171ebf0ffc9ac2c3b3e670b0b08830042bda1f031c4087fac2fd60a5b0bed8791c8e160a9d04ce87df4124a47e3061c828e41b120aa1210e59c2e1a1e5a92a385d6acc124a09ad34065ac2eba164b0b845385c5ca6170c8d139f821d4126a23feae85c7f34e1e56d0b8f28822c419360a9b0af582fac3bf6177b0ffd85dd42bda09ad0f2894dcc78897e0b8453828b41a2d6e0b841b828b42e2d760b8ad082b9ca4161da30516826dc3e2e17370ffc8c9baa4170bef06ab82d5cd0161f7f043b87fe4124a0c8d20205902e901609ed06998d7c44949680b8646898fa901709ed0fe9820cc3f5609630b2e88dc2bfe70bef0efb93fce2d7e0ae704df92bcc83e61edebdf9c30042f120ce304f58256c15b6082728f9829043d92) (ReplayFast.packedGroup 6 0x4517847b82bbcd10e6046b48bc2fbcc7ce15a1290b8767c81ce4be70f6f89f14cc2e0ab706c69ee8acc2f484533f89784c1b1a1f3f063796ad42c7d5217bc5e89f04491a2cd11e4a9938ca7ce70172c0b858dc196e60750f1b5605e8fce0c3f29f285cbae02f0c010af685d5411aa5c67056f835b457fe1e6339b987b0cd68547e7ac49828bca7ca0b4eb5f3ce9dcdacd4be793e08a482e7cf0d8d357154f9efac64ae6b1f3de79c4bde5e3d2ef3c28c411a20ad11ada820043fa60a732b735e79e10021f151aa289f043cd6176b041982ccc2d660d7305188234415a256e7b13387a02cdcf0af30b85892d2f5cf7e7d246e56b9e3b6209c0b573c3634bfc54ae7840082e244d4222510b68830c43f2217910f249758c1aca17c11c375139e171208e3044a8799412ca1e490ef1822b4836940e793e08b342fecf4c0d040057d9e18e60b330b358798ca4ce0962b3b3c20042c420a58bdb3c57e4b6cf15c70be3857ac183617870fed9efea86cf6d673eb3c7fac2fd64e66b6b3c79ec130e2ee10b7685e2419c678a311488234c65e949678fd5829ac2cd60833049982ccc3fa60bf329095399edb465ca2bb33c30042fd617db0f7d8211cad3a0a4124e39adcc107152678be18faaac4cf0b890f2482a3451815c678600857b416aa1755053a85a7ac8cf15f905675119e4fca17d8bc33c30042bda0831344391c9c10320c19044b823dc2c1e090f04fb87e34b74e7ba72ab99e2eaf74f0a092d4956e9e19b208012fc9955cc2e1e1ff90f6998f0464ee1feb0bed89f14152a09250f12828dc16ee09771afd9b91c4e8616772e5382c542fca68d336e385f041782754735538258c7e9a1e62b553c7eac2cd6083305998322c18e64d472ea05729e2f1208e3067193e4c2bee7963137b825e41af217130be88294c3ea61de30b7682d0c2d0e09630af58923412b678ad0f6451c9e1712562705248215c2dae1dd70b2b87e34da4e17170f089124ada4f0a0934669949c2b8a7886b293c7fe41222788731e0834943fd608370bf585f6c3df608471afd9271c2c3247c704ba5589e180215ed2ec39089c16aa17552513dd4742d3e1ff904888b112844f47870ae287654132a71c70fc69e09aa84f0c0124c592e1cb565782784889609e180215ed31e087fac2fd617db0f7d8211c938e6fc786ba825d48f8e1ec10eee9768a8f8f0c013ae387f643d420a40a5e3d2dcc111a248d04558fdbc12c608332f035b71e10020d411a725d71e2bda49c706ba825d43fb21fd534e3c32f410b949c7ad44857b2e38f09ef05ef97b1c3da60d25061f57b1e9c8e080106008338c1a4a09250f12830fc196e086f0b979c11c6bf627430b0c9b91c2d9e4047252393e4c1a820b150bf2830543d020d8f0ae087dc42f821fc134a39d51cfa8e2a3d193b8cfdcd7f60a9b0f768290417d61f2d0628824eccb8609b905298b752fa8f09ed0f8696d0cbc054d47848285c22ea8f082b0615820cc146620bd054597502d28f08ab0555820cc3c660c8b0635825141a0a0962b723c2be495254e478ad09291c2d9e0af90b0883494196e2ff9061f5291e1a4a09250f12830fc196e086f0b979a34cb0a60b1510589c4349f262b0d04ef85b7c3e1a71b2b823c58cc474269fab023df61c13dd40478b6785b7c3bf25b06b7c3df61c17bd4f87b39187b7aef0f08010ee087f0416194787bec387b7af70f248d04b19a4a42e5d4b8784d685fd414a227913e09829d2fb0f1f8d3c435761e13da08e30fc18210c188609e30faf85fb43fbe1f8d3c43857143b2a0a9504ca91a1c2df21715060a9741c1a4a086305ff51a1ed90e15a135c582ffc3da608630635878cc1556601325b985cfad90f6b8b05ff87b4c10c67b072c29856baf10f1ff9048890a8ad10f09b504df9541ae10f09eb0bf58286c2bd61feb0b0d8571c144e0a4719a087d8c909a1762bd83c24942f6d5b078bc69be8cdc254b078bc682544931553078bc68dc9ac60f1e4f2183d43742f1a54b2ae83c21ac146616f30f8597232aa0f16bf3f035941e3ff27106a283c2f94184a0bc505dc9241e410a0a58b883c2824145a161127039820afc0f43fb2a185781e2f861dc312795381e180217893e5c900b4c9326ab504c487b242de21da9052082944eaf942078bf59f01e2fb608473dfd5b01e2bda0ce30bb187d8c1726484d0b899d28c2bda089d0aee823642fb16007b03182952800f09d9069c825e2bff71789057487da43d9177fb860082f443cf2377505205efee18725603051c5afee2f1217eb102a87fac12922774a1fdc57a4cbf61f0d0bc682b9c9a460a3eaafdd480cc64565fba4fd82b9cd9e60a3eacfdc2394428969fbad8d8238a93f70c010bc487dd49fb615c50f0a8345417ca0ae7267d82104188209b10ad88575c3fae1ff9317d9848c186d62fb8be9973ecf9f70a2d30be573ee3e2e1fc504cb533ee2f12757b0b928799c3b2e0cf70f778247c3e3e0b49207d85684c71540fbafbd99a04193d5f7b860085f4c3ff279fd053d879ec12f615eb0ff58306c13d6171b0bc385f6c3d36330d0f9887f4411424660babdc57b419c6787b0ece82e7412260c170f6b8587c193a1e9d393d959ec3b461ff912d79d9ee3f8a09aeab3dc77fc144a17c505b787fe4dd7675bb0fe75c9ee2b425c7b0eff858942c220bb6ae3dc5f4c409a17eb0ff59e4cc10fe17cd36315e1ee2bda0ce3275d85e743f3a1613048b82f5c163e0a9d04ce9aeec2fa67bbb0fdb87f143b5d7bbb85169be2c76dd6bbb8bff85894144a17c50fdb87dbc2c221ff9375d830bceb770c8d29858eac44e7e08ab041987bcc2fe60a0b05a582dd455fe09350b1c8a582dd771e59275953aeee17608550be98574c17a66abb15ff82b7ad5770c010bc48338c91761713051387fac2fd654bb054885a448ee554bbb45d85844409a78bb851b858942e1d68bbbbe5960aa917769f10fbf5c2ee197e0c01219d82824ce761f810ffc85844ae0608250fd359ceea6761da3041285844191a1ff90f1790a32a6771ff90b088c1ba8677))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49cf85c68dc9ae39f0b5b0f3d8289caf6e6006bf67d4c74b2ee5776b767d933cad9d4ecf8ff582d6cbff556cf8f669259c4d62640b04b18798cb14615c305e1857cc106624f2be67c57b4938e0d7504ba830e417aa69c6b267c82c43d9a0a73041987eac12c61e630ae182f0c5fb940cf8b4d82d6c180217890f989884cd7c9574f8f98927ccd7c9474f8bc498d3c2d924e4eb5a7c35d412ea0bd5338254d3e2d7a7976b1a7df53c3f2a6c12bea7db53cd1c65fe2b6a7c2154d8254d4f859d85cec2bd60beb06ad992daf29f08990fec5653e13d6734104c4836248e6e08553c5b5053e11da0c550fb65793e2bd609eb36d15393ea49e0a570f7782444e8ee5c67062a89114d2254a4f868885c5ae49f0d110b9b5493e2fde0bf72a2782d5c2bd25fe2b627d60ac74025426ba27c57a4da25544f85ab97e8c18aa69130ff585facdb45484f86718261c144e563717705013e16d20a8d2c6b57e3e2f2a35fab7c7c338ca8a2778f8bf59b68c86ad678f84008e13c13d97b8f8be082962b71f17eb10269c1da971f1fbd2b2b82734c71f16b70b089addafb1f09352b429548c2f694d8f8ed18355cab1f60f70ff585a6c16b60cdb0b6d828ec1a761f3b063d879ec190e098705a38231c144e0b273a478571c2f8e15eb060d827ac2f0e1fdb05ab87fe4409a3a6f19a0969dc2f1d748f866c82d5cd11e1edea247c26942e5d788f8bb19dbdc3ec5688f8acf82b9c17de5ef70b5e8cd041afa167d0bc387e1c188e0a470af582fac1836161b067d8581c180e0a1b04df85e343ff2204d3cfe90de4189a590f0b5b85afc821e0a3eac87c30042e460a6d06a685d342d4216b4a087c2e242f1208e3067185c4c3e267bf705c98364c115e0a55067693c243f8a0a6505d687b24139247f70ef1825ac2ed60a330599827cc2c160acb06b9882c43c92400f3bce85e3a801f09cf20fb82be413a2098522aa821e4831a6766a3fbc2b4c88397bf7973090fdc139e0af913e089cfc7fa26df6a1fbc7c0cef3a455d3c9b5b7de2f1241f704a4859b4a36a0a5505d482d342c6a16b50bda857042daa2f68a0fbc5e249f6e1ec8af7bc5d8c3ec617233b7bc2a8c18020ce30ffc9e7f4d2ee679d0b89881342f0e0b9306618364c2bd60a55278487b6c17b615e5061c828e4ef3a1e79044c823041a6150f7b7bb878aac1ef17eb0bed8211c178e7776b7bbc2cccd5da65b2bbbbc2d5cceed57779f7a9a6daceef204d0ffc90262f6ef17f904dc56dde131a66b6b5bbd3adcca6e5656b9bbc5e1c108e0a470af587fac2c360c9b05ad8286c64e955778af4898f4d94545778af49f61af2ef52372b2b565de768a697784f58286c2bd6161b371e585de10020c2114f25f9de18021789052a85e94800e1ec90bec8b3bc2e4278f2ad3bd465c2bd96a7786008216c2cb615eb060d827ac3fb609fb061c92adcd40574778600857b416aa1755042f8357c133e73e70b4f5c1de6a9e0c00a83bc27ac143615eb0b0d82f6c148e7bb6a7dbc5794cc3977b78bd68354aaf6f17890bb4833a43d917bb78af695c14648e0a38a5dbc30041aea09750b609fd02876f0c010afd9f78c2c360ac1041d828e2ab6f0c012cdb9198457024ecaacdbc57e4e16569b7a0db90de4668171b784f68238c15fa0b74a0dbd211486f25d2d238e5bade2fa66b8aa75bc24943ff248dcab5bdbef419d966b7a5f398f9a8d6f08e30ff282594bd261de2a55bd4adc180172b7afed87f42a56f0d750f60828e2856f08b504b65f2de1aea0975061c828e43d421ec10520592de1936168710405e2de2f1209eb0bf5857ac3fd60c9b05ad87cc4cf2e08b0af9bc30041aea097506609704aae6f248d22ab92f1a8e6f09eb1ed09af8ab66f15f90ee75acde3ffe16aea59bcf2142d6d73378bc48338c3ffe092d0696879fc2bbe1f8d04765d4de2bda1f032a8b594de2fa6765722f25e4de2f120b5b051d87cec3cf6170704c38231cdd6a1ec8af1bc338c64ee7e8b2d59958de2dda1ead1fc2518ded46e09cd0b66859fad46f0c3f0f668277ae46f178d107b548def5ae7c373a1b82ffaf86f6c373a1b857fad86f6437044f9d0de3f1a543786929e21ac86f4d5735739a0dc111a4036b41bde98cc06e1f3f0fc69b04ac06f0d253391500de3eea57d70afc9fb5c9faf0d250edf5df5e3fd6447cabebd6f5c106e0d25256699c8ab7af1ff9276b82be4434226a125b9822ac195616ab0419828cc126617f30505820ac1196084b2f6b90bcce1ae7ed730ebc34943c4a08eebf6bc7e3486cd5ed791379eb9ce1454ed7851783494ee4556d78bca8e804768a6074bd6bc7e3495ae09253c4352b5e2f1274d70ff582d6c130e0a271d0085bb4c8c65f8cba6bc5fac3df6084724e39984cbf1958d792f789f0459a25de6b86bc2004171209ed0b32822542c7220850fdc82ee43d0209d10ecc879243e3a1fc90be487ff413aa15f4b1abdb074147143578bed8211c7fea49c7360e5355e2f2a6516baabc2e0c628208032e625155e11c61fff25f292dcc2b9a08ab0fe1820cc18c61e6b05a18778c12ca5eb8bb2bc5e5482595657bc338334c3d2a15950bca82154740217d30ae982f4c104e0c2705138789c2bd60beb0ff58586c10b60bdb0f1d85bec128e173b0b0385fac108e175b29cb87c34151a54973f8b91e5acf2f0c29141751e5e409a5b96bdcbc22343e7d5b97a5319a21cb056088d0b6f54e5e13da08e338cb87e0c1086090f0faf82ffc10c60c6b0f1982aacf91a68873ec387f7ae32f0d5720cb5465e1a320b193d5a5065eed2e160f04af820c4d10e6f86bb4bd125c15f21ef92a4b9725caa0e16cf04fb8363c409a38b7319185e34a4055c9784da9d25cbf2627c4ba4bdb68cca2d549786009c25c2bd944978600857b4d22e4517204b9c25e16aa175534439289a812f6f173f8bda21cbf2664e2b78bc81348e2e68870f6f87e34f1254717b58b9a21cca2e0cb6b58bd4c5cd10e6517061f54c5e2c4a640b3a8b8ff44c19a29bf193f8e07aea2f65173dc35545e2c7a1702b28bc7e3494c5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0012b2b9941dc0024d8f131e97473c00335a50b5b680062d7a09bd1c92820ac18560a2b0f15820cc14661e33059982ecc2e16178b0455826ac13e6160b0f398202c1ad60d331aa2945bc106249af3e8e9cbfc9b1e71ff0b5b527fe2b7241deb8ffdd764805a7cb922ec87fac2d360cdb0b6d828ec3e7617bb063d8321c130e08c7051391dfae5ff0ce3102685b8413d61deb0bf58286ce10e15eb05f587fac2c360bdb053d8571c2bb6087b05138291c2ec61f633603829542ea615e50b898364c9e11477f9058975fc2c7e0caf0fe298dfc81be15ceb1bfdcf3c3bca7d7f84d29a472baff16cd24bf9537cbdbe706f052a9b87c169e163922835a5fee7be17cea4bfd78cccb65717fa6c787adaa2ff7bbf2bdf876fc13da667f068e87d7cb87e6fbf0fef599fe13da727f0f0e8257cb87e6fbf05ef5c9fe1222573f363f9e2fc3d3e178d3d995b1fe3eea587ea63fc200419025c3f0fb3591fe100216812e1f8595ab0ff78bf04b382a7c2c221fbd0f9b82734f5657fbf8f66978cc19116fbf8fc69b28c71126d66abdfc5bdc2e1e5c3f2fc95eefec77e16f70b87970fc13ee1f8d35f358efe100209ed3d9f95cfc897e1e5504aa833bc2cbe0b5f066f82a7c3da61fbd0471992fc2c4a09cd365f82be4199e1e8f3aef87a7c1a5e168d0eda8592c1a96083304998332c3cd60a6b04b19ea343cc56cbfab1787a3c2d1a4b070f4f592fe9d6e1f36a25fc76fcf17f5c3f0f6f562fe100208e304c18200c2c721de31c5082d942f5a17c106a98288c14b1573f8b2a85a7cb87e0adebd9fc26d4d27d5b3f847185fcc3fe6080b0605820cc14661e330499822ac2c160a2b05b58260c8f9e3bfebc9fc3004a27e15ecb49fc30042bda4577289fc2d542eaa751d16225f8fe3eea474eaf1fc5ec4cdcd6e3f8efb856fce47e16550b7b96c1cd5461e9f054f85a348b45723f85fb8767cd5461edf3e1fd777cb87f09b538d75b0fe94927b770ff5824ec2fb60beb05ec82a6c2cf60d310f3c82952a07f0bb33a4e94332807f080105c4943dc11120b710fb8952f2afbf082b0515820cc3c6608ab06b58d51496e573dfa7eb9777aa7bf08e30ef285694f25a1de2aeefd077c3b7d6ddf9d00992ccde5d75df8bc69d7ccde6633f732cd5e77e2f1208b113ba878a4bc5d71df90588ff44c3bf54df05d75077e9dbe4ecf343757b7e178a1fc50b1753b7e1062686f0ff585a6c16b60cdb0b6d828ec3e7617bb063d879ec190e098704638289cc0c640df2a185537e3f8a70fcb26fc30042f1264993f678362413126da1061495562c1bf1f413b3c5037e2f12641f064a9057cdabe0a2d0be69f17c2c6e43070bd2881342dc21ec90ef59757c17d6179b04045757e9f7a3f74b6afc338c935e6d67323785c4ccf3e16bd19a09941c148e161b050d88134bb79415f8bc48338c1412591f3a2f87964f8be646f384385c4c409a779d0f1c831941af20d290fa9833b2f8bf0ccd0be69a21c2d7a6e1eba2fc355c19c6559f24d79b59cc8de1f0d0b8999e7c2d7a334134438291c2d9a161b2ac78286c409a7cbcb3cfc5e2419c679370bd2834a48b2a1e39067685d8c3ea615c70bbc857ac126209eb3db35567e199a17cd344385af4137a0ae70537826fc2f1209ed04718338cc63e0afd0f7187efce53e531f069885f443d920865224f85c4ae53f17891026827ac3bd615eb05f582f6c2f360a4f0bd28cdd4fced449fa9838ae3c1a7e1f0d0f1a94c7c1a62175104868332c159616cb0419828cc3c660bb30b25830cc2ce61ecb04e585eac429d531fbdae8293ac63f39253477820ac3c560969041982ccc17660d33045f8ff44b939591f85e287f143d2e5c1f344385af4c43e17cd0b179b87e3cb2416f061c82f6c2bd609eb045d9de74b1e60a0505e885f447189621fa4d79e4dc2f4a088eae0fc33342d9a6d670f869563c195d641f8bc48338c14aa0a65047287b942dca17130f6487c4c2b5a09c92df785af4d10e0ccd36b3833b43e1a796eadf7df3bc199a0a2d0be69a21c93de78ef05e28219c1ade176f0acb859bc724a21250ed882ca42ca20c8ea4f7c2e2411c66cef3f0587adc1a6e1db70bdb8e49418560a2b0519878cc15d61e7306b5879243bc63545051187eb41aa57cefa07788134c6dd6cef8b8b9b82cfd9e1611253c998e49cf178ef85048355cfedd68ef866685f34d10e39252376822fa81df6977233c5fdbef6de09a72183881342fc209eb0af58266ce2dd7b6fb6b794c1cf2ba63070527965bcc6df0ced3e5c9fad4b6ce788eb6b7c81342fc209eb0af58266ce2de178ebcb7d363cfd69596f86669380cac3a6886b8b7c59447ca9516f8516926bc9f5d416f8f2c85e24409a16e104f5877ac103615eb05f58306c17b6179b0f5d82aec2fb24c6f0f6485f44b3f640070f1c531be2f1209490ff8916bac8df178906718219410a656b6b437c5fac409a59b6b837c5e2415ca0ce50f6492734aa3a788f3f5a53ebe18020ce3298e858443fd66ddd201691764f9720c7b0b838261c1b12098921109e6bc148271610b7882f8c83ed45af8502915f2f35f0c0122e6857c45ee949af8bc699acae35f1da30fde877dc137e16bf065f87ffc157e76af8f6f857a42fde452ea357c2f6c3c760947290182ae2955f0c010bc4857b4c71e0a910b4887a44194e0ba70ad3824942c220d31064d82a6c2d3615eb05f587fac16761787049d85f6cf3856f2f8f4a8565417a63a0104138309c144e72370af582fac3fd60bdb0f1d8251c2e7617eb2afd5b4be2f1a6fa30ffc88134cc565e36a297c5b9c16ae0ae70adf87afc17ee1d9f25c783334fc5f083121fd578be2f123fcf11fa8b1bc3d91562f84e698a8acc5f0a7b0f3d857ac3fd609eb0bc385f6c409a6356b117c7e348aee09110f988774411620aed05e699ad4819e574f0bfa877ac143615eb05f58586c17b616fb067d8291c938e1675061c85d643d6947cf84f68a404130617dd052e87c72e79f09ed04718225413060b65052e8200c3bc60d6b0bb5878cc16660d0b06b987d0c5e8d) (ReplayFast.packedGroup 6 0xb7f0417857e41222d86152308334c3da6ba81069282ffb48c3d86163a0711862fde09116030825fd60c1d86185ca8f305d0c30b5b0ff585fac108e49c73e036c1862bd21f8d63a0950dc3da615fee030c5e2419c6d7a10496834b4b66eb7a1399ba66851f43168720609271b6f431f8d240975e87b7420b950fca8f30416b61feb0fc69728b77431ed37ea076e868aee0d256060aae863da6c740e5d0c57a58e818ba1862a9a44be7431def06c6b6683a743dda104f5941dc2bd61795068385a1c3b5a1eeceed0c9fd45fc2d340f6d0c7c0c3c4a778f0f2c87fac2d361f3b0463835e42e0675372b82b260466020bdaecd0d1d3c3bdd99a1848887e343ff2414f0b438261c2bd61feb04f5b4d03c3430b89409083335d642087d19db87af43b7a1ecd0fd185e8c10560c2b0515858ac10660a330f19824cc1766170b0bc587dac13e60a8b056587f2c3ce60d6b0585882c5b642f8a10fb882dc42c1229e50f24b128489ce089505c282a143d7e15e90adfa9284ae7e09113a3b692878e82172ee250c7794134a2a94fc50c2005e1421de505a287d14895a0c590be083423e143080105c48238c3ffe089504b2879943bc60c6d0f24b3c842f620d09284199b9b9e43080105c482014b6820c5930bb85f0412420d0905e48264c11060b0ced90c59943ff28b20f590c5ffc15be1dff506062c86676e17a30415830ac1456162b0419828cc3c6609330bc58582c15160aeb0f398202c1ad60b0b044aa6484100a21610af4826bc3b5ee12104889e4fd8e81992185c48238c6a0209a50ef1879242c720d530f5487ee3c2430b8905b89123c3c9181218af4820041712c3c119db876f410560c2b0515858ac3c5608330519878cc12660b3305d982dcc2f1609ab0fd587dac15160acb0fe5879cc2e960d6b0585834cc4162c4210fb882dc43d021e49461082255af821da54ee06308611c61de504b28591468861de306498298b8843080105c48238c3ffe08890b84825043d0217c10ee0adf043bca09650f328778c3c9217b105e482014b6821fc305d1831b4132644e704419c6dc1a19b7c19432b5f06171208e319db820ac18560a2b0419828cc3c660bb30bc587eac15161e7306b5822546a0209a50ef18badc3c91c3c18bff82b7c3bfe0c3f143bafd033b8308e30ef18230c3b860a62c6e0c5e2411de61d73bc787fac2d360b5b0f3da17062e0e0c8704c38289c3e6208b11d00b870412921e2916379be3ba3837f6714f28c1dbc38317890f64833943f52622f052a6fb06840e1feb0b4d82d6cf3bdaec18471bc304aa0e0c7d1c92826f43ff2082b0615828ac3c5608330519878cc16660bb30455827cc2c160aeb0f398202c1ad60d3379a0a13042d1a09830401858e43bc60b651c508821414b2a4c1043b87f342cfe5bcd3bdb6930641623fd14460613063e7e178d6460856842c22087710589877b918371df193762306178a403ef860c26346a4a0a2f06a7827e4e7bda0c18af4b0306897ebf410b8ab1d037e83fd417ba0857151e82602d26ab945fb1e830d1159a07dd07d6826da3050d8586c148e49c771a071d063f1a1ff90488915dd868215c529a77ad06f2ee16bd71a072d0619f20af979a0dcf7c145db3419af7821dba6830c015f20857b3c6831f8d0ffcb0d061802a1410af67f506180215ed066982b4c6a8a1e6b04b5835ac10660a330f198592c11560acb0fe5858cc145698410eff85ffc15beac410af4bb9042d7a3925061f87fe43f1aa14184888aa043fd617eb5f20c5f6c3df6084737e37b906acae8641061f87fe4a2fe226f0b66918dc7fa2bd81369787cfb0c831f8d0ffc8244455021feb0bf587becd89e0c010af68aa043fd617eb0bed87dec3df6084724e3825d41aea47c70eeeb380358831f0d0af487fe5c88294413a279ee5b28830c8d061f79106191a0c3f31e087fac2fd61efb36279ee5b30831ebf50207a1061802177d0fc68244471021feb0bf585f6c3df67cb6d020c56fd0081c0419332b9e0300830d257fc0c57a5fb01bf81baab822ac195616ab0419828cc126617f304758212cbd264ac2f3c0c57a57901a781a4ff878db8f0315e90ffc908ed7901bb81860085e24136215b130be87c5b97031ddd042e62e063cae8380f9c0c30042f12f9810ffc826c42b627cfb0f8b60e063ff2ba80fec0c7fe57901bd8185c4827b43ffe1e830ffe87c74126a7d8f0bda831b411ea52a2f2c0c32c43e4e16570af4be6061a4a1ff95300766067982bc80ccc0c34442b6de9818bf58ed15d501c981845887cc47ff646932f9b7460610b60a5b0af587fac104e1e7b30037fa062eb6402d0b0d8789cc0c5ee81842d8596c2bd60c1b04f585e1c13f649c72f9b79a063ffe1ddf2e1f87bfb0d0315a505a18bd1b7503517f0ed1826fd7901ea818af68338c13d60a1b2be0857ac2c360ca30f918571c148e085d338c85c4b79031df70acfa7207bc020af9058a878543b3eb881047b87d3c151e49af343787facf26e17a5273e6e2071e02ef0104daa8c05e10249af39ef87b3be1030c010af687fa4103215f70b3ba4c042f1a44670b5e9595c2d9a41b2f780edc042f1a557324d763c063eea9b015b80f9c0413ee1f8d2ab979c06ce460d8f0b67943ccd0de1f0d26c79df5b360309b50b46a0c05460209cf24ff8225dfa029301851b85844dc7da3018b5393b7c3b4d83018b079a5fbfa03f50136b387fac2fd617db042382f1c17ee6776fa80e2405c20239250415828ac3c5608330f1982ccc17661e730699af8050202c9018b66925fb12033fd1069982ccc3c5639257080d595c2d9abe014080c59dcab1e15cedf00c2fdc93fdde0185f78767ddc030bf7530093e1b9c031ec1051a63806b67e0c2b0b1c828cc2c161fb8f300c58e44769a60184da832342d7e0ae706abaa0042b42b2012b2b9941dc0024d8f368e6c80618fa09bd1c92820ac18560a2b0f15820cc14661e330599822ac13e6160b05758202c1ad60d331aa28ff45d00249af368e927fc156e717f2c5f878dbd00349ff28b76a00693fe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6318fffb18c43dfea631ad31bac838c631fff6d68beb44105a15b6ed18c30042f121fff06208232415ae0c370416aa3441a22404f0f8b688c63ffe0abf143bbf0c7c3c2cd10de18c7ffc3bbe169f0bef8577c3cae083f6ee87d0c63b465c3f2a18a90c4107e93d0d218c56fc3b3ec5110418857a43f1a17ef50187a0c63ffe08d7042f879fc1afe177f0fbfa4f44d10efed0d018c7b4c2c4ad3d1125b87fe4122264cf67e89cdcc147dcfd1ac158e804115e080125498d8dcd1a609cf1afd87894a60e59730b0c8350414de1feb052885f551522091b2d7374f46dd9e24b6c9e8e77442fbe15ef0aef87d9c2bd28dd12b2b777471ba2c510cee8d0fec3df2098d057399adb1ba30ccd0f6f820c4d10dd5d1a3b9a9744b87e85d0d2e8c2c5c1a4a423ac2e8c239c1222c750dce8c5844eaf9d9d1e770a2d4333a31767052b87bbc10be08df677095cfb63a31f8d0af4955dcacae1ecd0bab70746185a1e1154687fb46105acd10df68c26dc185acd10cf68e13443d7eb8115468878443f6df6d18416b6b436da317890416b1b4415920c176d6871b4709a2a4d15dd07eb46136a162d6d68c244551a19ad1aa1887afd25a2177f6688bcb46b87e1f7f0be99c7f325a3ccd12e1faf34516a217d30adfbb80379a317890671a7346114a0ca50f8fb6d8399a3cd115468820fbe9a31fff067f85bfc3cfec8d10eef693461afe177f6688613463ffe0a1f048f87c7db52198d18b4d82d6c64e9a8d18adfb23463ffed31157a885c9418ce166705cb85ddc19de0c1f068fb6985dea2aba1044f7bd461a4a8990d7a8c27b43ffec751068e82c74142e1e170bebaa98415fdc75184f687ffd66a21e1d048e85f9c102e09d76970823fb16a30b17041bbac8366a31fff0ffcbc14415f2b55105f382b5c143e0c4f05e7aea443fd6169b05ad97fecd7f65e28daa8c30042f129c51732882a442d221e91066482e9c2b4e0b312b6b857a419360a9b0b4d87a6c2bd60beb0ff58306c167617870ba3824ec3df6607506c39271c12ea0d75054a826550ca2e6910b767994754a215e905ab9609b0ca315ed06bc87b641ab20ab90b6e8217354a31789067185e5c1a921fe3046785a3d752215e90ff5b4e842d3649c73f7189fd338a315e9662882d5cfc7dcc51860085e24152216910f4882e9c2b4e43c1064d82a6c2d3615eb05f587fac16761787049d85f6cbeb5f051860085e243ffef191054885a443d220cc905f3836041702a59105ca85e54132a9d910598857b419360a9b0b4d87a6c2bd60beb0ff58306c11f6178704ed824ec2fb61efb06c39271c3dda0d7504baa464417aa0bf50f5a87ae4197a794ecec8c2cc415361e9b05f58306c12760d4706c387bb4883215a6d2c8ee645fd221feb0b4d82cc373230b31064d85a6c2bd61feb0bc3a7a4313231da347707c64615ce543105abb5a43232315ed242787fac3df6084735a77fa462fb61efb04239f33b3d2349c70af687dec3df63ff506ba877741469d691ed48b6984b04de6918af68338c3e061f53059e85c0b752317eb554876a463b2e1f770b77b344355231efb0423bd443152368d32fb38d3943ee21708c948c2564fe39e291860085e942ca25e433c7e7f24610020b89047187ffc4162fd1105e7bc244112a09a50ad2879243bc6086d27048770c2f460ba315fd9537cef0e1e8136e3825042d09f091847187ffc3bca46b704b787894ef1e1e59061c87fac17b60a270af5822ec2d760a05327987b0db6221de315538254c3f46208d159b9de1cdb8ddb11867187ffc3e260b430b898298c2d461ecd0bdf74c463f1a5430c988c5fac3bb617db0423956db062364df0f647f44611c6098304018778c16ca7d7f044a734478a22d6610aef7d446938ed34106ba87654ecce1fd53966714462f120ce35c0882294194a16a505a48304c2bde91110f86822349c9e1deec888e1044193e1ed361088233c2bf2c5e10b9b9c93c13d2092579d0a98443f1aeda10bd785f14ae6e092ed308c57b42d7a1f8d353b91f8c1b1243b706ba92edc13d60a1b0af58586c17b60a47051c95c159701c2118adcbdb842e6e09e90b9b9c93c124a1f8d0ffc9728c3fd6089b0b4d822c43e62ee81395b82623082317d37c08c57a4d715b811ddd0a57843e1a1f8d066cb37842bd2e0110be9bac846a6a76aef008f00441a4a8b80e008fac85bfc20cb70492a9783bfc3a5e10f1285cbc10dee1a12b2b87b342f1a16df2bef89f04a07e4b7318e091ad485e608ab065585aac10660a33049987dcc2fe60a0b052582d2c3cd60ceb0465824ac11d6084b386b91adca7be0894e6f0c57142bd28b810be99d145d64195e1fcf0b17843dbda5e19692aea038bc392610adcbdb83f3c3e9e105ca827a534c20cb6f4f0f1d04196e092545c0858443ff2594f16c29544bc3c30c010af687ffc16aa17550f778217c14beeee18af49289b5dc3eb216770c5f4d00818ee18be9b1e03edc317890671aa985acc2d2e1597082294194a78530af487e34dd6ed9a1064f87dd536c21ed349706cb877742cba0e970c787d60c192e1ebb0915dc2f120ce3045283294154a16a506a482d243fc678530af487e343ff26eb72e518327c3fd60b1b044d85a6c3e6208b10ba882234e9c60c010fe8826043e4208a105a8824bd7ec20cc50bd785995d2c1bf618b5d87aec2b7615eb05f58306c8d5e1f8724e3969dbaec317890671829a441628d6163a082294194adb61b75b8327b36c31789067187654172a17950692878951cc21e1f05a48304c193e092f0bd79e14c3f1a1ed30b32bd58441628d6184469d38beac3088d3a71b2585d2c217510f988326c2d3615eb0ff585e1c938ed340f4b0efe051c0233b6e4b0c27ac3bd60a1b0af582fac2c360c9b0b7d85a1c3e360887052387cc42dda49c70fe890adc12e98e61e3a087b4c2bfebba0eb30c5e2419c6092d0696857a43f1a99a147d0823b3b4c30b954d30c7e54face8ba0d530c5c7c16fe457705ca8349557420bfec930ef1843dde085f3233824442bd2793ede30f11842e3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d31a17a0103a29317d30516a0103c293159f50a4eb624b87e39250415828ac3c5608330f1982ccc17661e7306b5834cc416235451fe88767db4928649c5a8857a4199aaec0ed24c5f4d9492c901225ea010394931fc504576292610020b8957c485a04156216b1042b858041602165756c4b31242e2e0c2d2527aa3439893f8490ae285894178a08370acb85f4c105ae98136d1aa343f0930cd94024820cc105633b7041b85f4c105a0d2554689b68c2fd64acd0ff582d6db30180498b9982ecda56248cd0b8482da411c1af89cbc4859542d3ee4b1056f87b4ddde19789e1c487b7c2b3ec5117f6882f35ade279737d78857a43f1a93896504b86843ff2091146e064e262b8afaf170d09875b8713ad89054fad62419be082d0fc6857a4a86dad898b73b56239b1309b56d6863626193eeb20fac4c7b4df5e1b5898f69a7fc3ab13083162448334c3da60b574d44877dcd10e0ccd2a18857a52312fe89041b8345c193e1f7f75906462619c60913068987f9c3daefd40ff44c2b9c19c68e895b448584c3c260bd77ea063a263dde085f4c206da262f120ce34344a6104125a0d2d4c8461a262f120ce3045283294dd6d9a89aa18857a5a5120af70ffb8283db5621ef6e944e722414ce0d6704f387f9c2c2e0d170fb3820b4e86d9c898af6ad2243b3a1ed70befadb443bfdb48986abb922450eebc30f244f1b4411befc30e244c20043ffecf090540832c43b2e08570fab8335c3dae0bd76f848595c3f1ac1d1510485c5c2c4a08370416bbd43be1309b52e1f9a21da3e20836e784c2d5c2bda0ce30fffbf4243b3a09130ff38283c19fe15e9558485f7d44125ff17a986ac26136a5c3f3f17877fc199a0d2551849d9ed4411a30985db87fe42c229ad0fe84c5e2419c61fff5f04824b41a5a09e70ffb8217c3cfe177f0af4a8424136a5c3f3f1787dfc199a17d34c84c33b42d0e09870af587fac13d617870bed82f1c1a4a6776d084c577d8de2fed17d78a38c37c13a2090ae2877dca86215e90573a682578625c3f74588333533a217890671a7345d64217d30adfbe603341309b54904a7cc59413f2090f8fbeac3e413bcb10fe2a4ac4175d92098ed1bebc5ade1a209c104877ddc8118209840087ffc11020a6706b38779c3fcecbf10ed1970fdf5e24c7f60e88229bc813b809042b87bbc1abe9ff165f86e02750120ccd62588355d3fe1a8098fffaffc43b2e0cd70f6b82f5d0be25c3f70f8aa3443c22b1d10b8b6ffc73fe21ebf77f867fc63b46c1f0f7f8e17c417ee1789067187ffd97e208a5065287ddc2dde1eef050f87c7c193ec4b10af485f4c199a6b8ae5f8d50c5c7e21655057b8237d13e20adef1f8c56fc15ce09ed7af885c7419be17d3402083334145a082d27f987cdbebe395f10efba37455dc195f184dab6ac5f8620ccd6258617c610021fff054085a043b2e0cd705eb820dd13e3c4b10be9833350081d1f18be983335cb01e1f18ed1991fd83e3159f2e1f87afc3dbe0b577d78a5bc3dde31fff052b8297c1abe169f7d78b9ac3ade3a1b144d865bc63ffea1b144d882afb8de3177f74d88577bf5e30a090b12832fc2d7e1df70fffbfdc42dfe1de7050f8297c3bbe0cd95078876f4676e082b0515858ac3c5608330f19824cc16660bb30b8585e2c3f561e7306b582c2c1a6620b148788568551a20ccd0ffcb43c43c4a16af4038825bba1e3fbb16b38643c6d66ec0f12a6f683c7e862c0f1866682445e9a1ff71866c82b9c2b7e9f718af485fbc3b3ec5110666bd0c50f6216bd0f5eb868410560c2b0515858ac3c5608330519878cc12660b3305d985c2c2f161fab04f98582c3ce6080b06b582c2c1a6620b156b887fe59ae1ad718f12829bb9ae3b671043785cbd1ce2662f0ad0b39c5dce216cf21038796411ca1feb061c8289c17b63a010af582954117616bb0f5282814c9e62b3722be87b0c12e20a630f8285c23dce308e34340b98039ce37b8f0400639c6ff7e30bd04ef6d9c61222d671847187ffc1062159f7a18a1ec42d7a1ebd0ede820ac18560a2b0b15878ac10660a330f19824cc16660bb30b8585e2c11561fab0fb5827cc2c160acb0575879cc10160d6b0585834cc416297b10b579537d00e2096f3bc787fad20e20bcf4340858e43bc638a105b29241b20e31fff24e7824fc111afc90c038c2004171208e36be08779412ca1e65159b8778c3c920d4105a1978fb2f630bcd0fc6b86858b620a6ec3d8ccedde861fbb18534856fc197ea8d1066685fbc3ffeb3b10af48335b67630bef0fff857a43bce0c5f0adba96c5cb62096f05e285abd2b621eff7a18b5f042cca5ffb743082f3b2b631da35118796c69d9e778ed2d8c7b4d4461c5b18bc49de3ccc5e1feb0b4d82d6d0b81e9b184f387d5c103ecab0c4d8c5adc185ae6b14758aa3443f3e86b0d0d8d344d496296b16758a7ac5dd62b2b0cf58c34443e6deeb1f35892cdd9a21ceb1868882edb1d63178905648329c185aa8d0cb58c34443f6de6b18bb38295c11beeab0c358c5dfd9561fab18b77bfb44193ddab18587826d5eda1eab1f0f0830b4116dcab18fff8235d7da21e7ed958c7ffd3301d2b18666b6b43256315ed0be9820b5c962179d799897e2b796315ed531885f4c105ae4b10bce97e2c3f6ea8d10ae38cc04c699e4b1ef18bfb4349630d110f8b712c7a16209b5645887ffdd1627e2f066b7a2c6a8625b7721fd722c610021fff0440a77443bcdd0b18fffbbcc42d4e0d6704f38779c3fce1f677b688345b3e6308df5f187bcc61aae15ed067187ffc17eebc31699885e741486164305098584c3fae16ff0bff85df41a4a17d304168358de663a8d12f278571ba6630c010fffb64c5d0629d31062082b5c2baef6d1061b674c63ffe8d31052f8357d7c618d31d118bd4c619c61fff0689833fc3bfe17d30416834942bd21ff97420764c62bda0ce30fffa84c43b3a09130aeb833fc3bfe082d2027a7b4342631fff6d18a78c414bebe31856fb78c6105ae1e0cf18d013d1c62c631064fb58c31c631fff0f3fbfb443efd) (ReplayFast.packedGroup 5 0x17d35c4065ea610021fff064082c442e4e16a705338359c13ce1de70ff38585d71920cf9057c8769d9b121f67263f9cf7b8753080104f687ffd4d5216550f2a8255416ce0c570b7b85bbc3f3e0c5f0f2f85d7c12021fed5464833e415f216f90b8a87854199e1e8f0af4b3624153ec1a936ef945fc3b46c040e0d4c5e541a4a0cdf0fde82734bf1e09190b79828cc3c96678f0fda85a342b425b070f4f69aa6180217897a94857143b2a0b950bca82a54132a0bf7615483104119215d70692830dcb87eccc8e154c30042f121fff425487e0415221691066482b2417ce0c17048b83495aba20b170fc6970fc11cd84a98fff834943c4ad0a9042f879fc1afe177f6b3087dfcb87e15dee854c30042bda1fff679482d542eaa1eef052f8357c11be573f04dabbb839e53dd290bf7857b419c6ed29047e87bf413fa1dfd0eff82dbc3da65c3f0bef824443f1a388126a787fac2fd6c3290fe782be5c342a208e194c30042ef20bd1149a82903ba53f9c904dab9a03da538d292e1f857fd16a18d29ed6887b7bea53dcc9067c82be43df20bf70af68338c3ffe93c90ece823f43dfa09fd0efe8244c1a260c170aeb832743d3a0cff0fe78593cb1fa15e90ff585fac2fb61e472dc7881342d7ac2290bef87e3467ee27f5064d82a6c2bd60beb04ad82cec1276b2290f4a856541af215d9055c6c8a708523a8f0bbc85e945e023d10e114c5e243e0609b53f0387df42d9a17d3043fa10a56f92c0290af58cfdc2dda3a8f04ad859b4894584298bc4832542dca77fb75e4857ac19361e3b714882ae43d9215d906ad8c7bc17d6173ae014c5e256f9215eb04ad82cec2ef20d790f1885f442bb244a3361f6df2618020c9b0f1d829ec14aabbc90b5ca4a4417b1bbc98600834643e7278fcf5e4c5e2412b60b3b0f648c7bc2ca215d9361f64f263ffeadc90af38235c10be1e7f0bbf857a5acc2edc9f9688577b5b931fff7964a67242dfe0be7056b8287c14be0bcf7ce4826d4f87df9c98fffbd34412221ddecce4c2d5c2dce0c010af6afb2416aa17550f778237dddc209b52e1f95cfc2fa6ff80df64c5e2419c6e6c92e1fa36242fa696c90452832943e3ef810cb64c56fd8081e6c9ed68820fc2bde9ac90af48768c2fa69c80cd64c20fc2d9e0d8f0af49b77ca2fdf2c98fff8205c13ae1e1f04af827fc11fe17cf22bb9f0fc17bddcc985fb87afc2b7e0b57466473327b5a21e56c664d50c42dceb8c8da64c7ffc2bce08d70f3f85dfd7191c4c98f8b827a4145af380dc64c32fc3bee09bf0573aa3262d7e17890671bd524114a0ca50ecb85bbc3ddead890b5ebf5241412d3492e1f8e494193e082b0515878ac1a4a17d30419878cc16660bb30f39834cc41623fd10af49badc3ff20ccd052aa2304cc5e17aee9a4c57bdf562e4b10f69821f42c4a9f70fea4c5cdc13d2ad490af7830b509a1ad49ae1f8327c2fa65b8afaa4e2924136a0d5770a48567d5b125c3f1c92828ac3c660d6b1aa2a252415bed149045b625270c92))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6bfb4c6887fac2fb60afb0f7d87f641ab20959042e829043faa2676cf74c7f0da381eee98516830b4790a8ee9ae1f85ffd9682b8c8eb74e5ea43d7e1fff51748579c11ae080f0fcf8217c3cfe0b7f0bbfad3254d520cf904db857a5acc2092576e468ba617ee0c010bc487ffd51d20c410ba487d2418ae0ad70beb87f5d4d521f1704f4a13a43caea4b15468613a6b87e0c37113785f4d89920cf95dc06a3a63ffedd69057f85bfc17ce0a1f062f8297d4d5215b70f74a0da4136ae6810592858443ff2fe817db487a542b2ad18138e78362413121feb2cb8a4c43f6d30c010bc49d764f97264990ff5836241312169b3cd7b0da43b5216f1306f9d5f386d383110bc460da63ffef4d10f088777bbad30c010bc4857a592d21f81054885a4416ce1e17048baa5a41412e9692e1f82c5c3ff2226f0be9ae743d2d3c1d104736a5a787520ca6e4b4c30042bda0cd90ffcbb9a42caa0b550baa87bbc12be1f5f046fbbb84b87ed9d0f734c200413dacd8971348795412aa16ef05af85d7c12021fed054fae32415f217150f0a8333c3d1ed26936ef945fc3b468040e934c249583521f36f134c5e2419c68c690452832943c3e171f0f8f857bcdd6e5c3f46c4631a7a0d215c50bca82a54132a09250692bc1a571920af9743487f7cb87e0bfef434f0aa410ee0cb70fde92abbe0d31783615487edba0d315bf5c6482be4162a1e156fd4820bcf87e1fdeefd4fdea42d9e9ac906c79b77c3b46b880fbd4d70fd9682) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa6305ff61866a862159f0573ba863b43309b52e1f9cf7bd43317ef7774a3064136a5c3f4774bf0643f6eb8c9067c82be444dea780fe0cc34942d7e15bf50a4833e415f249ff04e7630674832b8c9041f87edc105af5890bff6906619f20af90b7c82c542e2a17e50f0a87b7c105a0bcd5ff4857a43f6e1e370b1b87e3540330911344e9cddc938ee3e8dff4c57a43f1a09110b5f856fc50ee87e904e79a27467ee3df739bb8e804938ebec0c3f4c5e543c4a85e90b5e8cedc18560a3304f982a2d2bd2689d39bb85e3dc7d30c010af6aa7a4d7f60d19058ca6344b2e60a41042e87fac196a1f7b0f7d828d42ce995e985a785d3c2b9e9ee920b1617a66bf616190bc78273ce6ee49c754f4c30042bda) (ReplayFast.packedGroup 2 0x77dc10020b890fffa94642d020cb1052487c9c112e1d97042b87d5c19ae1ed705ebae32419f20af90b4b82a5db43215e90b2bb6b443f1a0bcd500c6946617ded6e9066682fdc2dce0b57065f8767c13da08e30fff87afd0c320d1d0bc187e0c10860c430b8f85fb415feb8c9067c82be42df21715060a87854105eda190fef9741c105a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 106)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 79, 84, 90, 110, 113, 145, 169, 180, 193, 206, 212] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h79, h84, h90, h110, h113, h145, h169, h180, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b42 b45 b55 b56 b72 b84 b90 b96 b103 b106
