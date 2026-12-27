import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716)))))) (.fork (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 8247209713667) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 95118293049477)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183188135269272494218) (leaf 1171471)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (.fork (leaf 120294539230241169366663302) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801187861) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782210711)) (.fork (leaf 122712686017380005652349062) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 6107144219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (leaf 123708011454623))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005338427527) (leaf 127005875298439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (leaf 59926403964965))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59927477723173) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971407) (leaf 131404458745999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 64325524299813)))))) (.fork (.fork (.fork (.fork (leaf 64325524299797) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))) (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (leaf 192))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (leaf 12953559201))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (.fork (leaf 1679437) (leaf 51132727140421)) (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364644900102929465358) (leaf 114912858267791))) (.fork (.fork (leaf 122609573945487) (leaf 131405666967695)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 123709085573325) (leaf 123709085573321)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (leaf 1744981))) (.fork (.fork (leaf 64327672078421) (leaf 64327403610181)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319253) (.fork (leaf 121510330671253) (leaf 141452438435198677238186132))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 135804116164759)) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 119311441666201) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 123710025212113)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15369789603)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512))) (.fork (.fork (leaf 1925227) (leaf 61030211084387)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (leaf 131407143362735))) (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 70926084202605) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 140204310323415)) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393817) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615723) (leaf 8389615707)) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889967))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (leaf 4210951))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4309291)))))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4211027))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4227417) (leaf 4260185)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 4243805) (leaf 4211039))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (leaf 4260215))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (leaf 4325755))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4473237)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4473255)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4489649)) (.fork (leaf 4407731) (leaf 4473267))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4440509)) (.fork (leaf 4489661) (leaf 4407743))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4407763)) (.fork (leaf 4473299) (leaf 4522451))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (leaf 4407783))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (leaf 4407799))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11677319179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 14227767307)) (.fork (leaf 745483) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 10200743955))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 15033171987) (leaf 876563))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 10201292824) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 11543085091)) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 11677687854)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 100067638165556)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 109963242962996) (leaf 116560312827956))) (.fork (.fork (leaf 12080341044) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (leaf 15033172035))) (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 116561655005256)) (.fork (leaf 13422518344) (leaf 123158724870216))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14227824724)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (leaf 14228021332))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffc88a484a603af03bb80f3c07a843d581eba202423dd1ffe44484228812101d6c077603c521e301e3d101211ee865e47ff9107d0a2a0a2e03b101d901dfe0f3f07cf81f400fac0faf43ec83edc886c403d0fa709ce068781838143e44264251110851aee86bd435f21a301a3c0d1f034581ab00d30d9720a66879242db012948664fd12139e04a233f5440b220d218500fca0ffe8239411f220aa1e0c0f1a0f1f82390fff220883fd80ff907be881a440c2202218d219443b3e19dc3f3e20243ffc0862075a03ae81db51dbc077104e710ff10ed6078807a701f841fde07fa819f040061fba10380f5407ad879f065e61f0a17800cca077003c701f700fd043ed201e87ee85678343c16be05336197a287c0c1c41ee03cc2129482ce858962f5040061eea102c0edd0f3e0a66c3d245df01e2c0fb407e621c103cbd094a403d21a087ec820030f39081a060e879b060e875b438021e4211440eb40eee819f0fff21da21dd41e7c07a107a701ea10f5607ae201e81e8d877485b621c107908299b0cbd1a1e437e03c82129619fd0ec51dbc078c819f0fff21d601db40f15033e143f0e068752876b03c440cf8200223dd8688845202298120c1dfc0782078f0203c09000d0f201e90505870c43832197b0e200ee6851002511072d0d3a8d3e4346034780d2806d4037401b780b1a406420dbc1c68299a12958bd501900b5205b66b93058986730d0f86fd0d0f86ff075e867d4343819f051021bc22efc0edc060e1539c1ed8200223dd0cbcc06421a2a25380950075c0204017740c1c04a217f521aa90d5686ac4356a1a300d1a0d1e068f81a500d420db6037401ac41aec0d2f035e81b781a7e0dce02c6903f8820a06324319a1141113eb0010315230f810ec088f55fd819e8125c0a7e4657aaef909e028fe0c1c3d00819f4064032abf0b82db10cbd8664a9fa08620eb603b203b7c0ee50472865ec3364239c1e88299a1dcd094a34ac4379a1bd00ea707aa864e863403b883c780f5c0fb707e781ffa08e423dd0cbc8fff20fb90c2d0a2a0a2e03b101d900efc0eff03cf03e7c1f5e87d807db0273880f48533424f012940f248a1e02c68343c0c1c19fa5b48bb5c8299a19791ffe42f942f0017840cca077003b901e381e3e07dc03fe2273880f4849e0252907803cc43ffc85d68bbe05df81db81dbe078b03c681f681fec89ce06878f079093d07b61a1e422e04e710b9508620eb683bb0fff209c10b840f15076a85bc8451077741df8200215d084c4426b214022538129e04a8025481dd40b1a08f7432f30190853a900e43a8a1d490ea6875443aaa1bc00de406f4037b037bc0c1c0a1f039481cc00de6072d03848bfa90d5486ab435621ab50d18068d068f0347c0d4206e80358835d81a5e06bd036f03738313841050319a18c9187c066a5d71219f40cf4047d053f232bd147e8c7e1af707a58299b019083988509214281e410a26051203cda1e710c1c04c2435521aad0d58868c0346834780d4206e80377107ed0d7a37c1587504a20307013090d588d1e82e104005e0f215300a9a054e03c081018081205d902ee109c0839885092032019540c1cf9da0a66c064034501838143ef86e0a66849e02a4815040a860546025281290094709821dfc0f3e83b704005946242652de006f40383238390e1087094379837fc0e36072a073f01bc00de406f606f7837dc0e2a0e76074701bf81c5e0730038a01cb40eaa0573211da25380b1a10234356234781a5e37d27e8b04006032108bd0a98054e054f01e04081205dc03ca218380a20fb320b1b07a20a668fff027202a3c0a904224421881d680ec636580edb4220422883bb80f07033e0800c2022103a25380950053360320287c0c1c2fea435521aad0d58868c0346834780b1a06b1036f104140c668799461f013a058261e6a1ffe41d960ee1033d0fa2d96208008fff0206010341d6c0efe1e0f078a832f301901adc06e96f790b1f07ff83fd80ff8076d03c501ea01f5e07e3823904a283c1406402c69074cc9544038163ec64a080088f76067a114808a6080f02401071c3b9c287a0ec41e0c0f1b033e0ebc0ecf819f07d1819f07a803f1c0cfa067b01900c1c0d0f02c6bf7a836e236fd0d180691034581a840d32c01e0cab06da080088f742290114d5df4128a0e2c4ba95df50190143c19c915df2227d0d3a8d3e4346034780d2806d4037401b78326e403c6c1908f7432f3046d8246418a451701d880efc079e07cf81f400fb00fb6201e81f4d139e189119e521bd00de60a1f03070a9f80f2484a20cfd235dd0d7886bd435f2d3140d18068d068f0347c0d1606a8036a0353c0d5806981e0e0408d0b1abff208008d0f20b7a1038129c077503d081ea80f5a403d03d1a273c163e406419e521bd00de6060e0811aa9f87ef206ac43c8234780944058d0697b0f0a0b3217800ee0078e04e78287c0c1c058d2032396ca0a4a2ef80edc078b03f302ebc176c403d03f62273c163e33ca437a01bcc143e060e153f062596d020f2f436e236fd098884c5425101a300d22068b034cb65aa09f103908282414242002102c807a1da2139f04aa0800840d201e878484e7104e50a960ece03c140cfa09b216340c1cdf460800c12a4206815d00b1a4064050f86724825831440ee704a2058fb0f0a03201634824a35585bee1c52a032017658d8c12980eba0776079f81e880f580f5e04e740cf82eb304450f4405e502f3100f40f48862d1a190cd199e54100181f0840e03ba81e780f4207aa03d6900f41a1e07a343074104843bb544a0320273c81f885100251103edee14197980c8c46a5ca81e420b5607a5458fb5fda07110390139e0d0f20752144081da403d03b4018386f76d74a1f9c19a81fbe07dea073266a00f28b12c0fbd403d201f879682a5900f47df50190815640ce206a2152c1d9c078203e801f980fd007b94272816341a1f03421a1e2e251e0f300fc3ca4c876020c16360364100111ee8d0f02881031108160433021a01db80ee10206139e40bd42a581e080fa007e603f44093820030190815c3c1e42a6015340a9c078103f203f38080c040902ec817700c1cf86e1f3e07d807db40a684d7902810ec40f9f03e8407a82880128876a6b40a4e2924bc86bbc100111eec09a42068120c0f0501ea811a854b076701f980fd00d0f2047b0190139e058d02513af1a032101883cad0229177c076e80f50400447bb019480d6407c4205810cc08680eb744e7816346fa29e7c5e1f9c52a03c81e501a1ef07a139e04a202c68100180c8406c42a6015340a9c04060204817640bb8c50a80c9010e0bc0077003cc2343c0a20060e76a70473807f0f0f03d33c35a029a2ef8177e076e03c581eb00fcc07fe05d782ed8807ec04003f621630139ceb86809e8771078f01eba01f50129094c075d03bb01e89d72d01090a960ece03c101e84139e058d1e1f3675832ac03f8c4e3ae6858fbc0983072e5487e7bae58567c03a834eab885fa4410010a668fff068781834803484a604a70253c0eb8075e077701e780f4207a607a701ea10f5407ad03d710089094a079042c73f8fa00e81e410a2005ac02c62fe784e7016307f1cf12a0a66865e47ff8f0f07fee8634031a818d8199c077003b901e381e3e0f5e03f401fe80ff8c00403cc21294139e058e7f19051002d6097e10dc886e646e7a1a301a3c06910345834bc0d40058e782d065e47ff8ff750cd0076e076f81e2c0f1a07ac03f303fbc0ffc0baf05db019800cc40ff65ff083cbd0a2005ac04e7b2e88299a1294139e058e7f133fce1fe88ff507fb0876b7fab0fff1fe581db4139cda761ffe07d61fe58faf87ff81e207f961e2a0b58058e1fbdbafa8299afe4d7f8684a5075b81dcc0f2409cf7f373fb843b281e000f4007d203ee81e4d0b623fb91fcc87d584e73c3784e70fecc1d6e077303c93f9a9fd70fead08a2075a077fbf9a821883ad80ec8da767f30330c1fd321e080fa0fe6a7f3e8f3f03ec816300b6235d25d4ba5e89fcd21dd8653e3f8a6afd058e786d058c786d05aa66610771078f03edc0b1810f864a3078403b401f4c139ed9d60b58be060b523a954bdd3f801cb58cae82d4bc3b85df02efc0fd8bac943068d30d0b5205ac1d4a8f2f82d4816b04bd4ba970f3105ac62553c400ed1349c4bf13f4b03c82273c0a203f5e18d20c87d0de80df606ff81c000e540732039b01ce01cfc3dda42d581e95155e040158cda17247e863f1244278fd1842fc14cd0a921099594621c190de806f0039901ce01cec2fea4356a347c1b9c2ce202c901e950b5632650cb3053342528c69153f41a75396034fa0830fc920b92cb3a54fced4e08028419020821584109e084e1f92a2abc0b80319b423e214cd0bac8cbe42e48620174d21490499d0c84c665c05f0057f22c3d123e0cff02332f8490cda8a7f664705c97e1905d6465f271f10b8012a40ac4accb80b4205d558d5217c41cec867502f421bc00cda8bff1ef41b1c82eb2fc316336958942b0017c4a4841649969c10010a668fff02a5815300a9a054e054f01d981d9e078103c181e880fa207e103f1a1f941f9e04060204817640bb83e76424f015240a82054302a302a3c094a04a40251842652de007944383238391c1e87084384a1bc00de406f4037b037bc1bee0dfe038a81ca41cec0e8e037f038bc0e6006f3038d839f80e28072d03aa8f9e1159e0b5f02c68fa840ae62c3003d82555c7d660fbf42d58c458629e0cbe4c3a82bfc61de87b8433c817240ac0066d42e822c390b0c8cee04df292382eb2faac64f885c902b002b790b0c855977930401465f217240ac00b0e42e821619109c05c10d69844c82c80b3881f7e85ab0c3a86ae0629e07b84262a13110958096f1d7b21a300d5006e8025f213e4684404ed0319a18c90c36062402702263d135cb619421f034b91a5e8698446701a341a3c0d1f04f7035b80dcc06be1b4c87c183ef216b1e44414cd7c3607de4cd40f2210b5805a902d501e511f7ebe3e1f338c6c45c90ac32758d053342890144c0f9087c14cffa12e00ad486c1436121b0d0d8a9d42434601a341a3c0691035081aa01abc0db603740353c0d620d6e06c781bb81a5e06bd036f01ab83138098e02282227d0c66b4aa18a08c1bc0c54b7c15f71053342a101510151c054808072b8910ea2875243a9a66a533fe86f0037901bd00d8286c34ea1225bc0e020e2f071f81bcc0e363a280346034780c4804ec0350834bc744e189c1456af82444fc14cd159e3de142d48f8200f28be1345473cec8aabbe0c823e217491cec86f0038301c2da1546c6054fc35e26c49044109c705ab025103efd7bdc07b8458f8163408f8bde2480721d490ea88755437901bd81bde0730039681c2474d4057302e48158024028b0e42e1335982c68b0c061a830015845230f8c7ec14cd197c8a5e029881a04780e62020ae8c6620a66bdc942a4015140b1a314f02ba3c3d9e800f14d09443d2a5e932bf9d5fd485890356a347c1a7e0dce0477a1965119e064a02e498809e85212887b84875a077701e0c65ecce960800bd2d42a5815300a9c05e203b3010240bb205dc1e442f5e87b363daf4c3a8163435701af5560d04c4832f219a90dd086e9437521bb10d18068d068f01a440dc806a9035c81ad40d480659432d270ac30ea04be35e33d875ecb819690b1a56420dc886e646e72373d0d180d1e068f81a440d4206bd035681a807ada0a7e4477a27dc262423dd0cbc866a437421bb10d180691034e81b900d48065a4477a5654a04c19e416be3d694326014a40cb286e446e7a89390d180691035081a8011ee94624477a1230a04c19790f90bd491ead26c85382c98751e99819650cb48cf704ef813c414fc931708f1047c4299a197930ea07b8429682c7c58d43d33032ca192819ee05c90d7f862010a94b2b454c3047c480721d490ea68755437901bd01bde0e6f039901c2430ea3d33032ca192816be0b1f02e48c951240298805b2c85928372237390d180d1f035401ab55ec4f49065b03d26197b0d7496b903c4f363d07a342c72fe785af8f4847896d74a080088f74205010cc0868080e02408ce3030ea08ef4226a1a591a5e868c068f01a700d5006ac0373013110cb284fd0c3b84be9e80a12980eba0eef03d101e45789e35d242db07a49e7fa1635be8c14cd78963c7342a581e0c0bb205dc03ca2f2210b6c3cc103e0af32d79ac065a5e7501f210a243cba50152f2cc807414a4449c851b028d068b80f70bce148072f2cd7124f37954fc8b1f36313cda02e482c7c29e0d8920ac00b1f0c46015d1b39c14cd18fc0fbf5e5ca14480f909b320326014a40cb2bc85449d065e5e58a14d80a72189c512701a910cb48691031e311e8299a144c797485420344080a97892a9fa6288b952796a2e54599c216258d8c40396c6687534a042a7e8299af2610a38063c032d21b910dca868c034681ad01adc3c7f03e4270ac0a240470027a2116008f2870143780377c0ea22a7e0807319e832f219a90dd086e9437621a300d1a06910355035dc0dc806e30352019650cb4bc870c9d19a8542f3c844294319484ef9023847ba243d0a360a7e427e04c4832f21b910dca86e6434601a341a3c06a1037401bb80d7a189c6f7d3c69597b0f13c789c853343ba214480a26077d594f0ef78200a11f178a68456045703bb80ee8bc4f03c2a16d808f287014381a1bc00de80751039e04038163e332f0787216359cfcf12c6ba4bc4c198721639a5fcd74916becc3a16bed74a0b1abf9e143e6b420a668cbe46efa1bcd0de006f4039281d4c201c6a0a0c1adf4625e41a5a6fb864de3138c4761e1ef0d60f08858e1d4b816a83c341639d4bc4bf9928c23dd0cbc8fff05b702dbc0b7005ba03b501db00f120f4f07d701f800fc407f443fb03fb80ff007f903318ed480fd4858d782f060e050fbb5382002408d0988895e02572a6c83073c1484e781289a09c14cd16be09ce1e050d749093c04a507972343c0a20d1c6143ef022601214ce1a1ef0160802884f08e53b9c1b3a2520036302a7e07972128859783bc65de40efe40b563f7e080285c00557817551cec86f003830397c0b9205601dae21a300d163bd303d9aef8c1eeeac914ce8a17a40822332029213bda436f236fd58208d1e034881ab00d323235113f047c4319218cd0c48061b0587aebe18d3410010802996e199f020790c66883f030d810410830c69a17fe17a20b563a6a1fbf047c5408ad3440b92056007bba16ac1fbebbae4807248050ea4875443aaa17080de406f606f781cc00e5a070902b98122508962c3a0802847c4299ac2d50ba8844b0225039d91cee8410437801bc808320418038301c28091285c2694f053342a48150c151e04a5084ca3cb90e0c8e0e4707a1c210e1286f0037901bd00dec0def038a81ca41cec07560398039f80e5a0755165e052000bac85ab07efaedcc67ca85e902f42158859c405731a68817241eee862b0b0d05d642fc02eb80bd0ac9102ac83ddd76c2281142b9817240ac00b0e42c3215b9137c05f302f804d5865f217000ba085ca1d7c866d834b01aa80db8089f4228213110c64b23545fbb26d9b3a35d28299a2b3c75f80f2e42528273c0b1c05b11d4b83f7d183c05501d868ec991b1c8d8f434601a340d1606a106db01ba01a5c06ab036101b740ad4bb2e421c811410a7c0a7703192d34038aa0bf60c550400440f242145d98855e055f018740c5418c208009030164607c180bc6bb12434601a2c5d98081e4cd4a12f00d8486c54cb221a340d22050d06a781ab97a1c1b040db8056a45fb04bb99fa410010da88dae434601a440d2c06aa0360836380d20056a4f830207908440425044fa29dc262411cc6f7a060d656b06456d1b044b043f0489834b01b70113e86324220b2219d7787149a1f41b510dac8dae4346034780d220696035181a41803c1839a1f41634139c060e6ab119ac11ef0c1e02002ea2d0db886dd436f236fd0d18068d068f01a440d1606a103540353c0d5806990c4e07dd9113eafee0210813150a1612fa4bcc0d0f0306a41582002ead90a98054d03c081f901f9c07b8460f0287c335299644360a1b0d3a8484d934873aae5d54a1e200f16078e1d4b818343468d74a1ffe0ff603fe01e28323a1ef275403a9a5bef21fe8183c35d25b3ca14f814eedeee0cbc85de030b030b80f7a8c1e32430fff07fb01ff1bef4ea55183cdf46751c8515077f03cf81f5c07da03ee37de9bf20ea10750cea2a644c197a183c35d246878287dbddc30781a1ee8960a66b8601d0d21a140a8405440547040390ea2875243a9a1bc00de406f4038081d000e880e3f037981c6c1cfc0c1e1d140287c09d83a2774cf05c002e482c78900c1979744a3a5c42ef0333c0cd0078b05d782ed80f8cba070f9b065e5d2ba1998199c078e72d90400447bae92508a40453022a01210090a080f024003bd90ef8b65116f9379782002100511ee85d6432f218b4745a328d45b7816e00b74066303e221f29653a326f563981ab50d5c86324319a347c0d22061b030e837380d8a39cf67cb08f7432f21458145c0a2f6e350465713f04701c53b47d820021979129c077503cf01e980f5407ad0204017747328408e183c05740299a19797344850902898144873783a0542ef0333c0cd0078b05d782ed80f8c87cd46878da1c6d02c9be0cbcb9ff4333033380f1c0d0f72d90400447bae7c508a40453022a01210090a080f024003bd90ef899c90687b7988200210050bac862d1ce08ca350f8887ca46878d3446684b29d07bba1aa90d5a86ae56398172471b2868c068f81a440c648633437a01b501b9c06c5030d818741cfc074203a28178d0bf01eed05fb017a10c240caf4cd4a18e8153e055205f7a20790834083f6fcd08f7432f21458145c0a2f6f87040044a70253c0952077503cf01e980f5407ad17f521e6d0f388d0f035521aad0d58868c0346834780d4206e806b701bb80d7a1a791be09aa38200219797130b98044a701dd40f3c07a603d501eb4081005dd0811a343c0d5486ac435721a301a3c06910350835fc0dd00d2f036f01b14313806324319a1141187c05790335274942b54197972e685de030b030b8199e066803c582ebc176c063046878287dbe6c197972d28666066701e381a1e0a1f12fc21b9170c6d27208008401447ba14cd726e8452022a01210090a040404078343c143e32851ca003bd908ca05201c4fa1bd00e1a07591573aaea90b9237ff4237048790a6204794427016140d0887025bf3219280de4041a0657a1c740c7413e26ca2377d4f768dcec195e8632431e01b7127a2b45e0802847c4299a32f971aa8d0f050f8d3441eee85c902740e2980f88b8d9437a01c0c0e2238e81c880dff1109e04701bf321f2908340418194e8489458e604894319a1c190e12861b0378037bc0e2a07550d6109ae82002100508f885334298018b071dc047944678213c08e037e643e5210440830329d19a12489458e6081e4355212250c6689760346038390c3a0693176601bc8084c8e2f03ac0110549a4100508f884620232012256fe4df9a0802853342370297c715a844b023ca18b0243c846403872df990dec0428038c04e383868aea96ffe844b243d0a1f047ba14cd0cbcb558428b028b8145e0d0f1a6883dbd09d038a603e02dc601f1e8470029681724717637ff5bfe21bd00ca4071b03901514865f2e2b50cd606520e552e2cc08f2844b359d04014232016746fcca14a42141b109890ab0180de81a3e03818df9908c811e60a66846502900e27d0de80e4e0d48abaa8200a1c0c08f2884f02380df9908344032525e386c1c398197971108635031b019980f1c0f6e46878287c68ac8caf429b014e51274287c0800b87606878d561080807785651063590c402de81bbea14e40c6684c4549221b710974b16611ee865e42dc3861820022538095007994687864310a726b5e0cbc8bbf030b030b8199e066803c581ed5643618c20d1806a131390d0f6d8905334345014500802847c4299a1759197cb82815d521bd00de60703039b01ce01d3c2c8a42e48e0e00cda85c103210174925548e76473ba17c80de006f2173d21c180e160eae0231011903ea824914244adf9914feae960802847c43a8a1d550de00def073b01c240ba485c20244a11b8663e846402ce8d2f9bf3432f90cd60c9f02e5014cd703886f4038681d6467eeb7ff4298aa048200a11f10a6685d6439c03a785914b31d4f50a196d17fe060102cf016700b5085d242370213c1cec8e775bf321bc00de40418038306c710e140489453f8495823e2383c0e78df0a08f88cbe5bf8012250e0c87094378037bc1cec075534db0429042737ec82e1011880ba49c6d08f30e0e438421bc80dec07300396a5378200acaa0218418500f1807ab03ec83fb81ffcdf4e6ab0990e436a21b591b5c868c068f01a440d2c06a3034833a0860f35588220889f847ba24380edc07705ca506dc46dfada040d1806910262213150d1606a1034cb6de8687b71d8c4285d2832f214d80a5232a60cd505ac1e5d1a790cd50400447badcc508a40453022a01210090a078b03c70203c0900078442c7067246f5207735712379f95df2b9010d3a8d3e4346034780d2806d4037401b79b06c14cd08e6376b42890144c0ef88ef65b288de106f2689770cabb77e82f1ada04231e06d4436aa13110d18068d025c01b040db8069502b5218cd111edc7a5c8e377e02f1a1b510d1806dc659f1eed5261065e42f1ada040da886d64262a1a301a3c0d4e035b01b700dd40633568ba33780ce40c3f0e1a04b3823e214cd0bac8cbe4316819545ca885aa02a001e19483c1f121514a79b90b920701438121c0d57ae86f0037901bd00cd607060385839b81d5e06f8038c81cf00ba485c20244a48ad08dc044102258160c393085a6551a8113909d2846402cd817a110dc04b4107d0bf7026221aa90d58868c068f01b500dd006de17170633847ba19796d2c370b428b028b8145e07d807db01f4d0f24ae241b8e816380caa0533572a2d3446a56a4be0af2113a0a668512028983e3d0f80b29d19a12b1cc0d54868c035c016380c64b70d1b40a18f993cc7bb417ee27fa0cbcb6f7431a818d80ccc07ee42c6032bd0dc886e646e721a301a3c0d1f034581a841a5e06ad02622db78262c19796d36b6dd430b030bc199e0baf05db062596d0206dc436ea1b791b7e868c0346834780d2206a103540353c1b1e06990262a1631b46462717f7419796d3a86630797216300a66865512f62d8cc6d84b64f1b4e0da3c1eee87b342740b9510a24051303e521f116684ac73035524bc8e2ac1ecd5944b70a080085335408ad3441eee84e8172a214480a2607ca43e22cd09653a06aa435621ab958e6068c068f01a440c668632435c036d81a5e06c503152193417ec097702b5215e40aa404504227220790a6ccc5e0b18d56265284e160fd407ec6743065e55d4a7cb8d4fcd9e80b5807ea03f601f4d9d0c1af56c0e1afa0c40333e0c6706213c31325d420024c11105c041315ef068b434601aa80db804c44c4b31cd835521ab10d180d1e036a01b78312c178e0b581fba1efc90c108bf8422494ec1635aac42739b36c100555ceb0b5437a011280e546fba0cbcb6504667819a00f161896436e21b791b7e868c068f01a440d1606a1035601a64313804c44262a16357f74170973acd89536302ae7437a01ca81cfc057469730bae57390b1f6c93068b434821a300d2206dc06d71c559b1523c3c0ff0058d1b1f83f7d363005ab07972b891b1246c606bf604015573a1bd00e5431991a6883ddd0ac030b54c41327a8299a2a38201c875143a9a1d550de006f406f7af1e8299ad84564408a8e1afe86c600bac85c902ea239d90e7886f0037a01cc41cdc073e039534bd82622131512de04ac0271a26b90882086e089d360b43b9a16ac6bfa1e1a68461190111f360143c9216ac6bfa1f520d180d1e068f81a2c0d5806985feb33a143cc216ac0fe69b181af1240390ea2875243aa21d550de006f2037b037bc0e520730039681c240802847c42e481580633212014c41015cc0b840410458721124244c10050bacaae7437a01ca81cfc327c58cc817240ac02c07585aa62080c000410421518808299ad5c90d0a0a8e080721d4d0de806f302c6b5c49ad3077382002cb34103cb39d6709065e5adba18d40c6c0666066701e38195c86e4434601a84139e189c69390400447bad69508a40453022a011540908048503bb01e080f162b8644e78d6980ee6b57e695904a2679b08f7432f2d64d16de05b802dd03d3c0fc407f603318273c67c8b597553f3596900103cb90a2004a268e3065e5abfa1858185c066803d601f9818bc86dc434601a2c0d4209cf0c4e0d30c0fd8b5800797aa9f900141441a14c2739abec287d73a4d5611e7e07d01abb01e490944051068e52002553f01f4d143ed4aa68d4b4a402c68d5a46ac88776079f83d3c0f58d5960f0407d003f101f98139ed5620cbcb5435aaea333c0cd009cf1a61a29084e70cad448be14800c488b9a86a9c853e0c5fa1ba10dd8868c034881a580d48c01e0cbcb43e4c4e21a850d48ac26034601a440db806ec38e90620133f09ce1a8aad48c143e08f75a9da1210090acc5a6a6eb32503f52c64953f4343c6a4c328d4299ad4a80fa6aa7e4379aa4bd0de834d119e5213a07b7cb270688a2de1198234ef8299a14480a26d3b60cbc861606170333c0cd0078b031821b711b7e868c034881a2c0d42069967410533432f279b90a12054502890144c69f2861606170333c0cd0078b05d781f350c6086dc436ea1b791b7e868c0346834780d2206a106a781ab00d32918a1a1e0400447bad35c69da845202298115008aa048456b105e34f768659832f2ca350cc80f8f43e02ca7469a2326f435521ab10d5a868c068f0347c0da80db6036f037380c649c55032ca7bb4315419790cd20f0f03e521f1168f08946667a063343192187421fa86d45985a1a30087206960355044dc227435dd66761af60cbc8616061701e2cee34343ce71c10a573dc164864a8b27c43001e9b82eb2ccb8665e8e76437801cb01cbe0573193e215800b921e9b45ff858683c10a9f83c2419790a3404ad694d0523092b0a7e4cd019b7832f218d40c6c0666066701e38139e0a1f692f06e4437321a301a3c068b66b7348202c68d2410a7c0536029c8893832c4d1fc080084c542622d220103c84211a42889f82002104c08a08d2f468f01b9832c41a2d0d1806e40cb106aa59ae86ac8200a1041205488de021405058372237390d180d1f034581ab5937cd071a054ceec0cb29eed19f2ac9b40c3a34290c67340642c48273c080088f75a2f2114808a60484024281e2c0f1cae060cbcb4551a25a1998199c07984251028799d9ccd60c5dc19790c2c0c2e0797a18c1094406dc434601a2c143cd0a668628a77029e0d01c687c8b1f6823068b434821a300d2206c1036e036b9188c19795cd43434434601a580db830074319a1a91584c69d20d4206e866dd0b1f0f49342e079702c7d9e041288680e0b1f1a08b410824e8489836f236fd1a3c0691069f01a65a09cc94c319423dd0dbc9580068f0243d1a7cb0f21aee86bd435f21a301a3c0d1f0345834f80d3008ef59ec047897f487d399b5a1a300d1606a10374062fd9b7423dd0cbc8a2e33f50b1f67c908f7432f2cd4c67c633d445b7816e00b740f0f03fb01fe00cc60f2e44e7812899f8c383c0e780753655705e35766217f8a324343c0a20058d19dd819690cb29eed19f2a17b8289a04c54c74102f965e05e3999287ea847ba19790a2c0a2e03bf01e49139e04a206878144064c829fa08008450444fa1048bd94cf2d0f04078b03c701dcd139e0a1e662d051019c60476850fb3bf872701cf0255a85d4423e214cd197cb00c4967a1a0cd5d4cb543cb4cead0f3089cf025133b38372237391b9e868c068f81a440d1606ad64b7058d19b5a1a300d1606a119af8c01d3298bffa674c8f2f44e78ccd41a1e625a139ece860b1a2e7d18a7863f59d041635946c6271803c343c650ac95e080086d4436b236b9658a868c068f01a440d2c069d035181a4011de881e447ba11a066e6243e0d3a86a04e1401a300d220dcf032d27084da94ce010d409c280348b2d6847ba11e111de845b02340243d0d42868c0372051b00cb285e342fd13678200223dd091604590bd9044d832f2c01d5c5863f6080088f7434b01a7408a0889f423c223bd091604120210024b88c441a751a7c868c068f01a841a5ec01e089612260db88dbf434601a440d32c6d60eec0f3f07a781eb01ebc079144e781288143c058d17350c8c03392c01e0de8072a03a2818450d541311098a897604bba44296512d4b836e21b790d180d1e0345b2909573a1bd00de6aea20db886de4346034780d16cb4a664acc36386e32fa08f8875143aaa1bc01bde0e76038481751654017560ed4058c5efb05c302e9a7168c564213c208414cd0a2811e60bac85ca064f816950cb886013d4304200a030400447ba114808a60454022a81e301e3cad620b621e5a65aa858c5ca50400436a236b90d180691035501a40980c10010dc88dce597e81a301a3e32bf103d06e446e721a301a3e06d403568cb502f1ccbcc0d2093e8326d068b434821a300d2206dc0372036b80cb2865a4d92817a89e34343c54e61896436e21b750dbc868c0346834780d1606e20370834f80dcc06594c48065a9729216303b44373c9854163178e412f0262415802d341a841a7c06ac651d058a58db0560161d045d0a310cb140cb4863d063b8178d389851420da886d64346034780d3a06a3289d06d4035681b10080098920262a13110bc6882e02ff056b82c62fe2823e214cd119e049a0477a15291a7c8519098b0a7e823e232f90b606d7e082090250df508f7431e01470187c067445bf1fae82e110a382c607848d99326f8345a1a410d1806910355036b8098a84c442581c7d836e21b790d180d1e036a01ab0c9ec4da97ff4c969928c11f1197c8e0f039e0426516ec0b770ba1065e437221b990d180d1e036a01ba00dbc2e570c650401555405d68225041099368c9bd0d5486ab434601a340da80d6e02f1a12c0279c131112ec93120d168690434601a440d5406dc06d70663c262c192992a435dd0d7a868c068f01a2c1a7c06ac5ffd189c12312c1883502ffe897d047e0638e68fe0cb48c77031ea14682e4a81a836a01ba0e414343c143e19c919180627008a0889f59068c9090db886de4346034780d1606ac646b06324319ab73c33363235435521ab50d180d1f036a036d81b9c2e2a0bc704004811a7db508260421103d06a14351a1a910d180d1e034881aa80db806d603763225830b196f8c5f818c90c6699ba334f062409c7202a3cdd0753080731308351ac8508fc41b711b7e868c034881a840d32189c636b131838a50e5f439821bc00de40e7603a91ad182002c798339231c802282227d63e4044602220c6fc326e31f94313072090bc6999b036f220791a3c06ac312504004319275740dbc881e468f0104ca5c41ba10dd286ea434601a341a3c0d4e035501aa40d1c06d60c9bafff98eca62fd0dd086ea437621a301a3c0691034b01a380d48045058e6089f96f901141113eb1d30c9b8b28967cc1b591b5c8d1e034881a8c0d20c73212ee666e080088f7421d010e0cecc227d11ee908902218c6fc326e19430aaca421c487c100111ee86d646d7234780d2206a303480243d210e207a08a0889f421d010e0ceec10010a98054d02a701018081205dc62e70afe58d321cb930de403a0baa928115fd06f34a7821bd01c1e075315b692ad8299a1e510a2479be155e05600add0aaf36c7311d5887014240c1cc62a204689df14fd047c4379a53c10de805cd07078c2313f24122615fe08f7432f2c35061c230ef5872a30f810ec06334c7e8243d0dba8dbe444fa1261885411f154fc86f34a7821bd00b9805cd61170533432f2c5496284853e029c81288313887944350a1a910d1806910360836380db806ed03760c54d54fc8ddf4379ac4600de006f403d8239d80ea604e803dc2c4180c1c4a2233521f7a0c1c314c425131428350a6bf90d186bd60f28b1424c4e21a850d1806c102b501f7954fc8b1f60210574623b08f7432f24e14088c31284487a28f819bc0c3f02458bed009888a7e4262a12f909f404f409670e0f039e01d4c5ba04ab60c1a1e6f5c9105100306aa17832f23078335286c14ea121a30189e6b62197c873c03a99a6d8376066a987fa16a416bec4420c649e6a0c670620043b8af782df031dc622498a5165d0c3e02df057a83ef218357f14188010ee04504a580af783468347c1b1e06be60170cbe4337030f85f8806744336a16f54574287c60ce0794585701f790c1c0d0f16180c35015fe0b1f18708c3bd187c18fd185b089f832f219a9611406e84374a1a300d1a06dc06db818a83194197908a0a2a54b900696847ba19796196090f443b0114158200d2e431921a340cfa0d8f18382c2e8350a1a910d18069106a701aa80db806e403763059832f214b0616c089f4697234bd0d3086994346834781a3e069106a781ab00dcc06be06df8131514fc8632582804b38220815800b9205d4473b21bc00e580e5f38d908f7460f066a50d8286c24361a1b153a84868c0346834780d220694035081aa01b6c06e806a78363c1a5e06bd036f01ab8317e089f42282640860020aff1837821d8111e862a424c2fb78c618cbe8707ac8d847ba197960028696469721a610d32868c03468347c0d220d5e03740363c0d7c0dbf0335218a00a560631453f24ddc387a84450487a21d8091c2bda0cbc8cbf061f015e90c62867303152136853f4c13d0d4286a4434601a440d2c0d4e035501b700dc806ec0228262fc10ee065e4307013150c6686324259a30f80cd49ae6433d3030832f22bfc605e86964697234bd0d308699434601a341a3c0d1f034881ba01a9e06ac037301af81b7e18bf03070b0c031fa84c54319230f80966866a433e819e814fc89df195f08f74299a1979113e84505800821dc10ec07b843d82243d09d00498180981f7933fe8c1e02b521b053a84868c0354036d80dd004be4315262fc197eb15e163e1e6f553f21bcd29e086f402e60b0ec967c15e90ce629fa094a196b55bd0400447ba227d08a08439043b19d9847ba4224cd64bff0262c13115fe613160800845054a48a46c5830841305d704b382622bfb8262c100111de847842118105440f410015fd61a44103d2ea808012c150801079e07cfaf7d820022538129e1b2944e72f7e82002bec50a98054d02f101e041f3e07e00203010240bb205dc02b6a1b050d8486c34362a1a300d1a0d1e034881a840d5006e806a7834bc0dbc06ae0c5f827397e141979187c788a0cbc98834ea121880187c066a433e8410c31380450443b0bed00988ac57097d050b0286812f97a1c10015efa894e04a781dd40f3c07a602ee8273c5f3204c3435521ab10d5c868c068f01a440d420d2f036f01b14313804504e5d8633847ba1a180a7c18bf437421ba50dd8868c034681a440d2c06c1036e036dc0d480450444fa15b510ec05790487a18c1088c10890c550d0f04e70130d143e6ae211ee865e578e22dbc0b7005ba0787823fc09042f60429e014f45ebc0400564e0178d5d4e86c1436121b150d18068d034881a2c1b1e06ae0262213150978b2aa139c2f5d42a8947297928bcbd14ee050d179ba13240800af424360a1b090d8686c557a081a300d1a0d1e034881a501a9e0d2f035701141113e84390447a10840966130e39e4bc8e0d8286c34346034780d1606a1036a034bc0dbc109520e107b3525621880087806334c41a1b710d18bb32139c2c9c02f1aba9d0d8686c5468f01a440dbc06ae55ab2ca00e922e6f82b62bb310d1806dc0e5f0633838081c2573e42738080088f75789a1210101e2f14429e2e7495b09e588200219795d7a2b6117400bb985cd42e6002b6a15b10aa005521766220790d180abe0212010880d3406a5036e0178d0c668632436aa1b59187c0579057781a341a3c2ea0435301a8c0cf8067d1738a23dd14ee0a6f024c8243d123c8a1e028688be8200223dd0cbc8a2e028c019905d92056d42b6215485d98868c036e018cd0c649cf445fb01b551b5c868d034881acc1b6e06900315250c440f410010d1606d45cef06c14361a1b150d180d1e034881b500dbc06ae02f1a18c917ee7db608008686029e014f85d282c9c02f1aba9d0d8286c34362a1a301a3c06910345834bc0d5c04c44262a12f0103c841308a1040042b6a15b10aa40abe02ff0667c40f410010cbc866a573501ba10dd4868c068f01b040dac056d573c056c85d7018740aa2040055b0a15b50a7c06c14361a1a301a3c068b06db034bc0dbc0450444fa18c108721f11103d2e6f4360a7164361c18754f5c16d1711417242d3417040c8416820aa405e3455f081e8238848986878b7845bb27aaa0ada85515cd1040042b6a15b10aa205525cab1d6a461f2e6696ec8b2702f1c19790d1c998d4eaea34780c4a772e0cbc86c14361a75090d180d1e036a01ba00dbc0633430eae2d82af2e53948faa6082ae90348200223dd0814040b021a010d4090c040304070273970fca47d52ec1ae10d72868c034681b700daa06e9395712ec434b234bd0d3298fd4346034780d220d7f036a01ba00d860dbf0319272085c5c8bae02f59136832f2b7a42f1c30f8583e19aa0cbc8bae02f5018a90cf432be3cde3ade0a668a8e40552c2211ed068c037418bf96fb214f00a16050d1706a2eb8254286964697a63f50d180d1e02f6018700d5006ac0261a70f425f41979254286964697234bd0d3298fd434601a341a3c0691036a01ba01a9e06ac06df8178d0c64862505fb819a909868c3f09672df34c5fab69037444a850d2c8d2f434ca1a301a3c0691036a01ab01b7e66fa0c4a5c7a0d5486ac4346034780da806de168a85e396ee018cd28ea86de45ef14b982f5817b0280a15b65bac8bf605fb92be8319275080dbc856c468f017f896ecadb42ea4197917ee062502fd013110d5486ad43460347c0dd00dce033523378657cb3445b662dbc43b183b780ee2b6c25b0e2db616a6218d00fb80ffe5b1f0efe03c603c796c541dac0f1007fa5a990400447bab63d08660436024301dc011fc2da2168a8178d0da8868c034b12a187ff81b710dba86de434601a341a3c06d4036901ab00d8605e34262217f80ad4a39242a80b2110a3c2dfe1ffe2d8716c50b5600ff8b5321ffe078a5687ad498200a11f10a66865e422881158115c08af077f83c7c5a96063343192b454187e14680ccd8178d0ef486d4436b21a301a3c06aa06bb81a8c0dd404c44262ab5400cd4896f0256813380efa867d077ba14440a5a0a7e4282a127826d40e3e43ba21bc00e0211e65a1e2d4916a6218800c6686de468f01b992fc41001098884c544bb192b8c5da1b71598c4bce080088f7432f2114c08a8048403c70203c5a5886d4436aa1b593268068c0346834780d5406dc035481ae40dd404c44319a18c95a2a0c3f025f241250cf4aef20a66ac9102f1ab4550db886de4346034781abc06e8035602638098884c544bb812b40ef88ef642888b45d0a3ca4922092867957e9065e4319a18c9187e0bf7031298e78200223dd0a66849e02528b3e908a4045303c701dcd08e8869d469f234fd0d180d1e068f81b500dbc06ad156a85e38cb72cf482f1ab3180c668632461face08200262ed0db886de46dfab3180d180d1e034881a2c0da806ac034c820790bc684c443cc21084976417000b92174211ee865e42f1a189417ee04c4435521ab10d180d1e037401af40cd4851605170a7e847ba197916de05ba03b503c3c0ff00663165e0178d31768400436e21b790d180d1e034581ab0098884c5425e192b820021b510daa8dae434601a340d2206aa06c701b700d940db7034801311098a863245fb8b2a4594a207a080084210212812e4d9d41001105c041315ed061e04af12d482ae89a310ad898840d930400436a236b90d180691035501b040d2004c442b627d8cca5c43f40bc68632425d1eea961d84898310021dc2be417591cfc0e9e032e219750ca041c6080088f74205810cc086a076e03b803af90c4004d0435821ac50d18068d036a01b74321c18ce0db886de4346034780da806ac523706334319230f90d9c14cd58c4054a423e214cd197c8525024a1874865f21c951c9e86f006f781d440e7a066d42e285d58346035784c7423dd0cbc856a4360a1b090d8686c54ea121a300d1a0d1e0348819e80d4206b806bb034bc0d7a06ae0487a6270113e8a7e4262a24b8147e89de5779046911df1abc197d065e435521ab10d180d1e035c01b7835ce27fa09d007b0443b81881152c23dd14fc8d77435f21a301a3e06a1034c19ac8350ab0350d1806dc207d047c4e3d01188244c1a65330686910312836fc319412f90d181aa2080084c44d2204be84a70253c26141001129e04a835b70dbf434881a6422841a850d46868c068f01b700dac7212163e7a6e0a668cbe4385a1c310de006f20392839d80ea4054a496105d28200223dd0a6c052c0487a10cc0868227a080088f7432f21030081a04520229811500eec040404078af9519ee067a067b294695e8018c92086062502f1a1b510daa868c034681aa80d5206b915de012f8262432f940041f121514a19b50e0685c13cb706dc436ea1b790d18068d068f01ae00da80d4f06c781b841a7c06ac03730178d57782bbd03b9a128823a4aeece9dc14a44ffc1df1574c0ef64299a11c05752078655d521bd00e3607200276013110974096f03bca14b4282c785c65f431f8657c1c0c0e54abca09dcae92109c1276195e864042ca81650098a84b34310021dc2bf412c05716063e15ada13d50d180d6e435401ba00d1a104943728a4e40d5606dd0d94a410c25f441150a3806dd4d3d8ae14279427395c2417b827a4adfc56f22b663dd30b1f15be078490150adac1a1e7ba60ee6ab7855bb214f1551411d514ee23ba0d3a8d3e469fa1a301a3c0d1f036a01b780d888c4608f8aa77197d2b6942c4ab6786878ad88143ead620ee68a1e047724c4c81f4ad8122fc1544a3bc40f90dbc8d1e0361815442b6c1ad80db8192709eb2add03c32ac2c56342ae7437a01bcc0e06072a0687814cd565aab3902f1a1b510dac868c068f01a740dc806ea159d2144c0a240ef643be219650cb4863c032610498f5207738299aacd10a260ef642581b3b83b9a70590bdc065a46e7a1a440d4023ba56400773447721a751a7e86a043460347c0d2206d403568373c2866178e55e4078442c607aa9289a1d5a28eb0533424f012940ee6aaa20e2821a750d40868c034885bad0da80dcf02f1a17b832d414cd560a849e02528aa88385071420a668d0f1573a1bd00de6070303950abd538502af903be21448f34c25dc0c9a1e68497106599574aabb80f08aa7e047b211e908c4a5120b181ab8026222fdc0bfc77360ee69c2811dd047c465f2383c0e7807530956a17510b8205c254eb2a7e556d2a8215460aaa51a1e2ac655672ab250b18ab52333813120cbca1464d5c032fc09889a4c333905e3436a21a300d822ac703c226c6153f41630eb2479b90a6685130f74a3bd918fc065a437221b950d18068d036a035b80d9a05e3511804f4823e2679c336c2a79447b211e90de80e0f039e04ab50ba88491024d84899550077382b8a15c10ac4056302f422ad8208414f8550062fe11dc869d434f234f91a7e868c0346834781a3e06d4037401b340dbc06ad02f1a62fc09888bf7062fa708c319414cd093c04a50e2821a750d1806d403740178d317e70a20aac0d0f54f706e84a1c1c508200a10b810bc10420c7a2a740cb50e7e074f2a6a82e20170c255c122625c8624e0cbc8ccf033401db80f1618964c71136a840f212f02f1c175954c41f41432ea15c10ae2860505f705e88ca285d690d484898f378a9750b1279ba1a1e2a02423e2a960394a12260a668cbe4e3d21bd00df8070d039101cf00ea607590967a833c524e8a7f120f07c4808dc05cb1514a12750ba48701438121c110b8206f0037901bd80cda8e6e03a081d18545005264232aa3182eb219440d0886040b51058502248160c0880068442d3219440b367422207810060bac862d0e4c2161408920583023206c710b4c865102ce0166c0bd09d0849838134c0c242fbe0800865e42a6015341f3e07e003f201f790ad29d424360a1b0d0d88868c068f0347c0dd006de06e71aad83422161490f4197952ae29f6431a818d80fdc87f352f5032b91b9c8d1f03621d6482002287c53da894e04a781e780f4c07aa12f71ad084e70a62d4f5430f90a3480083cdc84004200a11f1531886f0038081c540e4a0739073b023d908f484580237011c011be04894707a1bd00de6041042318106c083a29c942a602a780fbc8fbf43e0a16a910f4a6814bcc25ec14daa16a80ed207c3458f0a4e1197c99fb02e481749526c0cee04d701ec90a3406200e2f292483e121f250fd28c7e0299a32f9163c05c9149c21749526c066e067701529135c0a4e03d8a98a10a3406200259245990ef078200f8487e943f6089450dc886e5437321a300d1a0d1e036581b340dbc05910319218cd43841e6d3899298408f9047c52f40a5c95302047a4380a1bc00e0c070b14b404898200a11f108dc08df0244a1c191c1e86f0037a01c040de608f642082116008c68796080292cf4d8c01bd00e0608f6423d2116011be101943cb05d642370172c08f4a0d94380a1bc00e620e6e03a5816480b4c860502c1814cd093a921e52530400447ba1030081a0484024281e2c0f1c080f03c221e190b540a1f04e71e2182002131112ec65c20c64946344df0401423e2119038f404104244a10ac0e0c8ade437802cf8e27c1930657c32f9171c63b60e720e76525105d64271a1a110c0c130212ee79a211ee865e428b014601ebe8d0f5249052e0ca929250ba5210542e0a11a8fa88cbe843ba3958200a8d5109aa841c10ff047c4244012281a1ea45a498884c4425e013150960178e08f88533465f2a2a514fe049002908148c0a4a049210d9023d90e0287024381a1c110de006f2037a01bd81bbe0710071701cc41cdc073e03a881be00e78072b0336a19e4518e8acf04e78163451da28111475a3ffc51d43ebe1ffe1a9e0ff928e9458fa12f87ff83fd80f1407a803f181ed10f8aa8d202870a36044a29dcc437322eb81a3c2146436f18af87ff82e780ac005ad5467a164c2c9419791b3c98b40da1040142eb216950b4c8651046f817a14e6a10421ffe1a9e07fb01ff00eda078a03d403ebc0fc607f403da21fad09cc058c07ff82e7825fa07bc431606c7109c484e0432881948089413020b98174a0f7087c8425c09144cffc8eb54b5a04014299a3ffc483c200213e22237c08e01aa902a52293851160ff603fe01db40f1407a807d781f8c0fe807cc42860a2340820a8190f8925bb84e70163543eca20908c008f64381a1bd00e782812065f29e75407c32f94bbc26d14336a171536ac32f91ffe0460047b21c050e048704437801bc80dec07230398839b80e140735075701cac50bc07bc4299219e40d0206831407a2b3c50c005ad42c98164940d4367947681b420a668cbe47ff814c00cdaa85303f5a9df40b54049542e307f087ff8a140509e1fc24e609dda0a668cbe47ff82938503284110230023d90e028702437801bc80e3407230398839b80e140716038e81648503e07bc4298019b50cdc0fff141601ed10c400633436e21a300d4219dd0c4e2814865f23ffc087a0495467708d6c135c87c54256031f84c508556030ea605865f226bc0a6486810341815802d2c32f94bbc26dc0336a9ca9368c188010ee9f9e163e6a42495888770f67047c4299a32f94fb8866b02980977908c008f64380a1c090e0686f0037901bd00e2407160747813204fcca1454fb5216240b7a049302e10171046a825e812f3097a84bd8279c4272892604bdc25f00d1a01e1032361ec631fa227a1ffe0ff603fe01db40f1407a807d781f8c0fe827780fd70cbe47ff819b54da28460047b21c090e0686f2037a01c280e78245a07fb01ff00eda078a03d403ebc0fc607f403f5a9dd80b541fc20a668cbe423d21c050e048703438221bc00de406f4037b0377c0df20712071701c8c0e620e6e03a581be00e140716039a83ab81c9c073c039581529149c279a53cf09249197c866b034187da9169c85c20b250cbe4340a49287bb216a83dd410050bac8cbe47ff83fd80ff8076d03c501ea01f5e07e303fa09dc00fd685aa03f8211884ef886810336a1718092aa68f02f42194c0c0a053253be89c0820841045398c14cd1ffe2776429801ef109ca4c02197c866d5368a171808222731092b0acf13a889db04bbc9b46197c8fff0208811800ac00b4f42d4216490d06059302ad019b50b5a8ade42e3036790da08589024aa1a301a3c086e0350834bc139e19dd0c4e089e865f21a040cdaa72a4208811804e60059213988125519dc05600200a17590b4ca73502f42194c0c0006030303014c915be8570420f01610135c098f09c305d6455b020f90be62b7e139e935e0bac85c61347815680bd085624da5040142eb29bf008f48701438121c110de006f2037b0377c0df207230398839b80e9607350395810410ac6270c02d32164908c405c61347817a10ca606061211853282eb29c080a6486530282017a1085a8584056f217c82b8414cd0bac852d0225019510c0c10b60802847c42eb23ffc11be047002d2010410f988ddf4378a7c480a1806f0037901fc10e020728039481d200e9808f6432a2116008c2049102f2018000f8a8adf463f0986c2ae410050eac8eae437801bc81bbe0702205b0401446f8168d22ec180056fc1005197ca648023d21c050e048703438221bc00de406f4037b0377c0df2071a071f01c8c1cdc074303a881c280e3a0735075701cf00e5607460208219b50cdc26ae122d03ffc0ff807e34d590fff122d0ff687ff89aa548b41ea21ffe26a6522d0faf8299a17591ffe268a122d01db40f1407f403f5a16a80fe0846202e309a3c0bd08ace04e781630392299fb1346a1ef10a5a13b6262a06450b410c8e13df062602ae8580847ba17590cbc8fff05678158c4ac485a842c9811880b8c05ad424aa36791b3e86d04368a21b80d18068d068f01a440da806e806c781b781b9e266545b7816e80fe89c7252fa816240bd0857c42fc102b832f23ffc0cd4a65e132aa14300b921f320a668fff0296817240f7884e507ff81ef10b1a410e0bac8fff0299217240f98864c0225032bd085a863a04bf016810ab217a20802847c465f23ffc11be0470020827cf81bbe9f120336a1bc00cdc0701073b023d908c204910c6b83fd80ff807a807d781f8c0fe807f043e621f150b54050c063f098703f5c19794bf60caf437221b990d180d1e0374097910dbc066a433e063284e7260a82eb23ffc153e131502f4219200bf018df496f8186c0f6884ad028d086dc09ec85e3497906b682c6898090c3a04b002ab018cd3ad694910dbb25fb0657a1b910d18056012f222e3d2c6419790c981f500cd5065e431a818d8657c1759262a0adf42f8817c0e2743efd0b541f7a0f4a85aa0f470fdf42d507ea83f9a16a83f741f510b541f4e0fd885aa0fe3065e436a01ba00bc6866a4312a26f865f21a0408028533465f2973408f487014381a1bc00de80ddf0737039380820854a4341946d8200a11f11ffe08df02082377d3e2406f012dca1c041cec05a2047b212440ba407f042d5015803f5c1fc10b541fae08028533465f295890de007010392811e90a9488df034189630208410050a6685d6465f23ffc49820ff603fe01db40f1407a807d781f8c0fe809ce127f094d4483c23ee12c2a19ac193e065c432da17c40bd0a0ce0300815290d06258c02082237cf3341bc50dea9f12037901bd81cde073331b105d651f3a94e80cb8865b42f8817a108f885d6465f23ffc48bc865c5235819d40c860602030082ffc0f8a850d12b121bc00e020e1e038a823d908f4a55b04b70247c08e023de04d708edc3e6410051bbe07310737010410b2408df169f0401423e214cd11ec847a448f8237c08e0041046efa1bc50de686f5437801bc80de806f6070f01c540e4a0e2f0392039bc0e26073304b7015290b2409ae029921695131e058409c305d64328094d82f4415cc2c441905206c100508f8853342488124c11ec8701438121c0d0e0a86f0037901bd01bde0ddf038d01cc41cdc073e03a881c580e3a0e4e03a8010410a94883f02eb232f91ffe08df1282819b50cec0cee121388ebc0cba85e843e2a8ed80be6050d03f5a26b80b1807b4431024cb82eb232f90d0206830faf219710c0216a20a6685d6465f2104408c008f64380a1c090e068705437801bc80de80def0398839b80e7c0751037c01c281c9c075002a52935c092aa4db433b019b50d0206830faf219710c0205a542ce059282eb2197548bc24cc0bd10fff0437010f40f68858d0310018cd31fa06dc434606774227417ccc60410010c669d6a036f220791a3c04ae29710400440f2257c262c10050a66a48f440f8118011ec87014381a1c150de006f406f781bf40e580e5f03a8839380e78075002a52929d249c23dd0cbc8b6f02dd08e483d9c14cd0bac8cbe43358900d193c06830341014c03ed4865c42e2018040ae6044c0b110400447ba10cc086c23921d7d0cbe522d066d83208472c33c411f10a668cbe51f9a904c48da866b1201a3278419c212c42a52118414bc0530047b21c050e048703437801bc80de80712038d0387c0e2c071d074787da9099004ed02498171046a865864840a46a487f064247cf0cbe5231a40a90de807530336a1714c774913d22c462703eec897632ff0b1f0f0912a60bad041042e9247f06efc1714c6bc15590dbc10050ca008df1096210410b8a18e11bbf050b02868f7f865f2118411ec8701438121bc00de4071a03a881c7409da066d432189ef8200212c012be40d208028533465f211e90e028703437801bd01bbe06f9039181d441c9c073c0208219b50a9485c502e9215980b08042d4c57025f8299419404844865b4321059282b31a83832802b385a7c17590bd0873e473f239fd0de006f406f781c041c1e0dee3eaf0bbe0d3587ec82eb21790480623e743208171447dc11cb033c2637c0eac8eae437801bc80e0c07023eaf047c4299a32f90cd620f0434081a000a948e4e4727a1bd01bde0703039e823d90922174a0a66a1360d0e01529428a84f60802874d43a821bc01bde0ddf0382902d8200a32f90cda875143a9a1bc00de807010379902d8200a17591ffe058c03f5a8f3d0eac8eae437801bc81bbe074e020828ed8477a17a2080285d651e1817a1183e23bd02082377d3e9286f0030281ca42b841840476c9315074fa15c50dec1cae0ac80c1f02b821cad0dec0704205919f60f6906410308065d8346034780da806e8036f110784f7a62f4276c14cd448e08f64380a1c090e0686f0037901bd00e24071a039f01d440e140716038e81cd41d1e0eae072701cf00a948a4e050fa38f8310018cd300813420c4006335151857c820028e1d129c094f03cf01e980f5407ad35a10fff11a703fd80ff8078a07d781f8c0fe809ce02c6832f91ffe226a03e2a8d940cda866e10a322eb8289a1dcc51b428d6c0b8c067603de21fc109f0863d030e812b0e1741255361c886e45a3053347ff819e414bc05300ee621f310f78864d025e9a058299a32f90a60052d0336a13b40cec27be0bac8cbe43168135909a88cee3425214542c4827380800a34242a6015340a9c0f9f03f001f901f9c8ae20cbca330431a81998199c077003c7071950cb4861b037221b990d180d1e0350834bc0c40229e1edd08f74299a1979197ca3101177a2dbc0b740f0f03fb0635d0b8a05c202e2019b51fbe8530026408afc0f6686200319a1b750dbc868d068f0363c0dcc057a432ca155907546498319c23dd0cbc8516028c01f6045fc04954fb528a040cb4863a1147819e10f8084f842560134835ae3d7e0a668cbe42e2817100cda8a5e029808a041f1e84c8032d219650c9a22bf0e358f5f9149014cd197ca2da42e2819b50cf20530034087731175c1ee91075085193c1006594d7aa1b993964068c068f2274824aa7da910dc066e10a322eb8289a1dcc4d8721a300d8c0400447ba3ffc0c3a06335152a1b75086c05724346872c81b1e06d2032d215f90c7a2dfe08f885d64316817140926229a4d0904d4865f28ab50b8a05c20336a3efd0cf21c60430d8188045341ec2092a9f6a443708a950c360678431d08a8832d418cd15ee946e0dbb0dce468f81b100ad2555e45340495443706270228411f10a668cbe42e28124c0cda84d6429804c883c587820163e1fb20bac863a063f018f80cf087d4430d816810c669315036e217a10d1805f825ff06e44373237390d180d1e068f81b500dbc06c4058f818cd0c649cf40fa7219f436a01ba00dbc111f1d7f065e436a01ba01bbc13df0bc70fff07fb01ff00f140faf03f181fd0139e2251437221b990d180d1e036a01b780c668632430e814cd197c8fff10a3243f40cdc12ba0f79065a432ca18f907541b910dcc868c068f01a840d7a189c14fd047c47ff8116008c0046102488118844500ff603fe01ea01f5e07e303fa01f150fe0850e063f019690dcc8d1e036f016351164147027b28aee02bb059a91152273881f4273834e4851a0800a1fe1100a14384410221b10fd21530153c0fbf463f0196925c816660cbc86350637031bc0fe6865a4372a1b990d1a0d1e06b701b340dbc04f442cca16610a7005750577863383f8a31f80cb486e6468f01b78139e625a1f1c07c603e0a1fa82002253809521a990f4b21bf0f3722c7c43de8a76028701f001dec07c403e121d80ee54875443bc21e504e7885193dd220ea03370782043027daa11ee865e428b028bc0fa887c0463f1c30847ba197916de05b907efa1f1118fc065a49720598847ba1979175c21cc45b7816e41fbe87ea42a994448200223dd139e144d10e1287110908080f3c431e08498907d483e1218f80c3a512e0802853342c4884d83438054a42082851481642f7d09ec86d9468f8d6f8e85065e823e214cd09200523047b2263d0e0286f00e2505600ae10cbe438321c250de00def073b01d540ba885d542e612c2865f28615163e2180437a039380e78075310c9819b50cdc0a1f428d047c4299a19e40b9805d2424a017080a9487e9452f07e510a182146461f1c60823e285d809128e0f437a02c7c42f4065950a321b99187c67be0a18050e0fca2407c3e1414cd092c0b1f058f085a10cdc21464286014383f2887c25085214b80a444b060a66a105453f868c411ee865e465f21d4c0eb2214a4336a16f4173e06790342218900c6486dc436ea1a300d1a06a1036301ba01b1e090f42b9019a910ec0c3e0af90cbe439e01d4c255c174a3a767aaa197c87014381a41e10de006f4034181d44d5dc11f111ec849102eaa39d90de007063eaf047c47272393d0de80def038181cf4e39c11f1092004943423047c508fa1bd03ed4849102e1023d90e0487054379037bc0e92075038b7070303a503a7811eca0b90cb7047c4299a84410de80703023d212680936054a4d1985d2823e214cd1c9c073c02a5212702e941bcc0e06047a4d38811b47bfc11f10a6692b8107a21bd00e061c7a023d212680a9487264727a1bc81bde073a039e82e382e9414cd197c8e4e03a99b01823e27a853ebc06f4047b21244fb541759197c8fff032507c003ea0205c45e702f3c0c32061a033603b781fdc0ff7505c07e3c3e7411f108f48701437801c180e620e6e0244a16480b962d3a0b80724a0802847c4392a1c991c9c86f0037901bd01bbe070603a481c0c1d3c08f6423d2196d3ec0041042360122508c204620c9305b10299a82103c1007ed504fa29fc08f885334238011e90e028703437801bd00e0c071a071f01cf0141c84ec4290812250b960b1f0ba9047c4299a77510bf405fd031921b7108e0068c023d21a840d6407014381a1bc00de80706072701529149c052e0296812250f7c848a026f21114853414cd0cbc854202a2077510bf405fd0325818c90cd486de42380347808f486ac037301c050e0486f0037901c681c7c0716038e8283909d8a05f03db230fc143e1c60032d21fc90c740465027c212b02614135509580a1f0985053347ff87f950a8405440ff80811116dc0f4f03fa240490ea2875343aaa1bc00de80def0fc781c040e1207ca42d8823d9405211ea08f88cbe501ca2ddc0b781fc50fc781f2d08e0047a4f320b4e8200a17591ffe202c4255012ac0f52900e43a927e3c0de4079d471f85068ffc080a14004403a3ff211f21ffe1f8f03e627751080285d6432f232f90bf0064b0335211c00cdc047a4380a1c090de006f206ef81c681c7c0731073701cf80ea2071d0507214210bd0866d4276233f8169c85a842c9210b0191e0465318f075143a9a1d550de006f406f781c040de607093eaf1f5520551dd442fd017f03a8405b107ff816c80ad81fae0bac8cbe47ff818e40ffa9f8f07cf216c408e0047a4c4c8a0e82eb232f91ffe1fd3431c01fe40ffa9fd50fc783e7908e0047a4380a1bc01cdc05c9169d05b60f040fde8fe1a7f3d1ffe05b10fe905b107ff877510bf405fc0ea1016c816bc07eb4ead87f087ff816c43fac11f1197c8fff0fdaa2dd816ee07f542e921cf10de80703023d27e3c08e01f2e080285d64fd4a12a809561fac0fc7879d8487a14a0810c11c008f49899141f0fff0fcf81fd03ba885fa02fe818c90dbc8d1e03561f6d832f27e380bc686d4436aa1a300d1a06dc0371818c90cf47e420f9287ca3c1105c5058f92ad832721430f93417e80bf805fd031921b710dba86de46dfa1a300d1a0d1e034881a841a9e06ac036181a643ef088f74487078203cde1da23ed8189c0200213110a1a04504261a227d082619dd421d04b3850f84c48f37215b0a40414cd197c8e4e039e01d4c0a9492b90ba5040042b6a20b8262c119008c619260bac87014382a1bc01bde073e03a81e9e847b27d5023d411b4f97c100508f888df3e630cef171d06e8437521a301a3c06dc036b0697c319417591bbe8dee4378037bc0e9a0e7f0ca2865c874f07a85183e19720802847c43a8a1d4d0eaa86f0037a037bc0e0206f30384823d908f48410423701180244c23dd0a381021463f827d80a5004f4422f090f847ba19790c9a05e34f5521b511b5c8b6f02dc81da80cc2068c034881aa80d9806e0037201a400cb49f053ddd1f0f08f904440221862a86efa1bcd0de006f403808383c11ec847a42311a7a821c8af682002408d12be082e020a941d8299a14240a2405130f768178d0da88dae434601a440d5406900f5521da80f8887ca4f772257c811c6538200417e80bfa0632496f06de8200223dd0a668fff02290114c08a8048503bb01e200f14878c078f01010101e1e5803c222d7c3d6a85090f68214480ef89eaa43269eb78299a1dcd3d6e9ebb42fd017f40c6486dc436f21a301a3c06b8069f01b983cb404fe03be214441dec9d3b431e065a82f1a1b510d18069d11dd1e3f0a2506598f54a40390eaa8def038487ab9163e79860ee685100f55270a0f52478ec32f47a440c6486de468f034f8f51c1288e28479bc3cfc1dce0bac8e7e074f017a10cb885f10cb705d642b00172415bc857042ea217c81cec85e84378073e8312079bc0ee68b1f0f408178d0bf005c902b0079ec0ba88e76437801cb01cbe05730b0d06d4434601a7409440a1e38a104a2113d05d642e4815800ba88e76439e21bc00de8073e0395017a10ab02b7a163e05c93cc5065e4338833782cc4313cb8f423b83b9c14090a6a14020b50847a473721bc0380c6cd008f885c90c4ba237c08dc1a90091312af0ba50535029b1c508f14277c40cbc85e3436a21b590d180d1e036081b700dc006e40375018c93b9c850e0f22832b90cf45c7a0cbc8cde033521901189e118f3ab7065e428486ae03c721dcc465f9d3a832f274ed35e80c3f066f019690dca86e64346834781a9e0d6e036f013d00c6484b305fb84c28319a1b710d1806d402f1a287cf08c337c2bd419793c221dcc465f874e9289a1e14032d217a8a3ac170433c41cf00ea61d260cdb06e446e7272c8eed42eb83a768c3e0319a1b791a3c06e6032ca17f0c41c100111ee9dca4219810d0086c076e04070343c3bde8bae0ef8818cd0dba86de4346834781b1e06e6050f819793a7692a20cb50a1f061f1d3b8eea818cd0db886de4346034781afe06c9036a01b0c0dcc05e3450f81979289a1dcc432ca15a50cf40cf602c10abf83460347c1afe06c4055f8569830e8178d0da8868c036e018c9143e1af538991d420ad91d2e3a6f06ea0cd5065e4edba1858185c0630436e21b791b7e868c068f01a440d4206c3034c810010ada989c0d2ba10502284343c3af29d5a0ecb0763c3b5005e3436a21a300db806e00372018c93aa48a1f35eb065e4ed0075080c64856c436ea1b790bf875220cbc8bf602fd018940ad8866a4362233781a3e0dce195d06e8437521a301a3c06c1036e01b58c93419793b08056c4360a1b113a84868c068f81b501b9c1d6f0bc704004eb18178d0da8868c036e01b900c649d7a4eaa865e850f9c4c8319a1b710dbc868c068f01a840da806c30c4e073b4d2bc18940bf4066a463b8cae831e8bdf8345a1a390d180d1e036e06674319c15402b6c2fd8157c1d420eae820790aa815b60d169d4c0d1d05500ad3061c02f5817a80ada9d153a850cbf0d7aa1430e91419790cd49c4c433d014380c8032ba0d180d1e036e01ba8e9e41a341a3c06e10373032b9385a742e0d8286c34346034780dd006de0c5f863289e81c6682f1a713035ac1b520cbc866a4d7aa1a300da81b5202f1a196925e041160dd086ea4346034780db806e4036b04e44319c1704c6bc313c55fc178d25e41b060cbc9d1802f1a1b550dac868d068f01b8c0dd4064e3a19061c02f5052dc657419790d8286c443460347c0dd00dce0335219e865744d6c6574337832041898189e73d60802853342eb223d90e0287024381a1bc00de406f406ef81cf80df007210727010410bd0854a4983883e8e4f066a82b6a648c2b6410010ada9ced420a0639036a410010ada856c481c010500bc6845045fb01a65290218ca39749cde434601a843138736a0d8206dc0d7a840e0e33419790da81ccb02b6a1b0d0d888d1e068f81b781b9c0632432ca19690cf405fa36a504004a26810500bc684504697a1a651a3c06910361836fc0ad88bf60c6506960360811410af215b60cbc9a5e0d2b819690c668632466f017a8e2641b910dcc868c068f01b500dd006de0e410632823e212200b960b4e4e4987388200a1c191c1e86f0037a01c040de640f20dd086ea4346034780db806d625ab0401423d212750e028449221306f4358305cd0ba5040142eb218b4082085e842760184c390e053244bf8a0f84bf010b5137e303a0bc686250c65065e4627818980cd490450bc709770bc705c0055b8b3f8200a1bcc0e06047a447b211b081cc69c8335440b847b411f1123e0493047b21755255e1c0e0ae62c3a0c401ad54319a17b825e61b72389818ca0cbc8635031b019611a1e512a1a1e1a4c0c67063344c72505836e4192432dc442875741a301a3c06d4036f018cd0c64861d333d060a060785e38de00773873b05d58299a1494d88c19793884066a437421ba90d180d1e037201b5834be19660cbc8625033d0178d385819660cbc86b20374019a90c50052b09bb05d542ea217049684100111ee8452022a04f4832d269f027a4628c32f4143832cc4b8c36a423dd0cbc8a2f09d706a049ba21a440bf40dcf0cb30aee02bb0b2f832f21a751a7c86a04346034780d2206d4036f0373c3650196608009b394de2a1d980f0207e40204817700944065e4df686c85139c1beb431e06fbc37e29bf7033521ba10dd286ea434601a341a3c06b6035481ad4097c9015422d168a832f214ac19ee04be432ca4b8c354429f9369a1af609e05bae31041042139c1bea0dad065a847ba197909701bc60de386d680cb284fc027e86f440cd486e84374a1a300d1a069d035d035dc0db80db7023b229f909180a3f43101b91832f233780ce00a7e46bba1af90d180d1f06db036f8dc8c1930dadc6cc8811c6eec0cb48dce468f81ab4dde4100111ee84520229847684e710238200223dd0a66865e44e706de508a40453022a01e2c370c0ef6428881df1097009770dc6011d90a6c1b8f434601b700dc80659432606e640cd48cde0d92a6bd518be86d54346836dcd8141ba50dd4868d068f036dc0dac05e342f50317d360418ce0d701b52432609ff834ea1a810d1806910da92373cd87c19790c781b4b0279214e408ec869d435021a300d2206d403740373cd9ac6d88369e1b650db406da836e499a726d504004db7a108cb7346db10d1806aa204706a80c3404be82fe84ba032cc14cd0ec285110ec1063c0da1902382b00ade84bb86d3c09446d720ba885d542e599508dab819651b9c8d1f03569023827e8193036a4868c034e88ef832f21b500dd06c5a312c86de468f01ab0811c19790d6c8d6e434601a340da806e803729b35832f21aa90d5a868c068f81b500dd00dce366b063e34fd05810c551ad044e70130925a4625a362a19aa0ba891fc0e0d065e435521ab50d180d1f0374037380cb49b190cb309ce0985067a032584e4062fc197919bc0c760d2f8c5f8299a1f210a221f060b5c0b5f0fd30cbe43a883abcd69418f0d4fc683d0b9653c22632178e0cb48659431f0192c2f1c171433c41bd0d82c193032cc19790db806e4032d219650c74067a033c2186c62fc1c6c0e4004ec0a0d058a0c55066d4298854a8d76847c832f21a850d48868c034881b700dc806ec09de86328d60065e832f219c80ce0512e11ee95950487a66aca5bc1c951c9e86f006f781c180e7a61ca0cf418ca11ee865e434b035dc0db8089f4228229f90c648498033e927f832f21ac80dd069da0dd019aa0c406b5628c618ca0c669804133d062c0cdb06840cdb18ba197d09ce02c69ab98299a32f90e028703437801bd00e1607510727012750a9485ce0292066d822598aa836e01b900c668cde0cb507530c5312ad824a054a8261219790d5486ac4356a1a301a3c0d1f037401b781b9c06324319a19690cb2867a26b70725472721bc00de80ddf03819a95832f21ae00dd009fe4326066a823e214cd197c8494029298ed822c011840f36850e34ff0401423d223d908c06a020a60152a08028cbe42d88683c08208460047b268450e02907842e281bc00b946312089410b60a9485220cdb08df08210c7e032d213d50dca868d1add046e0913050e031e01470279c19a90c50468a0d2206ec2e3d0c3e0c670401423d223d908d840660cda85c10ba5065e4667819a00edc078b0c4b21fc50dbc9a57468f015500d8615b60bf4178e080086e44373237390d180d1e068f9a3c820021b710dbc8dbf4346034780d22068b035081b0c0d3268e20cbc86dc436f21a301a3c06e8037304bbc3354108444fc1a301a3c06a106978627044fc11b0089012760d1606a1069781b10103c989c02b62108844fc16a8c8041cf51bde393e0de807030237047a847ba19790dc886e64346034780d420d5e035901ba00d7a189c0487a1318204204450335218a026ec11f11bbe86f3437801bd00e020e760707823d932c017560bec188e11ec92da255b047c465f21bcd29e086f402e50383c0ea612ad4c530489832ca1b910d1806b4035c013a84ff410010a98054d0cb207de830692fd847ba19790a2c0d0f14fd08770310067b9095c196e4262a14f8969c4b44319c100133b00450429f018cd0db899d50dbd07014381a1c150de006f406f781cf80ea2073c03a8194a8200223dd0d1606a10c81881e820021a591a5e868c068f01a2c0d58653a0800868b036a02079326e0443098224b9444fc1a591a5e86994346034780d2206d4037401ab01b7e18bf0c9b8131531fa86324262217b017ee178e0a5219aa0e52872a4395a1bc00de806f6039f01d440e780e9f3295127908a10469029404fe860f056a82c707de8350a1a8d0d180d1e035501b58326e1316187e267a28c81a2e0c4c178e0dd462fe17ee18ca0d16868e434821a301a3c0691035501b700dd40dae0262a62fc0bc685ec0c67068b434721a410d180d1e034881b700dd40dae0c5f92d5834b263f50d18061d25ff0400432f22ef80c2c0c2e031821b710dbc8dbf4346034780d22068b035601a642136207a185c18c2095c04380c7584c582eb237b932be8def03080307c1cfe17a2183c058e095e856a825b09ee8248848986efa1bcd29e086f0037a01d340ea618b9255b06b8435ca1a300d1a06aa036a864dc262412250b94629a103c8976098912e50d590425103d05d642da817550ba898b9460f818402f441a850d46868c068f01aa80d1c04c44200212e8221605e34c49081e830498c88348836b82f1c19790da886d64346034780db806ea082186070945c12b840f419790c2c0c2e0c6305ea0c67056d42b6218c90bd60bf60bc711f808fd818c128fa439a25fa98f7321d08f7432f247e0121e9089434b21a6531fa868c0348830fc0dd00dbf2511060b030405e3820022538095007994310021dc08a0899f4c748d2e8221090f843b8128822841e180ed212fd1eed0696434ca1a300d2206e806df98c5836a21b591b5c868c068f01a440d2c06a3034810e6839e18d78336a17282e941ab125ca11420d1a1ac628dc1aae0988866a49e886aa834601a582284518c350c1bc01cec635e197c8ddf4379a1bc00de8075603a9969382c905a582e485d28310021dc08a08696434ca1a300d2206d40374036fc317e06314319a17e40c18178e082084b509f118bf0c6707510cdb07530336a1cf0c38417c841f419790d0c43fa0cb6850313df06200c6712dc0ba90cbe432ea19710cec06800cdb068c068f01ba00dbc066a461f863384bf81598216c19180c4219e208f88e0f038684b58244c1714336c1b391a3c1b2217be8daf436c21a300d1a06e8036e933c847ba1284127e243e0e0286f01c7d107808f5065e430b030b862fc18f42ccc12c4262c2c7c3e9c100111de84784a1c9876823e21bcd29e086f402e68383c255a85c20913068c0d8312d90c6705b302ad0ade85af815800b508e6e4737a1bc00de40e7603a910728326846b8a1b081e8251186e82eaa47f4336c17510b9612260b9817520de01d46080098684202810200bb405dd2ea5065e4c1f8612830aa1839461701860175e0bb6062fa5ec50db886de4346034781a7c08ef423c21164bc2c100111ee8434021a81db80806080e0aab05d49189c12f127e90400447ba19790c2c1839421a010d40806080e0aab04fe8ba9410010a9804060204817640bb859fa080093760477a11e1303084590aab05ec5189c13e8040f2108c084804200a24a192c30369824434601ac8304013720cbc86e4032d23378acac19791abc06e80263230fc3354317d0dbc8d1e26090400432f25f3d2fe018030b45050b80cd4977e463b05a0d082404150bc5035780da804c6487e8134518be90370d630400447ba5070282a13d909e305090121e94fc0263211a4103c84ca020b0530428d005e3462fa518c36a4197928f817e443390133026ee8d5e434601ae80dc80a3f4278065a847ba19792d1417c8434601a841abc06b2036a03778121e84c642f1a43f40a54092e0497830fc09bc866a42fe867e8bd3a5f082d1417c8434605e150c385ec20cbc8d770372029f90cb4852b26b70400432f219c82f60868c037001b900cb484f002f50190128d0045d0bd8a4fa027e88420103d17732ccb08f7432f21a840dd017854487a19a9175c092e273f0400447ba5e45282a090f4234024b808d2138b0bcba1a300d161785440f22eb8082c534e0cbc86e409ee819650cb48670296f065e4b45050b80cd4977e463b05e150d180d7709ee829f90a5451e611ee86a1035901b50121e90fd029513c7832d21b910dca86e6434601a341a3c06a1037701af427fe29fa0800865e4204010242ec2861606170198818be86dc436f21a301a3c06e2069f01b9811de94390cb3040042f1a4dd80da886d54477a1a300d1a04230235010800dc806b303718405ca00c10012e14854c0ba405995129e04a803d505b392daa5cca080088f7432f210280868043503b7023f80bc6937609cf81b510dac84784346034780d3406e40375019690cd485962ccf0400432f25995129c094f025401ea82d9c96db429585c752e44065a466f019a927a256560cbc86e4434601ba0187c19aa25a8865e4b870518808f0865a434ea1a790d18068d0374035f80cd48c7702c60aae822d81630155c943e1afd0400447ba59f9081c094e04a7812a00eb807aa0b67211f42daa16db42958293c28f4065e434e01b180dd0066a4b77819691b9e8691035014378b728533832f2337819be16ea0a208478847ba122c297416dd18bf144111df071c438ea1bc00de4070603a881c982132501a0c52057229650a7e435ea34780dcc065a42c69587847ba19790a68048c051f011e12d541a7611ee96c0032d21b911b9e868c034881a840d6406a00487a23bd0a54092e136d08f7432f25ac008f0869d469f21a301a3c06a1035901ba00d7a090f4295026dd281629fa0cbc96830b49214d009e016a6434601ac80dd0133b136f08f7432f21a740d7406dc0477a28fd2d2a066a4374a1bb10d1a0691035981a90136c892e121f062803100c5f833c066d832f25a280cd4852b0314029f9136e93861aef08f7437421bb10d18069106bb81a90b07c197918ee0670031e0585845fc100111ee865e4b332102c0868043503b7023f80bc6937609cf81b510dac84784346034780d3406e40375019690cd48c77031e08bf8b2e010010cbc881e4345a4d2d0d180616061701b7062fc100111ee865e42a702a780fc815be4b12a58ec2b2a868c0374019a90a561641053f212300a36051d023c21a791a7e868d068f8353c0d5a04b3098b06bc435ea1a341a3c06e1069f1593832f23378147c0cdf0b17223dd0916057d46c7a1a340d5606bc036e9626823c234f91a7e8d1e068f81af40dbc06ad0a038a7e847ba19792c1a8c770338018f02c2c08bf023c21a751a7c868c068f01a840d7a583e11ee869a434da1a300d1a06a1035e0243d0a5429fa11ee865e4b00019a90dd086ec434601a440d3a06e40352023bd2b2e19660a5606280af6811e10d3c8d3e469fa1a341a3c0d1f06bb01af40dbc06ad053f2317d098a862004ef8a3f8af121a300d5406ba06bb81b7014fc8c5f4278028fd099c131611ee86a106af01ac8121e95d20a172317d277686de44970347809ba86ac026321328262c23dd2b900a7e435ea34781a7c06ac0477a24b8224a137611ee84f009bb81375125c08ef434f21a341aec0620147f08f7432f219690dc886e543732373d28c4868c0346834780d22069c0350835780d6406e8034d81b340d7a06de0350023bd2b34090f4295024b814fc959e0335218a026f0317e0cbc8673028e02cb845fc23dd08fa048c293f090f423494b7834e81b8008f0845b022d0640832f2337c19bc0633436ea1a341b1e15ea155e05c0293d065e4abba56000c669043066f05308ab0423dd0dbc8dbf468f01a441a7c0699023c2122c228423dd2adc9043436e236fd0d180691035081a64869423dd0cbc9560434601a840dd0090f4335214a821128670034c229f91a3e1afa0cbc8696036e0422408a08633466f127f8200247ec40f42c7c3ef42eb8175e05d802ec8176828b814f909ad04d2c11de84784a89854cd080088f74407011a829f8848c0a9c019690dc886e5437321a300d1a0d1e037401bb80d7a4d4e18ec05ea0a4d050b8296e1966080088f7440f210cc08680435021b023f8273e1523431f018f4271e88bf437421a3034d419790cb486e44372a1a300d1a06e8034d8363c0cd4861c0a4a215f50b7c04b0117f04ec141d065e42f6817ac289a865a437221b950dcc868c0346834780dd0069b037701af40dbc1353062fa18a00cd4855602ba851a445fc1001101c046828f308f7432f22dbc0b7205ba03b5023fc0cc6145329d50ddf4379a1bc00de80e7603a990728a22052b9088614e2469f234781a5e058d113f08ef423c211a829b008bf431f019690b1a06e54a37102f834d21a6d0d18068d037114028200223dd0cbc935a0477a11e108b204150a3ca24b808d214c142f50187028f8065a49cf93d389e8866a8a52a31d8293406594a5ba18a018be86de468f01ab0262c19790cd4864e4374a1a34371c15f5287c363e1b1e868d1a5d0400440f21a2d0d18069a034e81b9008f0939b0cb50400432d252511b9e8415034894738a000a7e82d0250f10e689035213306e4437321a301a3c06e8036f139d832d22f7d0dca868d0db105d6455781700240205d0473b21cf10de006f4073701cf80e5405a842f4218002b741a446dfc3ffc0fe88b1f0fd513051b7f05ea030f141983461434847ba4e0c487c16300c3a056d496c06338350047882c6015b5205e86c243468d8f82b285a8834d01b902738196a0a3819d20cbc8628087ea492833541a30a22c1a3036e41b911b9e868c034881a840d40513a080088f742060114808a60484024281e2c0f1c4f820bda0bde0974065a89b384dd026d411e20bda05eb032d24bc0319c196517fc86e4434606da835504c4831e8196925c82cba1a7e8d1f035684c5834681aac262c4ab50b4086f40e6d046a0c9d068c0d3b046b11df045d022e0640835504c5832d217b8262c100108440425136d052b03140317d0db88dbe43460347c0d4206be09b50a7e832f235791abe868c068f81b700dd64cf2165e19020cbc8670028f01969098c86e443460d5e832f21a850d48868c034881b700dc806ec062fa19690c5006700cd50469121f06f40de7115818bf100e0a9506c5434881ab8262c1b940c9c1966149e11ae11ee852a029a0243d091a19d2189c13f4437221a300d6404ba09b9065e432ca19690bfa064b026e21ac90d66868c034684f750dd24d6e0cbc868b434721a301a3c06e409eea1ba89af44dd8477419a90c9619fa0db806e4062fa17e832cc197927a00c5f42fd018940cb2866a437221a30374419790db886de4346034780dd006e603352192c32cc24b826ec19790d16868e4346034780db806e403750317d0cb2867a0cd5065e49d5a1a300d4206e809b5019a911de8d3e4350234780d2206de06e78317d0cf419660cbc869d036e01b9011de8c5f432ca4da90cf406a4433521a44376414ac0c504e6a267c197a0c7a063e117f04dd435921acd0d18068d036e01b900daa0c5f432d217a82f1c19790bd40c760335214ac0c500c5f426ea1b710d181aca0c52058b0c65065e4350a1a8d0d48868c068f01a440db806e4036b01bb09a0413750998131a26b48c4e032f21a751a7c86a04346034780d2206e8036f0373c9afc23dd0940093e121f065e4350a1a910d180691036e01b900dd80c5f432ca19690c960cde0cd5069d4979a1a812650869102f50373c32d423dd0cbc848c0246829f90a56066a463b12bf832f21a2d0d1c86904346034780d2206dc037201ba81b5c065a42f1a17a818ec0c5f4314066a823e214cd197c872e472f21bc00de40706038581d441cee109908070174d0b8805c30244a4624336c19790d3a8d3e435021a301a3c0691036a01ba00dbc0dcf02f1a317d0cb48628063b066a868f06d6869f2347835ec17590bea4c2225da1b7a0b54056d4360a1b110d180d1f036a037380bc6863d0cb50bee0cf104b5025a052683488699820021a380d58110b103d058e25fb06d40bc70c1e08688437821cc8696434ca1a300d2206d40374036fc8c84178d0d181b5218be92d10dcd0c770cb5053c0c650d1e1a7d04a202c7089f844fa4b9469f413150d5a8d1f1b9d0d1e1a5f12e00dcb068c0dc906e4434606b8834686cd83110678868f01ab0262417550b864b420de81c0e0ad886de468f06c382e6849d881f05e38262a18cd0d588d1e0dbd05cc0cdb047c4299a32f91c1e0e4e039e01d4c255a848942ea212700b9c054a4677866d837a039382a54187033a415b1098886c5434886ae8298066d8341866d823e214cd197c85ce024e019b50a94875143780725837a073c82e7066d839e01d4c201c17560bac8e7e074f017a10cb686000cbb05c902e01201866f857c8200223dd08660434089d040042282227d086404430447047a024f0894e04a781dd40f5407ad094384a010d1806e8094301979208610fe0c6710430cd51283436f234780d58130e20860c3e24ff110a1cbd06aa098708f7432f219a90dd886910352021d8487c23dd23e4119708fc047ec21cc878b023f049590af2056a455fa17f8189c125f436e21a301abc06b2037404984098c0c3e23470c3f026691a38821818c9220491a1453701ba5099a068d035989b7843b848750ad0055102bc049202086063343182343821fa9049436b2347837543ffc0db886dd434601a341abc06b2036981b500db406e806ef01bb8098c05c8087e8178d246210494343014ac0cfc85fd136f0d0e025d026dd17fc8534032b0674823e214cd197c8706038581d448c6414cd0a46046202e1012550ba4910a0e15118a0a67065e47ff815a9157e8c4e02ff017f00c6086dc436ea1b790d18068d068f035780d6406c606c781b480dcc04c602b9026dd0af48535053702dfd19be32be0a6685490807217450ea286f01ced065e4345a47d486f419790d4290d1434601858185c40920f1c0bb708f7021d88c441001082810d442b521a89207a2afe080091d2420201014082810d442b521a850d4486a3435221a300d1a0d1e034881b700d8006d603760410c157e8bb7220f087608c3046210f16078e08cb846c88e4417590be005f40cbb0550043b815a9157e8c4e02ff018c10db886dd434601a341abc06b2036301ba01b1e04c602b9015e9136e85be0295904982a801874187c087702b52463d189c05fe08d0a1b710d180d5e035901ba0098c1049429589b78821818c922048a6e0374a1bad0d1a0d1f03598357c81b435fd0d80868c034681b700daa06e90821910782f1a2afd207a1b560912866d4237014c424ec1001200a23de11ee877502ee8243d0d44868d03601157847ba19790d2c8d2e4697a1a610d32868c0346834781a3e0691034581a841abc06b206bf81b180da806e803490363c0d5806be06df8410c223e112142f0819940f1c0bb7089a0243d09421156429a829b80c6484d809890550226d0400489a8207910de08f7489ca45250a74048e0319215480c52057215ed055202b521880098c114344470abf847ba406109ba86290317015c814fc8af6424681304417c18c10c52448e09b21312157e15aa0886444a080088f7423e814a8088a112d4201111c820022079224686290318218c909ba853c02632132c262c2afc0aa415aa0800907a220f0400420501dc0883c100111ee865e4487a14a8088a10fb040f2441d0cca110c0319a12e4098689b6426584c6829e012e426241bc873bc1bc01bbe10420cbc91024617043f5208a19aa0cbc86304319218581a1c19aa0cbc8c2e2185040044a7812a04db419790c680771078f01eb81f6e07f903ff0434421bc10e6434b21a650d180691036a01ba01b7e431e080088f7486a020790886089f484481284487c19790d16868e434821a301a3c0691036e01ba81b5c431e11ee90870844890f832f21a850d4686a44346034780d2206dc036b01bb02086066a4687041140c648c4e0bc704004360a1b0d0d8a868c068f01a440d1606a1036a01ba01a5e06de03570410c210a8403020201014210e1089084584255213c06334319217b0851423dd0fb20fee121f05cd091304c54261a29dc09b2227e0800853c029f011410826131608f88533425181290244c23dd2122090f43fb109083ec0178d189c0632429f010e4228423dd20c2197a127e0445113f04a10437845082002415420f8840c03c581e38209285e3468710568200241c1129c094f098707014381a1bc00de80751039e040382ea419102f44100111ee865e482f820790886089f449f812840a7c0633431921854189c05e3433303338487c100111ee8433021a01db80ee0089e42f1a14f8189c18ca11ee865e45d7817600bb4104508248412d090c090e0cd504004820881e847ba1979090804850cd50d0e030e06338343018a03194110c113e853e030e8633834686c0823d223d911be0464082105550adb068d0dbb04c6136f06f00e0d05e3440f236b90d221a420aa2061d0af504910bab0410446f847a830e85e38200a1bcc0e060410446f047a83780ddf836e0630850f81838262c14700a1429fa080286f30381811e911ec88de02318410827289b68295818a026f4293c0a6a04eb09e50b6e07d703fb80ff2053348008cbe8200a1bcc0e36071e0208213b408c627ba103c890f434723478351c1a200d1219b6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13404 17499 == pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13404 17499 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 65, 77, 86, 99, 113, 121, 144, 168, 207, 215] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b38 b43 b49 b56 b60 b72 b84 b103 b107
