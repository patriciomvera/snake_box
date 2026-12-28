import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000833945388945089052676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))))) (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 96217938911367) (.fork (leaf 113811198697607) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 1187857) (leaf 44531361898505)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007063)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 26))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 103914386186389) (leaf 103914386186381)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 1351717) (.fork (leaf 55528357437477) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88253503491431971867082756))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 64324987297813))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 99517816152213) (leaf 134702859460773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415)))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288703145)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 98531217821735768226848834))) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 121509793849485) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232238784527) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 134705007239381))) (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 134704738771093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896928613806145684)) (.fork (leaf 1761367) (.fork (leaf 47834326425623) (leaf 52232641372183)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 122610110882003))))) (.fork (.fork (.fork (leaf 122610110881943) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 135804116066455) (leaf 1777753)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 105181121531399715726983244)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 122609976598687)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121)))) (.fork (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 123710025179297))) (.fork (leaf 141302345474265) (.fork (leaf 145080544100153216969867424) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 70926084202605)) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 70926084186193)))) (.fork (.fork (leaf 62129722499121) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 17114816755) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 154751987681179281534091488) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4489631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407775) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4407799) (leaf 4424185))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4555261))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 4522497) (leaf 9663807499)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11543863340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 117657408552976)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f2904298314c445209929f94c7e1c2c8e1f1b0acd8216c15f616db0ae482c44163a0bd11294c5534171939298fae8204c2d7a0ba316148264a5c533ac1040d4d8a610b60a7112284e8a62e22085b06184c8a6162215c89114c3154785316c30ae94b0a618aa16c30b9187fe43ed6302985598292a40533ac10ed54ff2610021d891964878c41a6221c90af14cf263eba16bd05d18328c74421e0d060d834b43d6616aa90e4c57ac15660aab05ce82cb415ad3ac98f6183334114532c98400876243eba26f116b88322415122ac1055987f2c3b56081b0f1e8578c3bd60beb0bf587acc2b661db3068d8572c3c56308894a4c285c198e1ee70ef385f9c122e0b1706738279c7de223091cb88b5c4709226f11ec44e1263eba081305058782c1a160ab30ad985ecc3ed615eb0bd58786c78e13d898400876243eba0c8905448578c2bd61deb05f585fac15661eb30ad9876cc14161fcb0ed58206c1a3615cb0f15878f461132f710464875c412e21d8106608ec26191a1f0d066687fd246131f5d066e8330c65e226f118848a4265c122d709884c3224151236091704ceb04196536099d60876243b160a4b0af1877ac17d617eb0f59856cc3b6617cb0ae5833ac3c56172316f88232410aa0ca90f1a87fe47be315b9045c4b7c610020cb10ec0875d42e421f0c98f8c760419821f0c9f78c302c2f661feb0af149bc63b121e6905348232265e33ac1050548bc614a609929e78c7d7417e622d10fae8302c60e217b30b5e87fac3bc52f718ec48204c2f921fc90f1a8315413260ba315c84b5c610021da106308760272e31f5d0409832cc13660bb30559856cc2f661f6b0af58286c10d63c718ef1878f468e316bd05d185c8c50e316c304c94c1c63eba081305f987fcc18160ab30ad985ecc3b56081b067587fac3c7a17230ef185b0c63630ba304c9486c611ba25e10ae1883426d630d1d04268210c55630ca31958c33ac456315b31e58c2fac2bc52cb1846e820342d420bfd04664a2c611ba167d1d18482c610021ea10bd0876026e6315690b668598419120c8d1198c202c7a631db30f154b4c62dbe0b7f0fb382ffc2f1e169f0aff82cdc2c7e1f1712e885cba7463097d05694a8c6180217c30466820cc194216ad0606490c612721e050f3c82ae2606315430bcc82de27fa308dd0f9c857f4127127d18b66859846ea22951064648f463c6a15e30ae5856cc17d525d18b668a74273a31dab0f1e4a7467d422fa11e308fb463ee616f3055985ecc3b56081b0b758a38245a31e3d1e68c2acc3b552cd19a2882faa69a3080104d987fcc3b0217710444483462ffa08329fa8c7c242b661ff29ba8c55a42cc216cd04e84ad4662a21ff299a8c2eb412c215e312a8858e26aa31db304c54954613161db30bf54a5462c5631518ad9833ca42a30ab30af54f946182608231af04d9463a860ad29328c23743dfa16fd04194c946111a22518675856cc2c552c518fce821a268a315b3067549146438215c89c28c5e7410a5285185cf85c44129d2051845f85c443d9d2f91866785c442e7d2791868882c443a9d2b9186218754a672308b90ffc48e4616aa08529ec8c226c2df52d918609821743f52085305da87e1c43231f1b04bd4fa4610ba08529748c237418261d830fc18333c125e1faf0fb7833642d3208950f2a87de4120a1f3b1f88c7c6c15752f11852d8336c59021fd09d88c30943b7617bb0f8d82a6c1a760cbb1288c5ae42af13911854d878ea522308010ec48760411920d210b34827424c231f5d0fff856f468220a1d050882c543aa534118ec4820a418521d529408c2e542cca17249008c20043b1217610fb085b424fc308131a108e984194533e18f598592c17f13de18bd5856cc143535e18ba982d0a4bc3179d0ae18233253c30813060985d0c2d8608cd04c985e7418a608529570c7d7410260cb317d082acc3d0609831a204e38618aa0bf89470cd0845ac130e184008d0043b113f618ad9826ca5ec31ff50b864dd86100209a119e04ed861a2a1e4295b0c3074145133618fbc8226c11753d618eba85c325ac31f5d04098858413062a611e108264a42c31f5d040987c8c11461e831d30c58cc13252a618fae8204c13063f209e30c20043b1239a10ec085a44134209d11290825a411912fa18fae8204c196609b305d982acc2b6617b30fb58286c10d624a09cd0c76243f4229211290823227d431f5d04098282c3c160d0b0559856cc2f661f6b0bd58786c4943342104c9858cc784208a31f90c330c3c792f218ec487ffc2c3e17bf04644ac862d7217789990c7e742b9123218bb4833a42b912d218ec48d884102525218b348264413a1292184b4877842ba12121846e8220c2e060cbc9b10c224c192608c89d10c762410261d4905a48264a7843163306218328a68430a330b618228a7043080105d5821ac3d6617b30b5582ecc7b821d809de0c7e842aea0c8c99e0c7e843b0123c1855982aaa7b8308010f7a834b41842088c9ce0c296c58820c3098e0c7acc11d521c18f8d87d6a7d831e3d0ec08db0610d626c18bd982eca75830ab31560c57ac2bc532c18600823742bb215fd0520857043e7138c1846e878ec3e0e1739049c832f4180617030b4c85ef416fe1fa30ad74f5063e06173896a0c22542d322b81054d8336c16760cbb0ebd8311c2d722c010abc82ed41a2209550ae44f1063e36171a9620c2c44650134418fb587c8a48830a7d049c4e10616ca0b030b1c4c106122a0a650f1a4fe06190a1df897c0c31542d86080493c0c590c162a167895c0c300411ba0c9b0f1d856ec2f761f07049c87ce42bfa0cbd043e830942f8a17b10b2287b6414813281852d88a0619b608311640c55442b9134818ae482944148138818fae820143bf20cc3045c878f4148616789380c2e5419aa0c4504624cc06150a1fb89180c7bb4143e0c7f04bf8b0024a030c13066d8576c3af60c47160082ed43aaa0b550ae48214c1a221db10b8e834a25803300106094d0063b0208c904d9856cc3c153001869985ccc10a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84b04a585d2c10f227010f2782abc2e2208950fb2830c410b6165b0f8d87a6c3f0e0b7b15facb004176933f584588204c11ca29f50f598306c63ea099294fac77ac2bc531f58ec48582c10960d1b0464821e456aa0ab10f278768c716a0aae967ac20043eba1fff112a827a42bd21de905f485fa42b8e0bc7054b87a5c11ee09f705fb8343c3e1e0c8f05478263c2b1e1f010f748b9d6416a15e29b3ac75d41a1926758fad85f6c2b9232758fce8554410d13c75858e834a258eb1d89040985f243ca617450ff0831e43e293fb58b6a829a44de2160b0f5982dcc2c961f911fc04f6d63ff60c070ae6830b24b6b0c010b88822542d322f111d8882a6c2ce20c9b0f1d829043db20938915ac55cc2e16084b0514821e4102138b58b88822542d323b10905ac762410260c130af5877ac17d60ab30f59856cc3ae60a0b05258206c1096174b0ae5833ac4de23ac90fc2899542d86099306298d55479aa1d95042a82354172a08c9043c85bdc3b9217770b88830c45e22085b054d87c6c11f61f5b0bed857ec3f0e0b470ae48b00410a6085d0aa8821a42fe221b114f087fc418193cd59fc0878d419220a15058a8245410621777057b8216c18b617110b4c8ca6256ab1d89042a8235411921fc90ea94d5561026084305298554c2c860cc50bbb82bdc2e223914932ac76242ff20bf90f5487e4244ab08010ec487d743ffe3d451f0a832043ec208e104138219c2ace1601151c8330c3dd20cdd0af1857ac15660a4b0bfc829643f0a3e9490caceb0414953e958409857ac3bd60beb055987acc2b660a4b0f258206c1916174b067587fe42e460c55046a82e541086099306228294c2c8608990be3833142e220a271c8ac30c4112a169919b08316a7c2b08010ec48204c3ffe37650ed08d394470a2e0916b8858c43c620d3105248765c7de20cc30f8485b542bc615eb05f582acc2b661d730ec58292c155609ab040d82c6c19d63ac90b918228c3f221e0d0ffc822e42e5a164304ce8e69269cb1f5d040985a8c2c6e1de316b8857ac5ecb0ab306594dd965aca27658400876246df2163111b2cfbc411113d659378832225acb08010ec487d743c6229a511c28c49419ba3ac106598282c10360b1b13788e7147de20a890af18762410261deb05f585fac3d6615b30ed985f2c2b961e2b16f882324155216a90f1a8554c734b15d304c94a69610021f5d040985a8c2dba1ddd06978778c2bd61deb05f585fac3fd60ab30f59856cc3b6617b306598282c3f9617cb0675878ac181626f11d6482a245be22d210eb8825c43fea31f09892c76243eba081311c2833747e8a2ac10559832cc141626f11ce285c8c7de208eb067582bac15121eb30ad9876cc2f96162b05f58772c5be21de304648794c4b8b0aa90f1a4e71610021d890fae87df42bc61deb0bf587fac3d661db30bd985f2c3c560c0b0f8682a2419822df11862c760412e208c89fa2c204c656217230fa18ed162bc62b4584c9857ac468b0ab3040d4f5163b121f5d040987a0c13061583053387f5c15ba1e2f0b9187dac11d60ceb055987acc2b660cb305058292c2f961ff30b158b5c44de20c8905448b7c411920aa919c2c32a43ff1238584098a8e4104e1d971e5c8ffe43bc615eb05f585fac3fd60ab30ad9876cc2f660cb3050587f2c3ad6081b0ae5833ac3c560c0b16b889bc419120a891e828a814132609c306668f0827a0b08010ec487d742e4608a30f5e833343e1a17210ffa8d8163b021d711d02c32c411912a0584008762410260ac304e9878d42f9208c904b88760419823fb89ffcc20043eba0ba30b5e856f43b7a1fa317048b5c46df23ef90ec085c84677129f98f158c7e63b6617eb0af14fbe610020a01117c4dbe655820ab3050589bc465f33ef1064448be64cf22b791d608d3e63b120a0b0fe589bc411920aa90eb8878d42b9615b30b158ec2256f308130f34832c415120bf30ff982acc2b66081b0ae5833ac13261e3504e985c8a4cf31d890eea8e1e42f920829054485b042fe61eb304394e1e65b720ca306668eb047f731d89050587f2c11921d710ffa8cee62bc61f0d1edccf4c42fd52db9840087dac11d60ceb055987acc2b661d8b042582b2c3fe60cb90f8a82a2416820c789e5cc76243eba08130f1e876ac2f56086b0559856cc2f660bf30f6582f2c18561eeb0af58782c17661de313788b5c419120a8916f88232415521e350f2985d1410c52a398fff8e1247de239711c1c8219c17ae32c89c1cc20043b121f5d040987ba460d22de91b8c8320416c217610fb0823843b8e09270b33858043f123f1904c98a3643c7a1dab05598222c3f1615eb0ef185e8c14a61e5316b4829e4153128d99c948310c3bc615eb0ef582fac2fd60ab30f59856cc3b661e4b0ed58322c1096174b0f55829ac1a3615cb06758262c5ac2369917cc82584121a09090f0485ef461320a790f1a87c64172a0c4505624be663ffe3399050e8b5a461321d5299ccc58e43c321619050c8289c2f8e08950bc285c441862085b194c8316a6d331fff1a4c832243baa33e8994cc7c6c11360d3b045d8944269330961048685ef460323099858a824543e313f19862a85b0c7b5137198400876243eba08131964858c43c6217010bc4829243e1216d50eea8ab0415661d730ec58292c3b561e3d180c8264c2d8632b11a0cceb242e461f9105218ce4260331fff05d18ffa618861de30ef587acc3d560d1b19f4c28743aa523e98fae8d1c410252de98400876243eba1fff040d8306c14360ab30f59856cc3f161f6b0af5856ac2f563ac90ef1878f42d7a1dbd0b9185b0c5ad232c90b18878c41a620a4904448767467923d698bd682b5a5ad308010ec485d8411c2092705d38599c3ace0c790b0e85f1c2f0a171106188216c2cb61f1b0f4d87e1c120e2c010bae4c1a6182617ed054e8ff2416c20ac704938599c3ace3aa891d4c7e8c13613da98fae87fe41496164b055987acc3ed615eb05d585c8c6d531de30b5e878f27553081306098b8a455820ab3058d87e742f3a) (ReplayFast.packedGroup 6 0x97305f987e2c2bd61de30ed185af43f461dbd0ad787e1419ca2f531fa9cb8243b012f5396a982d3c182217110b4c822542d8208b11d884b54e10020c79043c82d043baa0a8898a9c7d642daa1df89f29c7d743b420c6116b8832cc2d6609b305d987e1415661eb30ad985ecc12e61f8b0665831ac3ed615eb05b98592c1716086b0ff08eb243bc61f910ed185af43f461dbd063c856bc3e2a0b4f067285c44421a0c310eb78296c172a0a9b1c408316471812893948487d747d0616d51f098a7d43d660bab0f1e8a98453f21f0d067e833d42bc615eb0559875cc149626549f09c20043eba3fe30f86830ac3c560ab30ed98292c3b56080b0f1e8a984191215590f1085fe27fc708010fae827d42e421e3d06448cf8e3b5623e3855982fca7bc71d89040987ffc3dca09e50af28779417ca1e2706938295c3cae1ef70afb85bbc3dde0c1f0b0f8247c1a3e1f1f044f821243c920d1304e787ba450863cc311b18810a66c716b1043148d8e3eba0cdd1ee18f68c18c22d71065985acc3f0a0ab30f59825cc3f161f6b0af582dcc2c961fe11d648778c14f21f910fd18293c3bf208af0b8885a6418b20ce50618824e472220a5a9ed1c2004432a15e30af5877ac17d617eb0ff582acc3d6615b30ed985ecc19661d73054587f2c14d60ceb0f158302c3b023ac90f8687e443fea1df9169185ef411820919044487dc43eb12d238fae8768c3b7a161d0439855cc1096087905278d88e182217850b8885b04186208b1042d8316c2cb61f1b044d87a6c2ff61f8704038241c58020c2d0bae87cb42b9933c38fb285e1442193dc38400828043b4221951ce1c20047f061f0d0515878ac3d661db304f98202c2fd61de30fd18a50a798708010fae8c50c2b7a0bbd0aba8778c2bd61deb0ff582acc3d6617b306598292c13e6174b06058b5c43b020cc514a1c26c4648531439dc182acc16960bcb0f75857ac3bc62c430eba4c90e11121e210590877e258870801066082b04118a08629421c210c450620439d608ee0a7f070801069087c843bf12783849082fe277071f5d0eb98292c3b561e3d153087fe417f215590fc88578c59a23ac89f41cab0415660cb30525876ac5ae2390319dc48a0e3eba16bd0521826f43bc60a4f0ef585e142e221eb3061885d2c10b60c5b066287c6c113608af069d822ec112a2b209c81c7d743c7a2a61067e82fe27c0708010fae87ffc59ea17b50fda821d42c7a172704538555c16ae17f704f78317c3cbe155f0eaf87d7c11be0d01044087b7417ba1dcf0f748f5746bba323d117e8210c443a3ac104098282c103626f104c98315447a122fd8ec48204c727a373d04c98314c737a0ab305058762c4de208c9045c877247afa1e350f7c88b727afb1d8904e58572c3d6615b306458212c3fe6162b05f587c343bc609610bd182abc19321f850672859e42c3a15e105e4830c43e12085b0b2d879c43e361e9b18c687d6c120e09350f9a857245b22175c9cdec25cc11161f8b0f65830ac3ed615eb0f8685c8c3bc609610f7c85e8c3c6a0c990f3489bc43fc2090b0b3c876cc2f1608b89b9ec206c3c360ab30bd987b2c3ed60d0b0b9189bc43df21e349c9ec31542d8617230fb582bac15661db305058772c4de21e34991ec762479ba2bdd1716823241a2a1e15045c8c0b43b161eb30559877ac3dd63bdd84318778a57bb15b9045c8790c3b160ab30f354d77616520a69042a88f4479ba2add0421856e43c9e17850b888bc7255bb20dd0b6188b76656217229e6ec204c3ca60b15126ec778c117215eb05598762a41bb3b4504094fd7618620d29062d8226c13b53b5d8ae482ed443221f5a91aec5e8c13253d5d96768210c6a3a0b2905348215447a20813050a8554c54ba3b44932ec20c474bb1f1b042d4a9762da616c315ce822c440ba1eb304b58790c2c2a279d0557481763b1217f30b258ce143e11279d8609829c44b392b9d86098eab43c9e161505578ba744b3b15c90b6d88a742b36164704b18214a5d3b0b11058e834a4109a1ddb0f4d827ea453b0c130fad85b6c3e36159b0f238591c58020853068e82b4a5e3b0c31042d8316c3e36089b0fad85bec2b920b1d04264d4763b12081312f687acc2c16096b060d89bc41192221d04c98790c1a2a201c910ec590c3c9e2c1d8bc285c442c3a0c3104268c0767b220c5a900ec31542d861e350f658772c15661db30eb98292c15d61ff91d6487e424bdb0b730b458592c145608eb0f868343475920961051187e444caa1ff905ca87d6259db24ed1a76ccbc44de124ed8ec48204c4b9a0a15141682ca417123fad1a368a7d43d66157304258306c74da1fe104c9831e4122a1e4f055785e142e223aad1b14830c274db081306458306c13260b15048a82a6268db1d890b618b0a42e460ca91fa8833aa7f5b1d890409822c4615a1eb30ab98322c10960c1b0ff08eab43c9e0b15063c8585413260c99161482584195236f89d56c5e142e220c31042d8316c3e36089b0fad8276c78ea15c89856c204c145608eb0ef587c342e461de304b085b0c3ca6174504c98206c15660973044587e2c19960c99163a4b8b610260a0b068582acc2f661f6b0af58786c2e461de31216c5b0c3ca609929416cc434605b1d8904098582c13d60c1b0464878542e2a09930b618218c2e462cd10ef1497363b1208131226878d43d9609cb0ae58772c15661eb30ad9876cc1416081b0ab985c2c1916084b0ff9858ac17d60aeb0f868778c2e4609610ed185b0c13261f850bd18594c155e0c990672821e43c9e08110b88822542d32210d1d88879bc11621f0905148d1362ae208c89226c204c3b2a0855062a82e543cde250d17868923453ea1eb306458252c2e960c1b064c83114132617a305624c636180226750f8d8216c186208310488855443ca215c905208336c15360c9a9246cc4343b12160b06458232415620c989786c25843e1a162b0495856cc2f660ceb0ac585c8c13f20a389286c7e1467ea3a0d1886c7acc53e9210d8b88822542d3225b505388ec42741b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ed0f4985e9c2bae0b0f050f8297c2f7e0c7f050b824fc3dd2352711938bc9c2bc532a78ba688a9e10623a5d0afd4b29e6642175c9a53c30ac14560ab30f598762c10961679045c4bc9e2bd60ab30f2587d2c3f960aab11a548c9e3eba16bd0521893726a4f1f5d1f6982acc3ae60a8b052587f2c15562c270b5e8778c2fd624270ed9878ac19192c279efd8578c484f1deb0bf587acc3b6608730ab98212c14d6098b0f1587c3476f61ff491e3c762410261fff1f4387b9413ca15e505f28349c3cae15f70f778307c2c3e0d1f0ef385fbc115e1ee9193d8587475821f5d0eb98292c3f221ff90ba18f51c2d7a0a230ef18f6e419193d4794a385fac3b661e2b1e2387c32528f1de30ed18f11c3e1a0a2b0f598212c14f21f8506728e2d4149d3c478600823d453ea1eb30425829e4149e17850b888225451f60a410f2887f4410b60c5b0f8d8226c1a7615fb045d85ae42e9a098d0bbc4fa1e3b12384904644da1e3b121e4904a48e12472e23cf119644f21e10021d891704876042c8237070f248252414d23cf105444dc1e3b1208130af1857ac2fd61feb0559876cc2f661d73050582a2c14961fcb0f158302c191a1f0d0544822242d9a1ff50634877543cd2162d1afd878b45e420be51a7c87bb42f4e15d705878287c14be21fb050b4f7ee191a225106514d7ee3fd63fdb0bd985b5463f70c0b0544487ee127e15e30af582acc3b161e4b0fa587f2c155608b905218cd2a69f70ccd1d6488944191928fb8b8d8326c3e360a9b0f6d8bc4414e2263a9dbdc2cb43ee21d6f1abd82a242daa3fda9abdc2004118216b10b1c856bc3eb21f650fc289954144617bd0ed18bd4a64f71d89040987ffc6db61ee504f28579417ca1e2706938795c3dde0c1f0b0f8347c113e08490f2485c4c3dd23dc31d1d822c46e7615eb05f585fac156615b30ed987f2c11560aab04d58572c19d61e2b0f1a8eb243e1a16090ece87fd45e7709cd05964dcee3bc61da30fd1822bc2c3a17ad1eda82a6c19b615db0f038311c5802175d0fce857241622263b864a834a274773ac10400832cc3ae60a8b052587f2c3b023fdb0af14a0ee3bf20bf90f6187e427fb70beb0bf587fac2b661db30bd9833ac3c560c0b1d6487c3411121f910ffa8fe043ee21f59048c8cd426db708010ec48204c3ffe39711c248f3c465921f610470858043f123f1915ad82a243baa2e291c948ffa413252b5b9aad82acc3de615eb16adc8ea43bc5355b84098206c725209930ef18310c3bd61eb304f987aac1a362a5b8fff826c4143a09150ea94b16e102616c315308f7841325285b8525876ac54c21ff89fcdc2acc3ed52f9b8af587fac156617b305058302c5335239b8400876242c621e3111b24966e65e23ef114cdc9bc41511319b840087d742ad216cd0b308cbac3f6a37eb128d8209c11ee0c2f0f17834bc139e1d97170489d9466361d811ff1878847637088d14a88dd4266370801066087d0415122b510ae84946e42363a1b10088c46e45620cf2908dc2004140216911ba88bbcc11e53a1b8af1820043b120beb0ff5856cc2f660cf306058574419120a890fa0878c447d537eb8fae856f43d7a2beb8ef18b344194523eb9479820043b120cb30505876043dee090f0eba85f2c3d6608f3129085744179208c89975ca7e4191922eb8ec487d7410261fff14a48f78c7c061eed04f6857b43b4e17a70f6b8575c121e0b0f050f8217c14be17bf043f831fc3cfe097f06248252412260c2f0f748fc2c52122c2b1d558f82c3eba0cc311558578c2bd60beb0bf587fac156615b30ed985ecc3ae615f30525833ac3c560c0b1d6487c343f2216f5067e820142daa0b950b78832227557210b06618fcac455709f50aac8b2ae2bc60afd0af582acc2cd528ab8ef18c2ae5de61dea9055c255461153f2b84008f7cc10020cc11f788acae151208890b6a8578c2bd60beb0559856cc3ae615f3052582aac19d63ac9045187e442c1a08051115c24b412b216f09615c7d7419ba36cb0ade82ef43d7a15750ef1857ac3bd61feb055987acc2f661d8b0ab9827cc10960c0b045c87f842cf21dd50b0a826c4151136cb9d598d32c63161ef50bb887c341a5a23c106154d32e10022ac10559832cc3b161e4b0fa587f2c15561d81045c859046697171911a5c30042bc61deb05f585fac3d6615b30ed987e1414d60ceb0f1585ef4759217230f8687e8c3df20af9047a87fd4108a0b2d0592879c43ade3e8b06188216c3e36171b05cd829043ca21ed90b504d62e153639c092c5c20c41862155119144c62e2f5a0cbe90c5c57143f493e8b860082c441222318d04aa857243eb60cdb0f8d82a6c10b60c9b1c45c20c43ca20a409845c33243fe2318c9f85ca1cc6216390b16b88243419660bb3055985ecc3ed6086b15308228a721735f317058842a6217157510794842e3eba3e0b9014878f25c1708010fae8337447e60cc105608cfcc15120bf30bf98302c15661eb30bd98792c7706174b04f587fac11aa27011dee4cfce2daa204291f9c20047be71d811479832ca6be708010500883cc69e60cc30aac89bcc5de71eb30be5875d24de708010bf98592c2ff20bf90f108b3ce2daa0c889a79c7d743c7a1dab1479c2acc61e70bcb0eba483ce3eba0c130ade82ef43d7a1de30ef5858743d661573042587f8418f20b4f0bc285c441862085b062d8596c3e36089b0f4d87e1c2df609071600821342eba1d431c284a1ce3eba2893066e82af47ca63ab31ad98f70c576708010b6a8a7e43e1a1721197c4d6ce10023ed30559832cc3ae60a8b052587f2c155622b30ec04eace10860a43160e82d3a45671f5d1a9987c3414561e2b0f59876cc10e6157304258202c2fd61de30ed187e8c3b7a15af0fc2833945ea535339f788200477a61deb05f587acc2b66084b0535833ac75921f910ffa82cb43ee21d6f1819823041232315305444c0ce2f7a2d530ed187e8c169e33c30ad74ef4e3eba1de30ed1876f42c3a29f50f59821cc2ae6084b16a98d88c169d3ed3840087d743f66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17dd1b4f5b0063eba08131abf8e7fc67fe2e7f04c18560c15ba15dd0b918f37c3ed60ceb0559856cc3fe60c890544832c478bd33ff84008580416023a371b4f8330c45b939ff8400876243eba08130fff87a0c5cfe17610fb08238410ce160105808e8dc6d3e0cc30af1857ac17d60ab30ad98292c19e617f9056882964198e1ee90fc28fa542d4d357f840087d743f6a0d01044087b7417ba3b76973fc20047de20c89054489efc19623a371e6f8330c5c121d81059085c845955307f84098762c103608b91bdfc590c132527bf84008204c7fbe2b3f1e5f8b3dc727a0993102f82e8c7eee0b4104608eb043b161dab045c8a9842cf21723115fcc70410953cbf840087d7479ba3f4517048be5c3b020cc1104b8b16c3c7a17231fcd876aa567f081311938b8fc2aa615b91ef88762c15660ccb0af587c542e8a1de2971fc762410262cf711ef82acc14161d8b0ed582c6c119208b91530821542d5216431cd24ff7e4ebe29df167b88f7c15663c5f06218b37a47bf08130f65857ac3c6a1de3062a88bc253bf1f5d04098554c59be0ab30f75857ac3bc617450b5e8218a45bf1e210ec04f37e6b3e2fb6966fc76243eba081305058206c78be08c904c98337419523f1893afc20043b121f5d172f8b8b411920971156082acc19663c5f0ec08337419823e96972fc204c59ee393d04c98817c17463ac11e2fc762414160a4b0ed58232454c2085519c24817e3bc615eb0ef582fac15661eb30ad98282c1a3615cb15aa878d26b3f08010fae8204c3e020881108587a0c130622dc9b4fc20043eba1fff13b787ed412ea331f17db877a417d20bc70f4b827dc1a1e1f0f064782a3c2b1e2a4f18a78947a663f08010ec487d7410260a811abb4947e10021d890fae8204c3ffe2fb70af4877a417d21e97068787c3c191e158f152782e24669e1d95062a8efbc61561de305298264c468a22b69df7c204c41de0ca30fb5833ac156615b3040d87fcc17d6099305448778c2f4608b10ed182bdc19ca2dce9977c204c3bc615eb0ef582acc3d66081b068d8754c132520ef8607825b43fee16cd117549dbe10021d890fae87ffc76ee09e90af4877a417d215c705e387a5c13ee0bf7068787c3c191e0a8f0ac78a93c17121dc918a78cd3c3b2a0c5505ca85bdc535e0ab305f987e2c2bd60a890ef1822c415620bc90ed182bdc66020ce514e74a6be3b1208130eb98292c103609931b978778c3bd62f9b0f5987f241a361d5314578ecdc529d28af8511825b43fee34fb0b66899526e5f08130ed18294c2ca617a3057b87d944c5e0a890bf987fcc3d6615b306758328c529e16cd115a498be3b1208b105e48b73c2e4615f91ee7832242fe61ff30f59856cc10960cf3043c82b442eee0c0f0f7382e143dd225b49ee7c79c4699d2dcf847587acc1096087914e7c5ddc112a0b850b4c830946d9f1dbb05dd87c6c11361f5b0fc3855ec46422bf49a67c57e4796215b306798312c15a208790f7385ddc181e1ee90bc28c632669f1e350f6582acc3ae60a4b141d8c66c529f096d0ffb4c53e3b120813046a85f242e2a0a891c4782fca549f1d8913c78778c2bd61feb055985ecc14160a4b060582324191208550654877e24f1f1d8904098768c751e0a8905f987fcc156615b305058292c103615cb04648215417f2242d0f1a4ea3e102608b11fbb8bbdc142a08d50ba28fc3c711f0ab305258206c50e20bf89f87c762410261f7305f98332c3ed60c890f8a8d83c13260c1b0f0d87acc2f66164b0685877e4195208c89b07c7624182616d30b6185c8c17f208430bdc8592c181e1eb3114e8582c464208c90594832a42b920ad1058e87b9c16220d290f6d82f6c3e36159b0fc38751c58020ad304294bbde10262cf704c9831542d861e3505fc8c0a43d952cf78ec48206c3c360ab30bd987b2c1a162ab69fbbc204c3ca617a318db826c276ef08010ec487d74102638770b408d5de3ec208e1053387e243c7a3ef11f8c876ac2f560a890559856cc3de615eb050d8778c132617a304d84e1de10021f5d17db821d4677225b697dbc20043eba08130ec0832cc72e20ab30f418260c3ed6172292dbc7ffc736f1e5f14dbc25b4133d31b78ec487bcc13e60ab30f598282c13962ab78464821543c6922b785f987bac15120ab10431492de3b120ceb0b75856cc2f661ff30b798dcde15120bc90ae84ecde3eba081306468f7ec1856162b0f1587a0c156615b30ed98206c19d617eb1a1088bc43bc53a378fae8337415ba16dd0f6e8277447363b971e788e5c419120a891cab8c75c5f2e3f170ef1857ac3bd60beb055987acc2b66081b068d8572c5ee131d78400876243b022167178b87d8411c21f8904688fc6461ae1fa31c94826c410360ab30f794c35e10261fff0ef1857ac17d60ab30ad9876ac10361f2b06758b58413260c4318cb4e55e3eba08130ade87af43bc615eb0ef582fac15661eb30ad98206c13e61eab068d8572c19d62f710b9185b0c54b6099297cbc2004160209711f434ee5e3b121fff0ed385efc1892359696cbc22e47f013597998b8965e7de20c890bb88c62a632f17230f6187b327d2f1d890fae8204c79e20c890544832c47d0e0ca9104b85af418862327144bc778c7e322b44904bcc45c7e2f3c170af14bc5e3ffe28e71d0b85efc562f096d0eef4cc5e10021d81065982acc3de60bf30af58b56c1511311784008778c602e1feb046085ecc63f53a178fff8df9c102e096d0f0b4f05e2bd60beb0559856cc10360ceb11f44c05e3bc617bd0ef587acc14d537e78fff855a447ce161f04b6877ba47cf08010ec48f3c472e20c8905448760416820cb11f43832a415a21f73067985bcc156615b30bd98206c17d616eb11f48778a51cf08010ec485d843ec208e10ba487d24198e1569056887dcc19e60ab30ad98206c17d639290ef14c59e2f6616ea90b3c762469f6319b153385d243e9236da9533cf21c116236871a338fbc448cd34679fa98200248cf08010ec48204c3ffe164105a0823042d620cb111e387bb413da) (ReplayFast.packedGroup 6 0x29d0a7e8c7e54132577d18ab885e541a4967d18b668267a8fa31643043c5ef4610021d89149082f243b020b71058458f4614367c10a1e8c7d742efa1758aee8c7dcc15e60ab30ed98206c3b967c110f1a5e7466aa21638ace8c2e843b0169d18400876043ac20cb30559831ca83a323e333a85fb46141608c8af68c7d7410261ea305925db4610260cb304d982acc2b661ecb0fb58782c143626f13e0897d4285a309170ec2878bab9a317e70ec28773a99a3080105d587eac10d61eb30ed985ecc11961d4b05d998342a1a377510400583463b02084505b883492bea31e350b9182c5450e177518659931843b0167518ec48204c1416081b058d823244de27c110eb88215419121ff30ad98572c3c6a0b1504c985a74785179518521878f2b2a31d890ed585eac156615b305f98782cd0a17e518435878f2bca31e3d1b608b5c29ca308130ed585eac156615b30fb58286c684237bf13f05c9463eba78913e0883234111a0ca30f5e9124298a30bb504bd82dec3e361e9b2f708596c18616851846489bc43ae20c88a828c262cffc20c88a028c2fccff233cd13c4857e4610021d890ab49364415661f730f7982fcc185637510ae883234111a0d210fa08c384195209b10b84536463b121f5d06598282c3b56081b04649f044f5220cf30b799ac442b6617b30b1585bac191a088d045199a463d7a1f7d0f1e5ea4610021d891ba88574415220ca90ec087d0416820c8d119885c2299231ec7044b9524653a255113c48512462dea1e3cbc48c7d74120616030f1e52246152208c8b848c76243b5617ab043582acc2b6617b305f98782c176608c913788b5c43ae21708b588c7dcc2de60ab30bd98206c2dd67a10be88c300411ba1fe9040c824e2ea23159104e8554463b5617ab043582acc2b6617b30fb98782c17663c60b088c2acc3ee615d0bf08c237418261d6305b18214c197a0c47054d87c1af4237c110651568463f0e0852b508c2bb411da17b6b908c292c10362f8104c950846188e0852be08c204c14663a60b608c7c6c14754c11866c87812e8230813042d828ec10620c310b9c87ce4192215e1062c82864e3c1401184b887602ffc31db3040557f8615ea1d80b7f0c572412a20830bbf0c2a0c2e7157e1bdf099f8612da159ea3f0c2c4417197be185d68a424a7c16be18430856847ea573e18ea8820c2a7c37c8105e758f863eba2f9b04448778c17e63cf105598ffe473a165e18559856cc10360ceb04c98590c194571e197c089e04132561e18ecc832f283c32a310fec5fb86a4c20a40af70c30042e361f5b3b70c29042c2215c8b370c27043d820bc4bd70c7bf43f495ae18bec820342d414ae1866d87f6c58a215c8b170c30041862085b062d8596c3e36089b0f4d85c6c3eb617db0fc38276c16f6090705208b0049ec215c904aa827c464e94f618609856c4d6c209290b8e9ed86176a155504295ad8618260d290bae8265470a163618fcc87dd42f817d618ac4827c42b916d6184a8879542b920c9505da59586180208dd04118326c16b61e3b0bdd82a1c148215990bd887ce47fa209390ac482a0c2d4a4661843e82092f4c33ac126305698694c21d88b530c25b412dd4a6184b4859a4119152618b8d8326c3e360a9b042d88a02d8c3486104005318610021f5d04098292c3b561e3d15308560c90c327830ffc5c1863eba08130f418260c2e457fa1854687932bf431d89040987ffcf9021eed04f6857b43bda1da70bd38575c121e0b0f050f8217c14be17bf043f831fc12fe0c4904a48244c9a4222dd066187b0ca1427ea1158b586863f460b19180b5fa86141a70a10b66824fc421646a104ba88baa8d4308010fae87c3454ce0c2b0515878ac14022bb3055987acc3b6625970525855cc2fd61dd51ce187f843bc61dbd1a535c28664a20ca2a850c20042bc615eb05f582acc2b661fcb0555876ac19d62a61065194c842fea1df50b9082cb2a643160d10b387bd463157d218f9c8ff4419060cbca690d260442160cc3209087ba4142e15e305f5856cc19d608a30b668ac5a824308012ee087f04140215592be0879c42e42177105b887884197e1d6f2e108285c14da1ddf0b668ec6ab8430a6d0eef9df0415660a4b040287654173a093f0fc28c6347d166d81058e830c45802165b0bae87a6c120d77c186159f702af8308010af18b2ac2bd61feb069082acc2f660a4b06058b3cc10097dc1987987c32bb8308012d608285c2ad232f936608578c2bd60beb0ff582acc2b6617b30659833cc2b960c0b0ec082a2416824c4105688f7c42df21e34ad60c2344998215e30af582acc15560b2d18c55f3063db21d99049c5b30675821d8aa660d310457ba59410af1820043eba1fff0af5877ac17d61feb055987acc2b6617b30659875cc3b160a4b0595821cc2b961f2b06758302c3b0208b90f1a8228c3b7209b90b0485b0456561ecd2ec08201419fa1e4caca0c7ffc2daa0b95067c9e9042de215e3165582fac2bea16f53b20c56cc3e560ceb2320c7b3411457a418400857cc3be60ab30f5982fcc3dd615eb0b5982a2488821de2a620dee0411aa16d53c208578a888333630ec05e106100215eb0ef587fac15661eb30bd9832cc1096096b0605876043c860a89046082d0466017b818af1857ac156615f3052582aac3b560bf91c81888aabb030c4d0fc85b60618021f87062387c6c1536085b064d830c4d303091105205260610021f5d066e85af4464e1ebd0ef1824fc2bd60ab3052592a0414023a370b6a8e70c562d4a8190b38777c5e2e0b750f748eacaf90308010ec487d7410264a010ab485b543baa1e692f008d3b42d021f6104708299c160257012380833742d7a0c43144b55c0658527b012380ceb0450b57b018fae833747b521ec3228082acc103639290ef18cbbc3bd61eb30f5587ffc143965018f81832f28a031f5d0fff85cac3ed615eb06518778c2b7a21670f665f8063e361f86af00c20043eba1de905f48571c3e023fb5137887b0c67c2160aa500c20043eba6c01048087c0413ba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb0f1d9a624825149e98ec4823741826556931b485bdcb6d25f6905598282c4de208c92474878d43b2a085505da823dc12f60cd90f8d834ec15760b070fc38214cd31216990ecc82ae4197a1dc30482523a6139615cb0f59856cc10960beb27b457da63f1615eb27b4d1f443bc617770ed185a6414e20c24adb4c304c3b7636cf0f8d85554b4216369aeb490da6156615eb3598575a63b120a0b0fa59df4411915569860983214150a1e85047b85ddc3dce0d110b4c9a62416aa08530fc387c6c14761f3b0abc8301412714669b9d483214150a0ad5047b85ddcf3525c693bb897e2415ed5c69846e8204c55820ab3040d973c4865209930b7b85b4c19b257a9054d878ec3e0e5f89049c85ce4b75209992b6455ea618261d7b06239eea6ade20bb4add4c56ec18f60a4505d25cea6ea5252a93ed482354f3517da9b8d48204c13262ac105599a6a43f2a49a8a2d4c7854119179a9956082accd3535cf124d4c23942ded71a98ec48206c18361e1b055987acc2f660b4b04658342c11ca0ce50b7b82bdcefa24aa9846282ac4119152a9bbb88339415ed42a9842985d5417695ca98fdc8790ad9530813197889bc455820ab3040d8264c965223d0b454c204c3b460a5306519dd2419d617770ad9822542d321ff30612822c415114729b3788204af65308130aa98794c57d54b2984098274ca65315e316688228a86531d950f2a973c42ded6d298f65878d29a537e2904095d4a6a0127628aa94c7d6c19b60adb0f8d82a6c3d360a3b0f9d87c1c2e7641298b5c9b8a2fc530a4b040d915c2dc5373f1046e538a610360992bb14c3004ce921ee733649fdc415360c9b0f1d856ec18f61f073414875542b921f5b0f8d8216c10620c310b2885814cc620a40b414c3004d39246c9044a82a54142a17773ba48590c181e6bc90f8d8216c10620c310b289a602d7930813060987d6c1a760abb0fc3857241572085304a885b4c160a09930ba19e726103659c99fcd8228ad39308dd057b82914eee274f10b7b833641272173905d29db2614fa56c98f7e832f2cd935f49047b51b26180208dd05da8db3c12f61d7b05bd87c6c15361e9b0b8d87d6c160e1e3b0b2d8572410620c3105288290413821ec11fe887ce4184a087d065e57d26181e294f05068b9d2ee930ca3115f821e2ce9308d10ab4825b43fee16612b8498d24f90208f6b1a4c204c95125f890bbb8303c65d6097538a482854a76208a306519f6c413a623d0b8a4c3004e4920bb534c4825ec2b321f1b0b8d87d6c1a760abb05208572415720b512524c2b643c09724986008304c3aaa0b550f2a857243eb60cdb0b6d87c6c1536159b0fcd876ec15f615bb0b238591410a636b1337082242bf1308dd0609822542d3269890eaa82d543caa15c90fad8336c2db61f1b054d8566c14761dbb0add87c1c2c8e3fd10b228214c197a1e630be25a62611ba0bb51b67825ec3af61f1b054d826ec160e1e3b049c8ff443e720cd9065e85914d513087d0be252a2615ee15e32944c76242bd62f9b055982ac4fda16c89846e87d6c11b60cdb0f8d8226c15360a3b0b5d821ec2b761f07049c8291413321e7905d2832f43bfa0904ab84c762410260c13059482e242b924af10fad8336c2db608f70f8d82a6c2b361f9b053d825ec15f616070b2394bc4176a6a090bbb822543d2a0af704299ddc42da609930bd68206c2c1e0ab30eb882fcc19116a0986008304c3d720c0f1975825d4f012159506698dac411a608910f6085eb47b697809860982a5492e16809855987dcc13a17009b7f882372a01377f10ae492fc42aa26df0aff8c750c10a56ff18f1d87c1cfa4177f18fad8336c3e360a9b042d8326ca7e24bf1bf7887b9ae7e31699349854fc610620c3106008303cbbe31e5134c05b7c61062165b0f4d8241c181e1f9d28b85e7c6180208313718927c62ca20a40b8f8c755412a20bb52898820c2fde316cd14a757bc610660852b778d65c4112a0a9b128055bc63d2a0852b378c7dac2bd60ca32d78c294c3bc56af18fc287b9a95e3085530b85cbc63d320a40a978c76543caa16f73e78ceb04b9e31f4b05925b3c6109631c106515d3c610266b310af582acc3e96081b27e882c9291e30a9b066d5c3c63d320938a878c203417b240f18ba885a82fee30a5b066d9bf82dee30bb527b8c2a5410a577718bd19d5c4d6e21de2a3b8c5e7410657b718ef185b14d6e31deb0f5985d2ae6e315b30aa98572c3c6943718600820c41862165104a89db82eae315650bd1824541989457184c99e5c62d8638e0acb8c22542d322b80a4b8c214c2f3a51718b0e85d72c2e3081304c8859a43bf20a4b0b2582acc3d6609730fb987dac18361ed106518d084132662718b218284284e3081306098292c10363f8105fc832442e8616c304c98314c1062085b0b2d87c6c3d360cfb0afd87e1c120e08530bce87d342eba0b1d0b465eec6180208310618879442c220a40a9d8c2854112a51b10bbb5f6c63b1208130b218264c10361e1b055985ecc3f160d0b046485f841a2a1fb8a8d8c76243ed608eb055987acc1416084b046485f84660166b18400857ac17d617eb0559856cc3b665f30a958c20043ed60ceb0b7582acc2b6617b306598282c2c5616f32b985e2c611321ec4ac58c7f04148168b18b6c832f2916308dd04f885e943b4a1ffd0fb15fcc66ec27250af98c32cc14160cf30f1595cc63b0237612d30822341a4209d0b598c79942bc54b31841882c14a6633f11042d58cc612221f8d180e830c2ba63089b062d5b4c618020831042d87c6c2e3617db052087bc410d169319fe887ce4bc621d78a898c2dec3d36165aa098c562417520bb4af18c7ef419796e318f08830c29c6309d93d7085ce2ac63089b0b1d598c613820938a318c5c6c19361f1b054d8216c19b60c3106888572284636be104005f0c610020a612ce85b0c63c664c318af1857ac15661e4b0fa5821141649583186818a742d0631d8b05258b65ae0631f71197c540c610021d8906598282cbfa348910ec05bf46f122) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1638bd92dcc9415661e8b21188e102e64b0801065982a2c3b0208d90430823e4d8014d2584008b8242cb215e30ec085fac10c279d0b492c589c3eca0a26b892c2004a1f2384105108218412c22e09317c87602ec4b1dd5068482312cc4b1f5d0409876ac103674b8b512daf14ac0a738532829f09419ca17aebe12cd3b43eba08130af1857ac3bd60beb055987acc2b66081b04f58572c19d657c50fca82e5413264e450529823f42e4557c58409878d43ca6638511f48218ad78b08130bd187e8cca8a6085326291b14bd8a3f450af1857ac3bd60beb354282acc3d6615b3040d825ac2b96099320e2c3154fd8b55450f1a57b163eba1e3d05d587acc2d16359f0fac51b162daa1dd53a628eb0410021d89050582a2c4de21f61047082c0450b60b58ba62c2004c68a1d88b262c20043b121f5d04098b8a413261f950af1857ac3bd60beb055987acc2b660a0b0ed58212c12d615cb0f1e8fd14aa8a1e353ea298d162c62093104625f51610021d89137885d8411c25ca8aaa2c58543c85654599589c1828a8b1f5d064285a14186a0ad50aea90214948a15dd047285dbcd6624e458400857ac3fd60ab30bd982a2c18166c850bac5291610021d890fae8204cd70a17a305d18594cac0a73850af1857ac3bd61feb055987acc2f660cb305058792c3e961dab0b858302c108a1e3d0b92875642ae21d81307c82322d70b518531c29ce1611ca0ce50f9758e163eba15e30af5877ac15661eb305458792c3e9609eb042285c9416e21759066e8218aa30b60852d428578c3fd617b3060599a143c4a0b450f8459a16118a16b13a4296a162bc66a858400857ac3fd60ab30bd982a2c18160b593642c288416420c88ba42c20042bc615eb345c82acc3ab20cb30fa587604b1f21724b042cc4342e9540858400876242c621e31049887c2419ca17f30bcb87acc2e9608c4b582c20043b124505049887f5cea0a08e5042b937645c523a20ba82dddc4ca095505bdb89941619ca1796a282c20043b1240f90b4085d843ec20ce105338580416021f890b24923e4cc0a560586728289acc0b0813287c9c3e45c525cf905099ddc42f4609150ef1857ac3bd60beb0bf587fac15661eb30ad9876cc2f661f4b0fe582cac13561dab04f985d2c2f961eab068d833cc2b960ceb0f39878ac18161ec538fc82b543eba1fff045287dc43c12159d21dc878f454b6162304918b2ac2c9a1d75064682fd2e3f343b90fae878f485f21e350b128322454b61f5d0eba92be414461f7d0f68834343ac14af984518b2ac3c1a62f984b68329a85f316d50b0482292b9f3081304c987e542bc615eb055987d2c114a58f98fb89a3e62f5a09a6a47cc23942c4d70f98b42830e2a1f331f904c5583e6b9720800a07cc239419ca66b926dc95de498f20844abbcc762465e226f132bc85514128a1e150ef1823242bd61feb055985ecc3c960c0b0622855c43e1165798ec48204ce8f20a13363c8ab043f2a15e30559877ac19661f4b0f59822942e161eab0ab882dc43ee208c9294482ac4c4f217ad0bcf589e610021fff0ec08790456c16c798622931e675821e4aba3cc204cc0f20c450f258552c156615b30af58286c46ba1de2b03cc762410262ac1055987d2c103609930bd18778c3bd61eb30ba587b14156208c90bca855c4114943b986218a96afb730c130fc382d1cbde14db98fae820f42ede17af0af1857ac17d60ab30ad9832cc3e960ceb383082b54114a15710fb894a24e5721ebeb35cd04e4186a0ad50aea98ae4f9e2176eb95ccb5c414da1fdeb15cd12e4a9724c310f97572e619620a290f2082a22e97331b10f1e552e6102677711da2512e69bb21e6f279c87cbad1731f5d0af5877ac15661eb30ed585d2c3c7a1fa3066253ce610021d890fae8578c2bd61deb0ff582acc3d6617b306598282c3b56166b0ba58302c198a08c50fd182ac42d621e3d0464876043e860971057e85884191141398ec49d76483b24dd90f3787cbc55820ab306598282c3b560b1b13788578c3bd60beb0ff587acc2b6617b30ba58572c181648390462878d415620a550464520e63b121f5d046a878542c2a08c9062782ca4d7b27b710f8487e8c2d521e3d0fa18574ad7b30801045885ac43b0209710644882c42bce3aad0ab7537663f2a7cf0baecdc1842ede17af0fb5823ac15661eb32eb485d2c3c2a0ab104625076610020813156082acc19660a0b0fa58206c4de209933bb887cbc155e5d690af187c943fd61f7105b885ecc135e1d810605832c415122d71053685abad1b308010fae827a43bd20be90bf48571c152e0bf70647824043e0209dd0bee919a419921dc929ac82394b4b15359ba0c90d62c6b3171d056950d66c332091d27cc9f164c9326c5904ca85a5441ba0c130b698214c108e0c4705238226c15361e9b04ad85aec10f615bb0b9d8291415726a592d2cd8da42ded6a598600833643b4a1e05045085eb410117c59847b8eb049a516c59846e99264176a097b0ebd87c6c15360b070f1d8ab0415665d690b7b83364b75209393b6485ce29f330813064282a143d0a08f70bbb87b9c2d2a0d1117148264c2da652f1060082ed4af52157b05bd82a6c11361e9b064d8276c2cb60d290ee8831c493e161998f22832548d320c850542823dc2eee169929789a6228d3308132e4c8ed143b122ac105598282c4de208c9052a88f42b9331dd5046a988642da65899324cceb0486524d29047b562663b1208dd060982ed412f6157b0bbd87c6c1136159b069d82aec3f760b070fc38251c1a0e08530b8e8ab0415660a0b0f85973c49a5208c90b7b823dc19b215e30ef582fac3d6615b30565833ac3e2a1eb9055c87814120a0c910ba185c8c10860ad30bae8798c153a0cbd0ad4877f43ce20864b10cc204c1326081b055987bac2bd63bdcba0cc204c18a67771057b8325493d215d50eea823543ca60b153d948778c2eee15eb05598292cbad216f70b4c90fa43caa08f71b4f8fe0419a242710f7350fa6176a097b0abd875ec3e36089b054d834ec160e) (ReplayFast.packedGroup 6 0x72552dea8b00410a67b8d0418830c43aa21e5120aa87f3af71b085b062d87c6c11361f5b04ed8251c2b92171d13c882b4c3f9a6b60bac6c2edc116e698d055b5163614b67f710588830c2d31b0813060994234b11a2ac105598206c163609930b6987edce4aa5bd50ea88b00410a60831068e8216c2cb6175d0f8d87a6c153a1f9d0fad82dec2ba615c90eca826541769588d84098ed143eba1f431f0554236180208dd040982af43f461de30af582fac156615b3040d833ac132616d33d0685d0cb3aa1d5104188216c3e36171b05cd8796c1a760abb0afd82c1c197a3fd122ca85b641a0a17050b9c82ae43aaa09fd0f4c8233414820b9d2306c30242d417a0d860985c8c10860a43065b87edc2e22725506188b00410a60c5b068e87a54113671f104a38bc74755a082d05695c03611f23ef11704820e48fea1f270eab95f84176d77f58f2585d2c2b966af4a3fac20043b125175064087d8411c21dc70b0082c043d8e5fa13b7a987d415660c730af5875843bc60a0d0fd1967542f5a44d504d3587d610260a4b040d8264c2d860c550ffc5dbd618260c530b539c954b7aa2c0124b85abd63b1226f10f1a82e5410aa42f586228232415620ac4b67ac266419794cf58fae8204ce6ea0cdd0fd193ad470921de30f6189bc42bd60beb0559856cc103615cb06758264c2e460c551193878d47b521e1505c88fa1ae6eb2c5b0af18204c2bd61deb05f582acc3d6615b305058206c12d615cb067589bc4132641c50b91545d6189a78750506999d49d6a2c5b0af187ffcec820beab33ac204c3ffe0a130bd18778c2bd60beb0559856cc3b56081b0f95833ac3d9a2d60ba3ac20043b121631049882b12f0eb08010ec492ed42c621e31049885a5c2eae089711cd87c24b3aa1dd50fae98214ec4a0ac50ede913547ad14bb5b1da822dcb1aa080eb1dadc954580259d52dea9f0d4966a7cb5275a8b16c7582081306098206c163609930b698315410a615d3054e9bad63c3a175ca75ac204c3ffe1fa30ef1857ac17d60ab30ad98206c3e560ceb04c987b3468417cb584098304cb1aa50b50fd18778c2bd60ab3040d82c6c132616d30b6195cd2a16b2c5b1d608204c1826081b058d8264c2da65735862a8574c10a60a9d0bae834743f6d4b358ec48204c18261fff05098314c122a17a33bb88214c3bc6179d0af5877ac17d6175d055987acc2b66081d0f25876ac10360d1b0ae587cac19d61d5306228b5841886307f05ca8c1048e021ecd0f948ee0af86b0801050c824e43e723fd1062c92d54157a67d50bd1987543bc60a01068c857ac15661d730ec58292c3b5608b9153089952cfab2c5b31ea85eb4a5a95bd5848390b543d361e5129eac596c106163d5840087ffc2f6e5fa10aa08760410424e55055985cac3ed64640aceac78ececaa0a9b0aa88296c106161d586098314c122a17a304298778c2f3a1deb0bae87acc103a0c8b068d8754c2c860898a96ad635489aa0876a16ac581c120e1f1b0f4d8596c10620c310aa897b8289ab15e33c6ac8544a6a958d596b897e82d1ab0a43102852356186262e1042d857c43ca21f1b05cd96b82deab08dd049c85ce414fa4b550bb189944b7520a9b0fa352d5611ba082324aa54d563eba08dd0411876ac2cd61e3d153082df42dea0afd062c824e42e720a7d24aac32f415060b070f8d8321a82ab0c01048882c44fdc16e558ab28578a9cab721104095d95614761e3b0f8d82a6c2e361f5b052d9eec42b9172558fc38311c2c8e1f1b054d8566c10b60c9b0b6d9515610627bb11640511568b2a0ab6bc2ac754418264795041882e7410b61f1b0afd87e1c168e08cd16008214c195a0b55041951e5618261d5104188216c3e3615870fc382d1c11c62c01042982d548ee14d958ec48204c3bca0c44b2cad465419e145958f2a96652f32b17a30f62566563aa20cd90b8289974157551958ec485ca44b89419584e685cb2fd2b08950b4c9a622dd2b08010fae822d4d60a4e150b938555c2abe08810f6e82f7469da7c950472879baf92b08133f0a9ac543bc615eb0ef582fac15661eb30ad982a2c1036096b0ae5833ac10721759067282e54155e1e35182085854132616c30f2185c8ad62b0839040983394155e17a3370a82e542bc615eb0ef582fac15661eb30ad98206c12d615cb06758264c3c6a16c32aa285c8afc2b0c850b429b8569c8a15e2a70ac7d74c54a1de30af5877ac17d61feb055987acc2b6617b30659875cc14160a8b0ec58792c1a560b2b045582aac13561dab040d82c6c2e16174b0f55829ac12d615cb0f95833ac181653e5053387f5c2bba70611378832142d0a4e44a9f2d2b949dca41e506229379491f255e4a6f2c32142d0a6a84aaf2c2004c3ca738535429edc411f216b1173f828843b0161e5a69293c9283cb08010ec4858c43c621f08a772c7754f5ca74c5042b87d942f2d7ae5862289bc4198a6924a572c7d74d54a6865066e823f419fa09590eac90d942e4648e50eea89bc4ac0a1ec50b049959291cb08010ec48204cf6ca1d813132825043e1209250ab8878d4119215531db05ed961026560529b28264c3f2a7ec4a9b2cc104144a7770a1b2c7a14186a15d53cb295814198a1e2532b2c27342e5a68f8bcb2c20043b1208130fff87604c4ca094116b887c242ae21f71046485e44c1f2726504c98567412a60b233fd087b32e4cb081305099b192c4cb1d8917cd832241962344cb632c20043b121fff04a087c242ae208c9060e983e2d0cb1f5d0f1e9fe94190a1685061a93912ff4b08010409820e4d34a26f12722823e43cb22fb705ca8b9fc3a8217a10f1a825042f7a1f0906218f7c42ae209931f8c85b0c68421f9105268574ad34b08010ec48204c3ec208e10580958142eb208f91f8c82e54f90209931820824541a121ec4b552c20043b121631049895412c54b08010ec491514d44a71250b18878c4126240a50bcb87d9410ae3ef10f8485b54a14b43690fa585c92814b6085046287754de4b3ef10f8453c9610027b25051082c84a0a2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c33cde50df63c567d7d8ed985fac2dc56d7d8fae8204cfcfa0d0d0615878ac15661db30ed58206c2fd61e3d0fa1905f645e216e2bf3ec20043eba08f50b1087df43c7a1dab05d585eac15661eb30ad987e2c18561e6b3a9e85a2c2c960b6b05c58286c3c8215410fac95ef49ca208b90efc832441062085b0f8d857ec3f0e1d6d0ebb825dc53c157bd8409832e413861fb905098790ad77b08130451823ac19d61eb30ad9827ac17d655bd0b719d6f614a60862aadec7d742d7a16e2a2ded34a4f37b1d6d3fee566f62eca166516b887c5c15de0cb3157082acc2e5e1f6b0f2a8228c2e865994b35ed98748d7b08010fae82d94ea7a0ab306598292c3b56081b0ec08588410420a2106869fcf4114608eb067587acc2b6617cb05f5875d4c17b15bd0b71502f62b5208c8bf9ec7d742e861d6d0b7390c7488aa2a6117c09a0c45ac24e550f5e82ef411d61eb30ab98212c3d560d1b130889e02ea7b08010fae831cc17961f6b0ab08328c2c4253dd0686544f63eba08130468897443ada63dd21ae87f54e87a46dd0fd08dd84a56209b305d98328c114615b30bd98290c2c860a1b04359d372e87b7fdd0bb28599412ca1f8f0eff85ffc5a621ecf0577829bc807b1e553f4a5ff7616ee0ab70ebb825dc116e0cb7218e855943caa7e950b5b5af763eba0c8d334882232a7bb1ebd0eba58f763b121e33041a858d4f8220b77040d8286c3c365ded0b3082acc2b6617b3384e87dcc17e609b306858dcdc52216edd840083234eeba1f413088876aa8dbb1f5d04099c374a5620ca304518290c2c8664dd061582acc3b56081b3a6ec78f43e860992b26ec7d74191a088d0eba87df445a20bcab86ec2f842ba21f73067982acc2b661dab0b159dd7610021f5d06468223477821f410f1e857443efa535d8b798c59c1145435da52e82ddcbabb671d0fd09157415660a0b2d30925728abb0c2b0fb591ca4778279eca4aec76ac65d608010fae8dfac3e821e3d0ae8833cc2de615b30bd9858ac2dd6088d0fbe8228a94bb08010ec487d74102615690b309c274a5620ca304519e674973a0ab3065985b2c3b56081b26c88760417127b9d0f5e8ff8c3c7a088d0fa1858ac1326165539b85ee76100227d10f108dcc2973b08010ec487dcc17e60c2b354e827442ba20a89044687aa41a420bc918705e6763eba419d0646822343d7a1f7d14799d272833b0c2b0b15878ac156615b30ed9832cc9b220cf304059ef442ba16a9d8ec4825cc3ee60bf30f658574415121e350bdc82f241421749d840087d7419661dab0ec0878f416e21ebd1b985c27666360c8d0615858ac156615b326c8833cc5241771d855b85d946335671d8fae8204ccd6252b10ef18328c11460a530b5e96232863b17650f3287adaba3b15eb05f582acc2b661dab040d833acf23b08a32c8ec7d7410260ac304618264c78421e3ca08ec22ac15564194af0ec84843e716e1d8eff82bb412ed761d8ab687b7aac3b156d330ec75b416ed461d8418830c4dc620d111a40528763a86504cb90ec304cb9da23912cf6508761826085b0b2d87c6c3d361f5b0fc382dec855215c8bc0ec550c1979581d86008237410b60a5b0f8d82a6c2e360b070f1d85ce43e7209990f4c832f42bb20a40bdf6c7ce415b272f0b5f6c2eb4135a0876b9f6c75b43f6d53ed8ea7822543d5d43ed8fda821d41a195ded840d8286c156615b30615826cc5ae2088cbcf6d6234114559edb8f882ed498a20b7b0b2887a6ca7a941ed8609879543ac67ba8b776c25b42f6d4eed8fb882292eddb0ac5046082262cddb62ed0fae51bb612da15debd76c55c413c61f0905a285c92e5db1f5d0af198bb63c060a030f1e5f3b683ca0896ae76c7e1c188e16470f8d82a6c2b36085b064d85b6c86e168ed8ec48204c3c6a6f6d04c987e5414aa0c4525545bdb62f4609e2a7b6c7c6c14767d10abb6dc034a8da0c53048a85e8c3bc615eb0ef587fac15661eb30bd9832cc1416174b06059d1d4a2da0ab7041389bc49f5a2d7104b685f3aa2db0c01046e8304c3aa20831042d8596c3e361e9b055d833ec2bf61f8705a382dec120e2c012a96589b62c860a79043c8346468221fe0a636c5c4416221594aa36d31e4c10a5baca236c76243ffe16150f1a87e5414aa0c4504648307415620a2905dc823129f5b080117cd83224a51216b120085eeb67452084eadd6c762410260c13205682adc104e1d9705e7833dce4aa5bd516008b8a4132616d304298578c2bd60beb0559856cc141608ab0555876ac2b9626f1365698ab43c6a1e1504649bad4153a0b9d0417875c45e7562ad8ec4823543f2a0a55217a5b2b63eba1fa304e6878f42f5a1e1d041785d74153a096d049685bd42f9d60ad8bd6820ba815b0c01046e8304c3aa20831042d8316c2cb61f1b044d87a6c3eb60abb067d857ec3f0e0b4704a382dec120e2c013c96954b610a6522d0f3a9d332f25b08013e66940b42eba0c810f6382a743f3a0b9d0ae48269c132a0bb50f2a8589c3ee26b310af582acc11560aab179d548b6182608530bce82d542f8674cd0bae9f6e4176a170510d89e934f0aa168d0ad2824a46319502d840087624f99a175d054e87e742b921dc904ca82ed43b2a1e5529e6878c4126250a5042b54f363eba08133ac691b3419ba1fa30ef1857ac17d61feb0559856cc2f660cb305058206c163615cb060589bc4132615d32ba68b5c45f362a05064451b36b11a44cd055987dac2bd617230ef18210c3b4664ccbe66c304c2e3a0cd338f885722e99b179d0be187d32c99b099531ac513363b12081306098282c10360b1b04648264c14aa16d30ae98214c153a171d0bae55d3618021d89046e8204c2e86588d0fd18778c2bd60beb0559856cc1416081b0ae587cac19d626f104c985b4c158609d30f1a828542c2a1e15046482ca4cc9a16750f3a82f3c3aa232a6b326c7ffc3d9a7c4cbd26c300411ba0819060c833dc3aa20831299883412f89b0c01046e8328c1086504d0ff48306419ee1f770ebc8754411765d310418541361826) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1601058087e243ece1e33372983374d3a60ca30fb5823ac19d60ab30f59856cc10960beb0af18335413aa1e650ab28a16c14f2162738298289ad3a748d320e99c38ce9c6535d0b685074e3cc24ad30fea8335413aa1e650ab287b442c4e0a270fb99e54c11e54ad38fae8204ca5a75c433169c294c3bc61deb05f585fac3d6615b30ed985f2c19d61e2b045187df46ce948d384098331ce7c653532e218284c18a60a5323948778c15660beb0ed58206c2b660ceb16b0945b4104d5353866a827542eca1e6505b2855942ac216270513831cc14e67953855987acc50b60c8b04258209c19321e550fdc9fa542f8d6e538fae97e4cc0a61e3d0ed582eac15661eb3044587e2c3ed6168b0b258228cb8260cd504ea8799416ca15650b1387d64144e0c990efc87ee4e0a70827201e85f1ac0a76aa31efd9184c6fd55f93a9c99ac4419460ceb0ad9859cc17d615e30fea85d9416ca1ed10ab054e4e3eba08432d89879842cc249930f1e876ac15661f730fb587b4411461fd52e095264e3eba08130f5e826f42d7a7b132b8987b442daa1dd50fea9a78c3bc63f190af5877ac17d617eb055987acc2b661db30af982a2c3f9608ab0555827cc2e9615cb0675878ac2eb208a3068687b4c3fea09cd0f5882cb43d8a6c3132ca55c4e19e615b305f5956f2f6275d1d2ade56c4e198e4d13052185a9c2f8e171106188216c3e361f8728895344e3eba1e3d0ed582acc18e61f6b04519704c2eca0b650ab05444e18260a430b5385f1c2e22461334f185b4c10a60d1d2fa15184e2eca7a138eb687b1ab42771e305af87b7c3c665fe33ff19178cd82679e2ae09d1ca4b1196c138fae832cc17660ab30bd9857acc02578138fae8dd843f420bb3335885eccc027086b2ade878f2ffc75aa32bf157f8e3eba0cdd29f19cf8cafc76b1106518f7ec3ed6706305598282cc5c573e3b8719b38aa7c745e33cf18204c196609b321b182acc2b661f430af59c7f28bc777633cf1cb5c4b3c71d6d05db5a78ec1067482a4f1c286c132571e38fae8204cbac61e8304c182b743c2615ff0f91878cc11d60ceb0f59856cc13d60beb372a9228aa5c71d6d0f3b58b8e10025a61295887d042ba16ce384099770ce9c71f5d040987df43e86088d04c9878ac14a67d7cb871c206c14360ab30ad9830ac3ed617ab27b1daf74114577638659826cc156615b30fb598d8ab6c737610fd0826cca56215b331b1d8f4419454363865999c8c13655d638fae944f49d8656a338319998ca2c67c1106519c2843ed65ec311685458e3eba081b050d82acc2b660c2b0bd582234bd861e3cb331c2004d8c67c11040d8286c156615b30615826cc191a088d0aba9a18ad8c7080106519c2847bf61f6b0aba82acc196668638ec087bd4dd8570638fae878cc194670a11efd87dac11d60ceb055987acc2b660cb30eb9857cc14161f0b0ec58292c13561dab0b858212c13d60beb32d1982f43c7965a38400827d43b0215e3372a87d0419820ac10fea8335413aa17650f32859e411725802ab51c210c984670a30f1996a8ec5466aa38fae87af42d7a437d064658a8e3eba08130f1e876ac15661f6b0f75857ac114658a30509997f2b147588d0ab29228e10c616e2b851c7d743bfe17ff0f8b9088cd6461e3d3991876ac2f5667238559856cc3ed60a1b3f615ac8ed1aa6c23045f5cc8e10021f5d0409878f458b61dab05d585eac3f560ab30f59856cc3b661f8b0615879ac16d60b8b050d832ac191a099304e682b0c3da617ad05df875b470420b770fa083304158270911db095ef284471643045f88144d847161d2fa15308e3eba0813066e9cf0c18461f430fbe8223418561e2b0559876cc103617eb04c98294c2c8616e30f67822fc3bfe17ff0f8b858742e225f42b9e1c204cd386088d2f61878ccbb8708a30475833ac3d6615b304f582fac2dc66e553ade5a70e1856162b0559856cc10360ceb3f61df04411455ec38b7a9bb0e2f5a0bbea761d1c0cbc861dff0bff87c5ca5867c11050d856cc13666142a961db50cf28608433c619a50c3eba08130fbe87d0c13265ded330e5e30e117e1f5d0b0e97d0cd1aa1e3d043585ecc17666142afa1c30c410b60c5b0b2d87c6c11361e9b0fad87e1c13b616fb0483821342eba1f9d0be69ad842b916d438fae8314cb2867943062197944ac397943a4a18328ab287414334a1c228c92871f6b0559832ccc2872d71330e5050e1986516d0b975790e10021f5d0f199b10c19ba53290fbe8578c3bd617eb0f59876cc2f961e2b0686875043ae95c4399589e7b2d8871f5d04099820ce9060a1325948cbc4a08668438f1e96234b3921daaa821c20043eba08131bf58aac42d7a0a4304de8778c2bd61deb05f585facba3a0ab30f59856cc3b660cb30af982a2c3c961fcb045582aac2e960acb0ae5833ac3c562d713e188273411463421068687b4c2c421d810ffa85d6412820b2d2541996543d8a4c30a541c762485064c310478916a285071d890622833c42d8a0b890f8a5d20e3eba081304c991ca415661dab3312878f43bc62cd11e105820e3eba081b050d82acc2b661f6b0af585eac6d520ca2a381c7f54106a0cd504ea966f4cc3a15650f3282d94da065d038eb685b9ada0708010fae96ff419461f6b0475833ac15661eb30ad9875cc2be60a0b0f8582a2c3b160a4b04d5876ac2e16084b0535827ac2c560beb335e828043c821d4104a0855042cf20d0d045c9600c3c7a1f590bde82e8c8b7958038ec487d7410261fff066e833d42dea3903057885b8c10a208630b298284c14521e9d205e56ff610021f5d0421977f43a821ebd235e8bbcc14555dfdb5de947f4ba3a08c30561997f63eba08132ade878f42f5615b338fec286c82f951fd840087d7410266d7d066e8310c2d7a0a4321be99af41402637d04c98306c2c361eb30ed982dcc2d16164b05b585e2c3eb209c3045c823e43bf2283b064882ca41062085b062d8296c3e36089b054d87d6c1a7608bb0f1d85724fa2227910eb6825dc196e16b90b4a85de2c6fb) (ReplayFast.packedGroup 6 0x1fe505da507ae19127aeb054457bae19b24c8ab775c3224151208b139759ebacbf120a6ebd75c20043b120ab10b588c312e5d71d890ee485a54123a0d110464834a42ae209db05778226c3caa157b05da563ae10021d890bb88d812e1d73a050ec0543ae2f5a1dbeb075c207c2cda1e9ebfb5c5eb42dad5f6b869087602ded7756b2d308282c3c160ab30ad9830ac3ed617ab21f952dae2c6a7c11040d8286c156615b30fb9826cc6ec209d0bab5d732c13a1556bbcb5995aed7e60c433bb15e5ae5ae2566aacb5c30ac2c5669c30559856cc3b56081b067596472bcd70801054483234198230f2ab35c2004191a088d0aba97f82b4d70cf51f605a9ae19ea1e3ca535c300419361e3b0f83829043d325e1cae35c23743eb60cdb0f8d82a6c14761f071090978742e72099934585c1ae10021d890fff832041502168105b085d843ec208e10ba482b1c3b8e09270f9382e9c10ce16670eb38580416027d2b044283214150a1e85051a85f54104e17c7066387ba4ae561f673055834d4116a0ae50f6398be411ba0c1305d69ba5414325ced0b53916342e220a9b061887c1c10b60c5b0f8d8226c157608bb0fbc8750c2a860853065e85b643b861d510b82582aec7160c1328b68564c3d2a71f1250e85a9aae5716e525799e7c41062095123185acae182608532bd487a543aaa658b0ae45f4ae107240cb3915878cc17aa16353e0887d9c103616e5055987dcc3f161ed1066387e14b3aa662b0618820c43ca241550b53598ae10b64af30f8d85f1c160e57730fdc5c8aeb7961ead317c950acf42675cb066398e2c2ada5af2aa15c7d7418ca1eb5057285b94ac0a1ec70fb39d72cdd2a4df306638778c17d615b306759c95419465bd504de9ab2ab797158505c28209c2f8e4b8b30fa9ca2c1566540b0fb58290c194575cb8fae8dd442cc21f730479833cc2de66b112e6582acc3d6615b30bd9856b43f961dab040d85f2c2c5616eb04519647495956acbb0ea9710a959762cb066e87af45ec162cb8fae878f43efa3d60ae65c7dcc19e616f3358882acc2b6617b30ed5858ac2dd64f62a465d4ca43eba74e30fbe9c28281970c690b7487ba43b6a17350b5a826d446421ec7066387d6c11b60cdb0b6d87b443e36089b054d8566c3ee60cf30b799ac44147617470f838591c156615b30bd9876ac10360beb0b759f04451c208a3041385d0c8495664b8fb8832228c971f5d040985d94a4961e3d0fa190e2aa4971f5d0b5e87b8a84971f5d046e87ab43aba684b0f1e82af43d7a0cbd13e89602c194d684b846e8204c18260b7d0fa1832f413260c5325c58294c10a617c70b71820cc13321f670bf187ce297170b1531858590cd9e1638bb92a8b00287170993052987b8abb170b630fd25b62e2b820a40a6c5d742c2e71758b8bd99562e17662d70b2c5c30041a2245f30ee887a6493e1498b856c85b64aa15518b8ab883222c31767d10bf35062e10461e3b05439df82dd1708dd0f1d87c1cd9ea0938b345c56ec2f7616450be256a2e95e61dd0b545cd0847f36628ab945cd0847f3661f4b145c20043eba1de905f4934a2d917156905845322e3caa1da4ba45c7954f416660ab245d73b45801448b844b9222ca116688b841a91c2a911717090fea82222a1170bf30ff98202c156615b30ed9876ac19d61e2b21f959c2e96160c12a385c58d4f822081b11f19f3b296170b1d068e8fa442b91630b8b21829e286171569105883222ba170c01046e827643db2550bbd79832f2ca1708dd0acc87664dfe60cbcb485c20043eba1fb5043a8267c53f20d0cbf05d582c10015e0b8b10825043b014e0b8610828841149560bbb7683312cc1709f10f2a8ed72f41709f1066c9b2242b914a0b846e87ef43cfa1f38b105cdd84ea21420b8fae85594d3c60cdd15588590cb885540b84098264c58b679c8bc05c7ffc3a7d580b8b6c8f502d0171f5d040985a8c3dc5500b8b059802e3d660b72a005c214c18c61fc4aff9c203481e16ff3860085a6c12760a410aec85ce28fe70c130fe985f4c11996bf38409826cc86c615b305619278a87e74f6306515f7ce1026081b058d8e6929be717a30fd19710aabe71f1132f9c22741a5145f3852d832ec3af61dd10abc82814176951f3864199402c3e71699044a85f12fde717112579830c2dde70c6d0b5f53bce3ada1fbebb79c214c9eda1f86b379c22542d320bc4bd79c2e6414815af38506926cad5e721210b9c52bce10b6581d0f8d82c1c424142f38abe832f2f9e71e910b488270ad9e708010ec487ffc2a920b4905eb878042e021789052497dcca1e7096d0bab583ceff660812a079c7c6c160d7f73847682cdabee75b7337b9c55b4166d4f738652833543e495773850c97872cee716610ab485c22f6e71665069256dce3eba081337d99e1cca5a608130fea85d9416ca15652539857ac3bd60beb0bf59747415661eb30ad9876cc3ae6081b0ab9833cc19d61e7304519d38c19861f430ab083144132662710f68529ce102616e30529951cc13261f430451823ac3d6609eb0431551ce10360ab30f758218af0e71f5d0f1e876ac15661f6b04519704c2eca55b2bfd9da78c14266732b7d9c7d7419461f6b0475833ac15661eb30ad9876ac2f96162b0f1e996cc2eca08970eba834342dea1e6d056b556ce3ada0896b2d9c7d7410260cdd2e2198b4c556149b38fae8304ce86617e50ff282054182a09270efb857bc163e171f054f87a7c176a1e3304bd855ec3af61f1b044d82a6c3f760b07045d878ec8e6678b3066e934caf167081334f18284cce6660b32f2195f8ac167084335518290c3fde164f0bbc9e04c2e220be6b399da10c3eb94733846e85d943cca15652919856dc2cde0caf065e9958413b215f10ed2534ce11ba081305be832f4a4662e092e2191ca415660a0b15588210c14a616430ff78778c2c9e17eb0bbc876cc2e221e2b05f3969846ec26edd338e548ce2eca1e650ab2856dc2cde0caf3e6099582e86708010ec487d74b42617610fb0823843b8e1f2705338599c3ace))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b060d8286c2c361e1b055987acc2b661db30bd982fcc3f160c2b0b25820ac136617ab0bc58342c15120c890b588230419620b410660963ac11920c8d0f86832a42ae20ccd0f1187fd4e70a16793fb5833f43f0a38813075855b411ce1dff0f6f85dfc3f1e17ff0f679bbac2e5d43478fc29711c3e660d330b999151c3d3e6547bf9d9f41a8a8f0c0106099b91cec8e0ae10b708272412ce17670fe8927ac10a56e478f6f9fcecfc0d7647a6239691c2efe4647bf9d90e1af48f1e510fa65691ee48e17373f9d9fdaae48f467b3f9d9701ca1d6527b06095711ec88e156d2623c77fce88f7f3b2a23c5eb4137d6447a423855b411ce17ad3f9d8569a908f7f070eea89bc414160d0b055985ecc2bd61e1b28438d3b42ada1e9f0f6f85cdc2ada53871a7687e3aa70f7d870af185dfa870f17ad055f5f61e1802161d38439961c3ca26c8705205961e1802081306099b21c148208312dea9c95410b60c5b0bae87c6c11361f9d0bce87d6c1a760b0704ed8572410a60b11062997d0c1326084315608e4f4aaf56c878b8d8326c3e360a9b042d87b6c15f61607066d8311cea7570878af185ffaa10f156d0af1822fa810f17ad0f1f5fc1eee0e156d0b9b92becfed5770786008304ce60e0bed0bf685c3c2cbe5d070bae5cc1e8a0e156d0f4f92becfa0f17ad040f5741e2c0e09070f8d87a6c2e36165b1c455141ee20e156d0bd6822fc95f61e3eb883d481c2ada1edf257d9f81e2f5a1f9eaf03c5c4416856e078fe88216c18b61f1b044d87d6c2bf61f870b7d82d34ce160b8ca903db01c2ada1f8f257d9701e2f5a1e0eb603c300411ba47fb049e85cf42ada17ff319d94aec2f5a085b052d876fc3e360a9b381885c6c19de7385052087b64831547fbadfd823e4b5f55bfb860994aecb7aa7255042d8316c3e36089b0fad8276c2c3a17ad0ab69abec2eba4a0105df87e742f3a15c904298772416226b612fa1822c43a860a8920e887b3acdf7083106188294464515afb8ab69abeee4aa74faa57dc578c2bd61feb17cd82acc2f660cb305058302ca97574fb860096f54a576085b062d87c6c1136171b0fad834ec160e09db04a3829043ca2557b0fae8304c2c3a175d0fce85e742b9208530ee482c4418a65f4323668210c19ba3ff90aba8c45aaaf708dd060985cbc2c3a175d0fce85e742b92085305889ad84be8617cd0ea18250c15720cbd05ec989ea8cf70c130f99834cc2e661f8f0bff949eee4aa0852b13dc2c44163a1fd1042d8316c2cb61f1b044d87a6c157616fb0483834148fc2094d0bae541ee19361e3b0f839787442425beb0b9c53eee17e60c2b2f3555eee163a0d1d0ae48214c3aaa21b11518899d2e77708dd06098268c2b4617ff059785b3cc676458d063782a6c19ca17bb30f9566ee3f0e5ced0f8d9eeb2e3770ccd057a82232c3770c130ea882e742eba0b1d068e8572410a61d55105585f0c43627854b55dc200414f21741043c54aee18620831215dc794482a97cbba2f9972ee15361e3b265dc7c1ccc3574bb8bd6856faa97758eb0644592ee2e360c9b0f8d82a6c10b61edb057d8581c19b60c47369d5fcee2bc615eb0ff58be6c156617b306598282c181658eb1eb25acee199a690b2e8e937cc3bc5633b97048966c6df232f13d755b4ee5802161d3a9dc5d743f3a15c9058887f44d6c2154d0be691f82e2771f852b1d544ee2bd61feb294482acc2f660a6906598302c9f59563b8fff968ec3dd21d3ebd1dc2ae43c095a3b8ecf87ffc3a7e173f0eb687a9c19ae16a70ff7854fc3e7e576d04b68235cd07617b72ded9ba52d0771fb70bd6823943c7e156f0fb88578c2bd61feb055985ecc19660a0b06058b5c47ac95bdbb7ad9ab6c98f260852ba68578c10021f5d0409857ac3bd60beb0ff582acc3d6615b30bd9832cc1416081b0b858322c3d5615cb06758302c4de209930b9193eb4137a1541223682262d5b708010bd18778c2bd617eb0ff582acc3b6617b306598282c3ce60c0b137893eb42a821d610610828843e120ab10ea2975a411ca156eb7add33d42f4609150ef1857ac3bd60beb055987acc2b660a0b3bfa54d6e3b1208130fff8264c18aa16c30b919256c2c2a0a430f1a9f7cc1152535504ce5256e3b1208b90f21987d4d8c2341904d48574adcb717e50ff2830542b9e73eb0b275196e3aa24b30bd2dc23b43bfd5a5b8559832cc41614a5b8ed58206cb239525b8609877dc2e1e0b8f3b795716e3f8608ccb62dc328c98b7545b04095d16ea0b6785aaa2dd416c6f7d645b868282cd43e09785b840987dccd6220ab30b21938a2a0b71f5d04518328c3e867950afcdc286c3c3615b30bd9826cc1a16439aa3cdc5744873609d0adcdc5eac10d615b30bd98782c1766439b8400876242fc20be12fe85366e10021d890bd5821ac2b6617b30f0582ecc933708c9149087602a3371dab0bd5821ac156615b30bd982fcc3c160bb320f559a6e2ba209d10bf082f84a0616a9b8fff94a6c99361e5ea94dc7ffccdda78910b7f82ddc19da163ea64dc5b7c3b6e0d03218d5926e18260b3304998214ab1370801054483224f5d61e2134048282a813722df05845fc6e2eca0bad19755bc6e2eca0d0334855dc6e141a29b6ab8dc76241416160b055987acc3ee60bf305b982744ea360c88a18dc33b4133d7d1b840087d742bd268d90bc75d46e19520c50aa8ddb2a42bc6451b8ec4877ac5f361eb30be482b2c3e29511b857b82914eee220dd26ec85bdc19b21da50f388cbe2cc3708dd0b4c8ff443e720939065e8336410fa668ab10dc23742d323fd1049c832f419b2156333455506ebf4208f6b20dc75b43e6d441b860082374afd6401b05205206eac620bbab80dc7a142cc2448ab00dc5bf42e71401b856c85944dd1617390b7e85c12efd70895371455fae3d321e110fbc51fae2b322b80bdf5c8a9c16995beb86009262c11b94beb8f7e82e92e7d70c010ea8820c410b60c5b0f8d8226c2e360abb045d87814b3d60ad90520567ae3d321e110abc527aefc02085ab8f5c304c2fca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eed04eb85c3c183e165f292b830cc3e66177f17049a7dc5ae249f6b4fbd191c93ef1d6d053b5c7deedee1ee5068f8227c3f0a72b716009fe5c80ad76f7b89b830cc3e6a1eb50ada87ccc1a661733263b9a3dc2cae1e9f17048b5c4d9ef1d6d0adb533de3f0e164736c087c6c2b36085b0b6d99bead1ef72b727db971dca4ee2e0916b8989dc996e08dd060996754a576085b062d8296c3e36089b054d85c6c2bf609870b7d87a1c150e45770ec182e0c2f060b3d305b515de11ba08231600824f42e7a0a8320c587ce41802082305ae85574f4ee0a410f2882b6415425c5abd3bc3004104609110f4c82f04eaad52778eff919eac4ef0c130ebb825dc10a55c77841b878dc58014c77860998cdcfd6e16970b2b8755c106e1e37042987e1c3e36085b295d501de3e361e9b0b8d8596cad6d4fb786008237418260a750b3a879d42bde175f056f854f410a61f8704238591c3e36089b0acd82bec2d0e1dfb0b6d946dc163a095d0ae485544169951b7841182e34bc0e1d8cbf5bd1adc3d3e1d6d2d1b53ade3b326a890f9c55adeb0ae0c00b35bc7ec42f8146b786099b2dc2ebe0adf04299cade3f0e16470f8d8566c10b616db12c55b2dee96e4cb78f479496ae96f08dd06099acdc3b060b830bc187e0c167a1dff239b982dea576085b0f8d85c6c3ef615fb0aae879b4f48e4326a39bc25dcab4e465b04975acdee4aa2c010eb69691c3aed633785878287c14be725511805b4de2f6608c33f285d4de15361e3b05438208c3f0a7d11059c85b9415057137bfcb97d5aa26f1f85221b584de15da1e9ea09bc2234acd66a6aaf1bc5a542af16e37840087d74199a596b3f13955acb4d6088cad1bd951c2b6d6a378eb685eda946f73ed060082374a86e08190e9e87cf4116e0aed05729755aa86f4d570eb69e35a886f0c01046e8304ca5765bd5392a8216c18b6165b0f8d8226c3d36171b05cd87d6c1a761e7b0fbd857ec160e0b470ecd8276c1176167b0b7d8251c16f64697336b85d74dcae179d0fce832f410a615c904ca82c44b1ae168904c4856c491aa0bb50520943c43ea966d7846e8304c3cba0d1d058e95a5c10a615c90b5c85d544cea21b1369887a242d120cbd04889035c176978d785db93d9ab1af0b1d3c13834a291af1ec7057687d9aa1af0b3705768225a81af303131b085652beaf156d3bab93d5e3ada0976bbabc300411ba6d57040c8265c3bee170f0e9e87cf4116e1f8505728283cbaaf358b20c55b55eaaae4d578eb6875daeaaf0b4304265555eb3c60c013f2b8255c2b6e1f85057287fbce3d6097b2a2b82deafcaf6a572f2bc75b4192d6e57860985d742f3a1f9d0429857241622782730935a95ee4ae153f242b5c95e90ae525786008304c17da17ed0bae87e142c0e09072a2bc7c6c3d36171b0b2d9615e10625df106185215e3f0a1d6d302b5415e15ca3fd0b02bd3d9c3f6d40578eb6826daff2f0a0939cb87b943cae15f70f778307c1a3e089f0fc293d9c2fdd4b97ad70832f2e72f79970f4b827dc121e0d0f05478263c2b1e6af10ab69965e2f1e1e333e8d5e65ee32e499734cbc55b42bfd49978f1999512e32f6c9705638771c124e1f2705d38599c3ace6d670b5355a5e18261e5d2bdd51a5e180215510f2890aec2b920a41058e9e09c1a521dc1129485d72d92f1f5d040996c5c147a08930b1b830fc912e68978ab682ffa912f1e3334058d3942bd61feb17cd82acc2f660cb305058302c4de20c892c759d2eab62f156d228b82fbc17be083f051f8203c3eae159f0fc293d9c13bd751785888325414e23f5ca28bd785c3dda15d705878287c14be0c7f04bf87e149ece093eaf0bd905cb42e4617250b85fdc13de4816a30bc5a5c2cae4816ad0bc7e3c3d3e4816a50bc78cc521250a73f9d90e1c2f5a16d70edf87e7c3c1e081f31d35905e106e1d5f0eff878cc52127446a40bd939c3b420c6126f399f9c2f6a0b57062f8237c3f0a4f670ecf59f9e10021d8104d9856cc14367c11170487b7c2e6e17ff0bbf87e149ece08bea6f3c20041826098105188755c13ae1e37059b9a22c3f0a08d72a7382b5cb7aa7255295d82e7410b6175d0f8d83474163a1f5b0afd82d1c10a615c930dd855442eaa2255133a87a34155a7beaaa73c28b4eecd64e7a8539a39c166e688b11cd5a39eaece17b505ab8317c11be16df0f199569cb9a24f678bd69dd9e2c3a5666abb3d959ceace63673f9d90e1c2f5a16d70edf87e7cc74d63678f6f85cdc2ffe177f36b3c5eb42c3a5966bab3c78ccd04e6ec2b2b3c2004140216412ee35659e3f0a5666b4b3c2374a576458d042d82a6c3e361f07055d832f43bb20bc30b825599e180208dd06099b21cb7aa59d5392a94aec2eba085b062d87e742f3a1f1b044d8214c17361e5b0fad82c1c13b6083b0b7d8251c2b92099505889ad84be8661270638829c43a860cbd052082164101a3fd10aec8794411ca460cb1d3c78ccfe7655a726d387614c1594da7b25d85874cb4d55a7847c9f202cb4f0c010fae8237418265bd5392a94aec2eba085b062d87e742f3a1f1b044d8214c17361f5b05838276c2df609470629857243b920995058891b341a526127066e822c418e217cd065e98f84148222550f3882b64bfe550a78ecf822fc11ae1e333f9d9021ade4f171b04cd949843e36159b042d825ec3b0e088706189b89c3c520bb4b193c7954b44d4327860082904181a63310f2e87532ea4f0cd90f2a82e92ca4f16e535795149e1a760abb3d1d5649e197a09d92ec55249e13b20cbcb893c766414c60824b093ca2c41286084cbf13c3334b2d671bab713c237442426af32f0e87a9413b242f30ff15689e18265bd5392a820c4b3da085b0f8d87d6c19f615fb0b469d33410a6099506698b29af04f0b1d0b149ad82d04f16353e088206c14361e1b0559856cc2f660bf304d98d3441a1654bab3e3c56d4580249eb0fe856f1e160e0cbcb5e3c25b4107d4bc78ed585eac156615b305f98782c53355dc78400876243eba0a0d21a3830cc3c661ed505ea858d4f822) (ReplayFast.packedGroup 6 0xcbca59fc7ffc116a0cb5055a9d4fc3a7d7d3f854d974fe19366d3f8f1d87c1cfa3d753fa01f94aec10b60c5b052d87c6c11360a9b0b8d87d6c187615fb05838261c2b0e167b0b7d878ec2fc60c01046e8304c10467ef32e0f97874ca4e7d1f0ffe832f43fb24a0b0ecc875f43ca20aa132ef8564c132a1fc306718572418ba08cca01fdfbcca57608dd06098216c18b60a5b0f8d8226c15360b070b3d85bec3d0e1e3b05c388484bc3a1fe30ee2855f411a64c6d34ef5977e2b2a4c6d049482132b3bf0c9d30935a77e10460b4305e687734109961df842d8596c3e361e9b0fc382decedbf649b05da55b7e3e3a6126b36fc7ffc110a0c850542828d42faa162f0fa799c7cb9bd42df847482da42b915cdf846e9cd7c2e6a0cb5047482da42b921f5b046d8336cb8d61f1b044d82a6c14761f3b0b5d8326c3e0e441b3e8f87ef496aa15fd0b7e8ff4412f20904b9afde02c2e227c5f0f9a82ad4da3e495eb6afc20042f461de30ef587acc13e6174b3cca825043d61495f8411875443ba25a8b042d8316c14b6581d0f8d8226c15360abb0583822ec3c760a8730279106c94160a8304bc8ff42f8bf4c9f3ccf87544180208dd0fff87744b516085b062d8296c2cb6581d0b7f87c6c11360a9b0f4d834ec15760b070ecd822ec3c760b7b302782ed4112a1e79121882ebc7fa20ad9065e8290418fa17c12e0793bbc3f621676bccfc304c126a1d5505aa94c7c15361e3b214f8774410b60c5b0f8d8226c3eb61f8704ed8251c2b9208530ea18327415a61fcd069450a7e180216510b029c3c414814c9f860985c6c19361f1b054d8216c3e76097b066d8311c3ba209510ae485a54176a0b5505028214c3a861778b38fc7ffc2dca0ae5067285bfc2cee521f05d754c7e14b60cdb06239acaafa3f17392df587ce2da3f0c9b231882a6c19927f70b28fc7ba4a9de0cd7049f85a9c173e1f3f046b8283c3fde173f0a9f85fbc3d4e621f063285b94117e1e330572833943f6e1eaf290fd703c9ddd621f841c87e142ada441eae0fc326c3c761f0735799742cbc39641f8f2a93042883f08bf0f1999fbc2ade5fef0f2285594e4aa2c013b779c4eabfdf1eaf31f798e2ce7de176539f659fbe3cca725516009d7bc3c8a63ef39f7dcfb414124816b1f7c3214150a1fcf0ea79e7bca7da5cbabaf7c7abcb81e4eef39f6517be18b249eebcf7c296cfee227910618527be18020c9b0f1d9ba2c12720b7d0f4c962c42eb14eef96b898ceaeddf0c13064282a143f9e1d4f0f2a83364b3da1e950b4a9b22410a67f710ae482a6c10ba1e3b37aa553be180208dd369783194c75e0841062082cc42e621f31056485b24146e0d370fc29c5bc2e6e17650ab287994192e1f97062b9ab3c2ab61d5b0bad87c6c11361e9b0fdd82c1c1776093b2cb7938c41979596f846e876648cc21f38b8b7c7ccc15da0c970b328259418ae1f972dd782a6c3af60c473837949bc11061d9938939206c3e71526f846e832f4160e17070f8d8226c3b76087b2c3785e94176a0a953f08561be182609350aaa9002ae0df0c1304ec82d8c2e061fa50fdd87c6c14761d87069c87f8c18c61dc53db056ebe11ba17bb063d87c1ce24e5926b1d7d86bc164e1df70af7966bc3d3e1765367b556be197a09d925f585ce2f35f4eb7046e566be3e661f8538f5825ec80ee0b7ab0d7dbabc2ada1dff0bb293d5add5f66af0ab685ffc2eca4d56b357d0abc3e660c012957998bc15c216e133e354abe2efe176524fb50abe995e1fa70b878597ca4ad4caf8eb69e2bc116e0bb704e39b59af15f17650fc29d8748a9e4f670ab687e3ac15f1fa50ed282f8c2fc60935069c9206c2f89572f85b082b1c3b8e09270f9382e9c2cce1d673e9798cbe2eca432f8ab687d9afa5f1ec73317944dada5f1d893d1782d842e920ac70ee38249c3e4e0ba70b338759cbc5e0885064282a14ba1d5e2fbb1787e14cc5e4a36bb17c2824e72e662f8ada9cadc58017a2f86009cb3c8f1e0a31059885cc43e620ac90b648795c2bae0a37069b91f3c18661eb50ada87ccc1a661733160085cdc3f0e1f1b0aad8b824af9e2d710ac48325aaf9f454735678325a8f9f156d0b9b878cccb9e1f85389b82a142b2e171106188296c15360b5b35678a424192d65cf8fc292b3c190a0a8505cb8565c3aa217110fe88316c14b6089b054d82eec16b66acf064b98cec3f2e0ce533795ab3e15ca1588a567dfe5cbcad72cf860085e043f020ae10b7087b8413c21ec904e485b1c1a4e17a704b385d9ccf8e1f850fe88216c18b60a5b0b2d87c6c11360a9b0f4d857ec160e1f87045d85bec3c7609073a2787f1c150a694f06139953c2ada08e70f199f204fc9d654fbca79153e2ada08e6bca7c78cc5c12414eb4a7d793c11ce1e3317049a93c829f2d713f27c75b4138d5e4f846e88484ca4e16e50f9c85b64197a1d7d250585e32d49f0c130f199d33410a60d1d0bae82e743ada15a73f9d8271ae89f08dd06099c13c10a6578f065e85e742b861f4cb827c34743a861f8cb027c2374af1e0cbd0b6c87814c8b60d35300d55e3e2a86099905bc51e3e180208dd29fb82214190a0a85051a9663c14ea16750f3a857bc2cbe175f056f82f3c50a21d5137035663e180208dd3b4787fa410321df70b87874f43e7a0cf73a9b91632ed1f08dd06099103cf91e1d830bc18be4418620c5b044d85bec2c3a1f8cbe47d4c3c11ba0c133987966ecba1e1e37044f825fc127a173d0ec982e4c165e16cf22c682a6c19361e3b0543855b41802082339dd82a0cc4ee0ae53df69062ae61f6e5b060954c3e2ada0c133a879b96cba1f59bb16009343e886e4f66ba87c300411ba0c13041185e4c3c6e093d0b9e8764c172617ff059785b3cb37659d522c682a6c19360a8705419483c15b20a410f4c9883c3e71520fa0c59883e15ca627716b89703e19660bb3055985ecc2bd6086b39765103e18260bed0bf687fb42cfe1d7f051785d3c2e2208dd0ea887f4410b60c5b0f8d8226c2bf60b070b7d87d343f1a0bc33c0e54fdee3ee))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaca1046785e15cd420aed0f3b8f51419aa1d650b32aea83cd4315ff4d5082b95a942aaa116006ea8617f2daa1b63087d6335431e770bb29635355431f8706238291c3e360a9b0f4d828ec3e761f070b9d85ae4efd617af0ab2875b4f9021e76d650c7e1529423d450f3bad286c716d4a1a21b82cfb29430cd504ea9aaeca1a1c4a18fff9947c11fe0aff04338319c17ae17d704478587c3c3e095f0bdf87efccdbe1f85060087ffcfafe16ff0f1990dfd7a421735057490b7c2cee1f5b046d8336c15b617650f8d8226c15361e9b17048216c2d760c9b0b9d8b5c4ab4e1d3f0b17875442fa209110b888290415724a48de90c304c3ffea541050a82ad4126a91210b3b85d945c122d712ad3874fc2c5e4cf7295d8216c3e360d3b277782ebc152a0895042982ae42f86465ac890c7ffd16820baf0ab29acec5c121d3f267b94aec10b60c5b052d87c6c11360a9b0b8d82e6c3eb617db061d834ec157609bb0fdd87dec2bf617fb05838561c168e167b0b7d8201c3d0e0b5b0f1d829141802c8215c10857242d2a092904ca858a42b1215f105f8829042b9a177532ef830b494163e50dc10c554413e20869052e831749161c8218600823743ffe0b6f1714a5705af8215c90aa8bd30412721739053e832f42dfa09fd046685ea42b1216a136c575f063ffe169504ca87d3c3eba08130609933dc10a616d321058264c121a17a30b21986843bc615eb0ef582fac15661eb30ad98762c3b56157304258346c19d61e3d313685c8c19860cb8cae0c204c18261fff0e9f933dca576085b062d8296c3e36089b054d87d6c2fb60c3b069d82aec3ef615fb058382d1c1076167b05ad878ed35821dc90b4a826543e9e08530b698264c2f4616430ef18cbbc3bd61eb30f5582873358308dd060987ffc2b9215517a60890c4127217390b178286414fa0b95065e82df42dfa09fd5440823343d2a0a5d04297d30610261fff062cadd0418a61e9504c982ae43f2a15e30af5877ac17d60ab30f59856cc3ae61d8b052587d2c13560b1b04b58572c19d608a529ad879c42c5e0869058282a742e867df2dba0c300411ba0c1304298565414ba581d3698821a42bfa0b8120f07ad06919657e33551983cb16831fff054a832543a7e0c13267b94aec10a6085b062d87c6c11361f5b0ecd857242aa20a5d369885664122217b10bba85f034a83ba010f9aae404141208dd0fffa36043a7e52bb042d8316c14b6165b0f8d8226c15361e9b0b8d82e6c3eb60c3b069d82aec13761fbb0afd8281c160e1d9b04ed820ec11760bbb0b7d82d6c3c7608c74b40a4c0416de16450b1785ae43ccaab8105d78b8a53082fc41282ba0a041979fc41860087ffc14321e392c0e87d3c2c2ad44105c0a0a0410b1d441846e8204c182608230fec9055417fa08031960b3e0330830c01046e8204c18261fff0411824e42e720a19053e92d542dfa09fd444087d3c10b216150ae0827059f0315895dc0823343b5215c90ee4834a4dabe0b5304c985b4c1165bb8186098774c2f5208ad0b2e6ae06180208dd060991facf35e0a41065e857643ca2080d0b9c85a842dfa1df10f78823343ba6165ce6c0c2a6c3d758d818fff874fc3ffe52bb042d8316c14b6165b0f8d8226c15361e9b0b8d82e6c3eb60d3b055d826ec3f7615fb05838766c107608bb05dd85bec16b61e3b0463a4c042c5e16b94b4082dbc3cca2e09694065a0611baa4010522956bc11bada81053e9362bb5030c01046e87ce412720c7d0f6c8290482aa66b6e940c7ffc16de164505cab720505030abd37799e354d661dc81860082374197a0b7d1fe8828651102a88123f5829043ca2080d0aec85a842d121ef10fe2857243b9a7516d440c7ffd9e020baec440c300411ba0c130411967ac2e22581d052085de42dfa09fd0f288750c119a1dd3045973c0610020c010fff87d3c10b216410ae0876042b121e713d3087e8c14861de3180b95f8c18da15eb0b0685afc1566411cc980c23743aa26d3f6e80832f4178615fd0b827740611ba0c13041187ef414fa0c7d220d824e415720ad9232d905542f86084d05a9822cb720308dd0fff859dc2eca2e0916b89569c3a7e162f0ea891634a5760a9b042d8326c3c7615bb0bdd87c1c3e366d3f5b009a59c19b22440db00c7ffc2c8aa601277782ebb4c0308dd310d9e6bcd1624526dd00c7ffd2802176517048b5c4ab4e1d3f0b179c7c4e43a52bb0f8e8216c18b61f1b044d87d6c13b615c905889d45c1a520baf0458944ec978e72ecca00c7ffd50021676d200c5e6c3e0e08dd15c0995843b3215f10f2892e5b50031fff0e9f933dca576085b062d8296c2cb61f1b044d82a6c3d36171b05cd87d6c1a7615fb050382c1c130e09db041d822ec2df6094705ad878ec16f60bb53aff831b4dafd75ff846e8304c104616b92fbf9abfc162242bb20aa908742b921ef10ac987ea482622cb10fe1832f43e9a09430ac687f3415a56aff846e903fc89fe15c90aa882ea43f5241313a7f95b7c197974ff86008ff4459626d8aa27fc2374b3be0c9d065e834a47fa21db10ad88216281ff421d05d8997cabeff0c01046e8304c2e22581d2cf595e3c2ef24b5505208750c13fa1e5123f98214a86ff0c65338f5f5fe967e16e5373f5b5fe180208dd0ea89c7c4e43a0b550ae482c44b3be0c9d0b2e832f41a5216890ad88b2c414816e7f8fff956fc18d20ae9216f859dc3eb60cdb056d87c6c15361e9b051d87c1cb83e507b2f0e88484d5e60b6f0b179942c8e7e0b950b3282ebc3e9e16152bdf8b5c419662fa13b6882acc3c466d28abdfc7ffcc77e1e353e088206c1566086d05f99992c2d7d63bf8f658572c156615b306598282c3fe641eaaadfc30041046780b267b9fbccc93652bb042d8316c14b661df0f8d8226c1536171b061d879ec2bf60b0704c385bec3d0e1e3b05c39707ca0f62121357997874d17e1e510aec82a848fe61fc30faa87ea4119968bf86008237418260a410fec9055417820b990ffe87f8cd3be3e510fa9821328e7f08dd2535826642bb2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bedd68ecb4525a2156d79687ab46120a0c910ba194d746ea1f2d1e8a887e3b65a3156d68a887b7b25a308dd060987ab5aca20c0306819e2443b5617ab043582acc2b6617b30fb982fcc185680e10f0582ecc13a215d15ff0831942cca0c910af090e6da1a20b830497856145d21d0d1e2a8a83442ada172ed068c5614ba7e0a9b066d8576c3af61efb05fd8781c188e154763a885dfc15de23211600879555aa1c7518f998304de6a20bed0bf687fb4169a0b8d047a825d41619f351860988c855aa2093505aa879543aaa08530f978313c2b92171d06318d9435aa31d8905da9e09c2b924ae10594879c411920bc933b97154618260c150ae787a7c2cde15857428b3604c83dc95184648284419520b413645745461a06a650c8a8f1945b321e1518f6a82f54106a7c112ee88286c3c3615b30bd9826cc1a1620b123cd7d9465c1220b16b4875946a1168fe15ff0b7b834ca30bad6b4871946f122086b1360b5e4374a3171b04cd87c6c2b360a3b0443bb14314a308ed0bbf7c9463ad21f690ae474946102616150f1a83154172a099326ca8590c2f462b5505627b14611ba580b367a87ce318a30a0b0f058342c156615b30bd987dac2f561e1b33769b16b70a3649b0623a61461536e8518ac2941eb50a31fff5028875b43cbdf0518fff87dfc19fe0bd72a48858bb40a31fff7fc8875b417adff918fffbde44aa22af910eb687dfb5f231fff37e8875b419fdf7918fff875b42c5dd7918ed585eac156615b30fb98782cb4c2cb90ddc8c32cdeb21db918ae896e6c13a1eb91b28f8345b5723651f05f372e4613a2620b0f489366b6723a2911bb0b0a4327231d890fa48299c2ace706ac1c8c2eb550c1fd91d2b08785b7b231d6d3776776463ffe17df0fd685afb5b230c7705d682dfb1b23156d0b1f7d6463c165a615e08756474b220bad0ad682efb4b23163f0ed68577b0b239b6127b87e646172a08a4dcc8c82c5d421d991e588a8a444162bc90d4c8d362c3e71c9918f1d87c1ce012836126c5746462b6a638ac8c8c225dc32315695f70686471fc217650ab4a3a45262208a3065182acc53f21dab35ee63a462eca20b176f06da462ecada10eb48c5d945c123ef14c08a03848616633b76f082a241566c8e104518328c3b56081b28ca9316c8c967b29228d68a478fc21f5ce148f42459622bbe15e48c20043ebafb6104e887a442b224d9b644882acc3ed608a32c8e8230c18361e1b0f1e87acc2f66656b05b98342dce21c8918400832cc3ae60a0b738874246100216330b1a9f044d7e6fb61040d8306c3c360ab30f5985ecc3ee60b730685827443d2215917388ecb843b01a711844582d2cf16187118b1a9f04410360a1b0559856cc13669310e588c7dcc2de60ab30bd985badabc193118fb9830adb221a311840087d741416160b0f058342c15661eb30ad985ecc18561f6b041585eac3c36088d64089c94411461f7d069087fd3b2230c8d610882233d2230cb304d982ecceec60ab30ad985ecc3ed60a1b04359316b82231f5d040987a0c13061fd7048b87c8c3ed60ceb0b7594ac4156615b30bd987e841416162b0b7998b8c1919ba118f1997573b42370633871bad03d42315eb0ef582fac15661eb30ad9825ac19e60ceb334db6043842308010ae8bab8413a1bc11840085dcc19e61e0b0ab585dac19d615d104e88f18487361e430f919f3cc13861d813105acb83b0231e430651660463d965a5b5cf06a0469c160800e408d04dc3eb988118400876247de20a89064482dc42ae21d8106588cbc41191bfe184b29626cae3641eaf7f0d8b8c7bf5afe1be0888d1501c18fe1865982ecc156617b3061587dac10d643f2e3f0c2ecc86c6656b369b6ef86b4c20a0b0f058342c156615b30bd987dac2f561e1b3c8e64f8618261e5520f6aab84af5217050b4a82f4c10d215c8f6f0c33ac2dd615b30bd987fcc2de6d1e0eaf0d296c114595e18ec4833ac496e15b3046487fcca315b9e18f658572c3b960ab30ad9876cc19661ff30579b478619120a8904008574413a20b41116f7fb862d9a701adf70c5d94de49dee18400876242d9a6f6b12e89732ca1165f910ae882e2452420bc9371b99dcc3c421d8106289802c2d65eae18fa097dab55c31e55043282ed443221fbad970c762411921de1149082b44159a0c50c170c20043b121e332ad38fbc415120c8905a0832c589c20ab30505823241952311b0568713863b121f73407082b44159a0ca906289402c1191c8e18ec48282c1192311b6870c20043b120bc9065888b7c15a180e18400876243ee60bf30ae88274415120c8905e482d043c420ca9187065d863ed616eb055985ecc2de6669afdb0c2b343b223ed104e866d862f860904f5b0c57ac3fd60ab30bd987d2c1816fd613db964d8615ca16e505bb68d861002154134e860d86a3e608dcfeb0c75143e11bd6186429bd6bbac316e50572833942c7e17b7319d85abbeac317ad0aef6d586bf1208950b4c83444f975a5618fae8204c3ffe0a0d543082a8c2d461ea304498324c2ace0b670b1b824dc3b1e0c9f066f855fc13fe16dd0eee833fc3dd21f855730fd9854cc21765344b7d987f4c2638b633082ffc912ea6618eb6855db8cc30aed39cb855dbf4c30c85054285a14146a0ad50aea834bc159ed26134059a25ba4c308010af5877ac15661eb3054587d2c1916174b3f05821bc19ca1699044abe184580269890f2a823bcbda21725059085d63f0c31f87062387c6c15360a3b265d6a1863eba08130fffb12842d061e8304c18560c1526169305338799c3fae0c370b4782c7c16be0a7f0f7f82b742bba1f7f0f74aee84110a0c8505429743c167dbba1ecd090b443c5ea5a10632820d413aa7061047587acc1916084b72d0879dc2eca1d650b32825942bfe176f0bd787ccc3caad5a13f4a8233bab430879355d83263cb43648b6a50696870b4249970aff616863e660aed3ccb879dbb34308f954d0878ccd32da9a1b83087dac11d60ab30f59832cc15160a4b0425b7a845ae21e770fc2ad283bd43) (ReplayFast.packedGroup 6 0x8dd066c87954b3da0c953fb882a6c3c760c7b2e9fa28c412721efd04e29d49bf9130d03328f875b42f5a6becf644c2cdc2dbe1f6705ff857fc2c7ede09668487c5ccc3af88969049947bf1130c033c48876ac175617ab055987acc2b661f8b0b258286d5612af090f67a8c242e5e1e552e9f82ed415360c953fb86bc26112a1699718482ed412aa1f392a94828ec2c7615c90f8d8226c1a220d3b045d85ae4bc6dab0984bd875ec3e360a9b0b8d82c1c3c76a990f184c7954d311a309846e96754e8221f390b9c87c6c3b3209d92de36b426dde22d40e684d52442e5e1e555f049fa543d9ef1092d308282c3c160d0b0559856cc2f661f6b0bd58786cf1226c5af884e1fc4d5361dab043582acc2f661f7305d98dd85b721be098ab4a3823bc130c690f7485ba43e2e0b774704c59854fa1f6098f1982cdc2dbe1f6705ff857fc2f1e163f3e088286c2b6609b30bd59e24524121f17328f99875a41317ad6ac8648266ec21ead438868826d01615eb17b2ae643f813e19133768cf8c3e119c098ec385e1c3e361e9b0583824ed6813650b2f0e750278522a2911058790263ffeb6f10f0b897442d9ab3910b17874fc2dcaa9f10feaa1fc43e9e098579f8832d4156a1695044a82ebc12ca0a650b3b82dbc19b2e8513a45971ac153615c90fed87aec3af60c470fa8a4f830fe3e9111bb0afb443b5617ab0559856cc3ee61e0b23cd7cfc7bbe2a3f0d9f8c336c3af60c4779289db7b47e31fff40f8859dc2cc2bdf18f56b5943bbe30c130fff875543caa0b5505b782994175e16997428a17c415361d432108617c6b8d6e8510ae482a6c3e220cbb0fbc6a7c63ffe1ead58f88598583e1b1f18fffa3f84b996508b6c18b07c63eda1676c0f8d71add0a2f251054d875ec188e76ded778fa4446ec2cdb151889bdab6de308d16b78c7ab54ac196f18acd8221d06c1a6f1a478bc9438de326f10ed68cbc3f5e31dad105890c2c978ed0e12ca86abc61a46e150e578c7ffcd78e08fef978c20043b5a3ef1170490c2c4162ce70e178eb3c509e182f18fff8797cee36099f40b8bb3c6175ac170d678fd3c5272216cd317c7d3c7fce215696278825b43fee158518cd713c612da9f70c278fc5c414121569787882b1c3d2e0b574f38825b43eadf0f1f0789dc6d02e1d0f1862382a6dd061e0f18400825b57ee20a8175d88329b7ee39f7104f4a5dc33ee308011f788b824861620b14f3885eb59ce215decbb8c20043eba08130af4877a417d217e9048082774d1b21ff70f9a82ad43d6a2c010b66859846d9e084706238cbac9f76541b044d82a6c1566087b0add9446c10361e4562b88284caa361eb95b38715c6102609937cb8deca4d15228aaecb8c204d2bc20ca326ec8264c61565af0f8b8e85c527221ec70b66833b4194da171ff38b05c63ada1db6c0b8d862cd215fe71b20dbb9c4d46e9e718b66ae843dce30a0d06769bbb39ce31771417087603ece3294f0f876d9c610021f5d040987ffc141ab5b10509a61c413d215e90ef482fa42fd20bf7068787c3c151eecb10b669aa2c11ee1d6d0f9b85d94d1b24dd9324c87ad4580216f704238311c148e0cd9044d82a6c3d3616bb0b9d82ae4120a0bc34518661c610021f5d040987ffd4f6217b5043a831d42e4e17f7062f8797c3abee7b10b66a44c4de3669c30615876dc3da60ab30555824b43cda179ef3d8ffac42fcda7b18fffb6ec410ce0bd74ed8bf643b763ebb179d866ec74ac21fe6f5d8e4e442d4e16cd2a778331be76393b17698a9585ea6193b18400876242d9a8c517488b36c42c621e314e98676c62d9a8c517488b36c6b4c2376167e8afb436b631fff74d88599c106e0a8f0eaf823fdd72295310b66ba4455261e9b18fae87ffd1d6217b50b1e85c9c2fee0c5f0f2fafac4c31616cd7f58f7ac5dd61beb1d098a44c3bd631d9f3317910dbdd631db75758c5d959d63d1912d8b63ac610021f5d040987ffd3e620993040d8306c14360ab30f59856cc3ee61f6b05b5826cd516209e90af4877a417d215c7054b82fdc1a1e1f0f048085f752962ecb18f738303c99ee2c010eb687cdc2eca7d1aca58c76242d9a0ca304519f6c417124af104e1856459862641ad458c762521621549769885b3552620ca2c858c7ffd0162a56166988785b016316cd4a98a4e446ec270e2cf98c590c162a973143988275c1a1e953152b08585b2e631fff05eb87c3d2a62fd90c398c20043ebaa33104f4857a417d20bf73ba485b343dce1d6d0f9b85d95a32268d8d198c20043b12ad310b18878c5da629d31f0c8956cbda63a56106736b4c72a62cd31d2b08331dea631d6d0bd6ae4c4182d95318b66a4e44f0b60ca3462896d8ddfc1b9318b7385d945c122d713f9d6a4c61026164305218264ce1c66cf31bb0644c6100243ed0fae684c610260c2b32f0858abfc6308dd064d82d6c3c760c7b0f83995858c62a9910af887b643dfa3fd110c5856238c6308dd064d878ec3e0e656154c8832f43db22440e518c28843eb18a31846e878ecba7e244120c5648c63caa0cd94de8688c615360a5b39f0608c727220d030fb36f0c6f1223cd10fb9670c62f660bb31bb0b5e4398631e851ba8630c610d617b32ac592f1ba8631ed74a18c7ffc3b4e085f0bdf821fc3cfea831158b760c63d0a156968f07a0c61936c990d418c2835e0621d6d063b7c0c61412a031050babf45c0630d0341c8680c63d0a16cd0b30bbf442b5aad910b36832fbdfa397d157e8c55b416fdcfd18ed5821ac156617b305d9a4c432fa31e330681a86434fa31f5d0409b0f442dba161369e89a25b37a30c13059d87aec3af60c47055ca16441769d3d18f1985d941a06ea11340570f4610021d892a48bfb443daa0bd5041a9f045c2a24b6b2ee88206c18360a1b0f0d8574415661eb30ad985ecc12e60bf305b985eac1a1678916148b074417120bc9062887884d915c1d18400b25443b11fed1c8a8b1b437da39761362d9d16c13a25f9b0ae873b46182609d10ae8832442bc217050fbc85f0cbfe1c6d1dd68855b5a2a2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8e95578882c42ba209d160e882f245242409ae0f4c7ffd03d3088f0ab687e3d91d2096d04077bba62d9acc315e18a4e431dd316cd61747dba610021d896c74894842d22499ad374c7ffdb1d217df7204bcba375d3c8e905bba6ba7b1d21f170b66af82395d3d8e91378b53a3e5d31fff0befb23a42dfd92e9ec74824542f466af4e174c5985b1d2a7d0fe74c22e48ae1bce9ec74a45a3b9d398690673673a7b1d2bf68f674c20042d02c8e90653633a610020981647485d5ba9d3d8e90ed6952ec1511a4e9ac0e9cf8389d317b50acfb23a43dbdb8e98558a9c43b1d31ed70487a50c3d1d31ff75474ecaa591d30a0d7154623a610021d894618832242ae20b713875683a63d0ab3913c48a70c410d5bf698fffa4da418ca16e50672a4d84166e1f6705ff857fc2dfe0a6f4db487c5c3d0a16cd0b30855a587a19b698468b2da43d5aed68e5b4c9bc43c1615b30bd59e245ade193698fffa45a4166e1f670aff85bfdcad21f170f74bd5a3dad3a5613c48821aceb16519afab4c22fc8cf64d0eeab4cb004fa7e0c46f2b4c7a142d9abe09330e615a7d4920c50fcb4c282c3c160d0b0559856cc2f660c2b0fb5826cc2f561e1b3f98645a63ffeb869063485cd4196a156d0fbf833fc10ce0bd74a348785c3d0a16cd0e9fa99a42cee985159f8699a62cc21ead0fffb8ea52752f3a904b29e24416de0baf7fd4876ac2f56086b066c82a6c156615b30bd9832ec3d760c470fb98782c1766cc310ae890e6c3e9e16996768651a7d0a248f1216f691a75fc280e148a89fe45aca1b869c1d4855b590d19869850499dcc80a2bf88e434c7ffc3efe0cff043382f5c3c2e1e850b66ae14530a29fa8ffd4c7ffde752dfa9ae0f82dbb3f531fff0ebdaeea43d5afba90b30855a5e752e3a905b782594175e089549187eea63ffec1f0ddd4c7ffc176a1e5505b787ab43ffec1f179d4c59842ad2166571d464ea70e22e408f1d4ebf8501c27f91720460ea63ffe08d1742882a6c19b61d7b06239926c2ada1f7f067f8219c17ae1f6d0b3b87ffdbd521ead52b09e2443b5617ab043582acc2b6617b305f98782c176626f116b89fdc4192a0baf5f54c259483d5dea98fff82ed43caa1d5505b7857242cca1dc90f56a9584f1221dab0bd5821ac156615b30bd982fcc3c160bb3179089bc45ae2518ad954c7ffc3e1e92a98ab685e3bc55308010fae87ffc15c61e330681b14a413d215e90ef485fa42b8e0bc7054b87a5c3dee09f705fb8243c1a1e1f0f064782a3c131e158f048082775fa520c690b9a832d42d6a09b50f7485ba4464236cf0f7387cdc3eb608db066d82b6c3d0a16cd0b3085d94175a1f1b044d82a6c3d3632f12a0d9fc6c147616bb043d856ec3e0e173b27dd9446c15661e4573a48206db2e216f6fe94c75b43e6e176505d6ad4a4110a1e853e8db46443dcdb529d29482344d5e2d1913e8d694a785e21ee6e294c204c3ffed43158948324c2ace1637067fa99842eca0bad244b6c4a63ffe9e290fbf875b43cee176505d6b6f24932e1e85048b678a77f92c0294814b68a43ffe4ef30fffaaf2410cec6296b788785b8c531e850b66960c43d5aaa28ed14c7ffc2cee0a7755e46a8a63ffe9bc94ed8831943cca15656814823fc15fe0c670beb8223c3c3e095f0fdf859dc16de0baf0b1787d3c3a7e0cd9044a856142d32087115c0a9bc412722b81049d82a6c3d360cdb0aed85d6cabe67d60e814d27dd579190298fff8307d5792161ee014c7ffc13aeabc905eb6ff261412176505d6b6f254f921e850b66855a42cc2b98928459f3b52fa1a7c98fff8339c198e1e170ef3bd4c3b79308d1701866f262d9ab9895d086af277b22c5c90eda85ad4136a1ee90b7487b1c112e1d7704e3826dc12ee08b7064b82edc2b6e16e70f4285b352b921ead5d08657262aca431d436485adb8b936cf74ce487a143d5ac6c92e81667263ada1ec7044b875dc138e09b704bb822dc192e0bb70f56b1b242dce16cd12e8a76c53ce2771d065b831942aca431d05c285adc112a81497c308b0038d9308d1328f61b2618268cc905f685fb4174e09d706878317c14fe157f0bbf825b417be0d034e64829dc2dd2175d0f03b73261536fe30ce64c5d94175aba11328f8585b1993096d7b04ae62582928149063485cd4196a23210f7485ba46d9e1f5b046d8336c15b61f1b044d82a6c3d360a3b0b5d8326c3e0e173b73a485d5c187e1fdf040b87fdc133e17b70bb2a5d241806a990cba4c7ab5eca1e749840087d741a06ad490ac0857a417d20a9706478263c120209dd0f7387cdc2eca0bad0b309506c19b27f1b4ea482ae5d5a2641ecea4c7ae5f2e2551ad6a4c7d741026f949051e87c4c2c6e16dd0b0982c5c2aee176551047e527b292c5890edb765275292c11105d6879db52931ead50a48225c2dce4c9157789dc74cc360cb6d0a4c5d958091c1498bc7bb2230293080143c4bde258c921581054b8263c3fee1ee706819906c1412176505d6855a52ee1c649d62485d5c187e081704cf87ab55491ea498f1082c2354939c493376876ac2f56086b0559856cc2f661e0b05d996984d46e17651058a0383389384f10bb29a8db58931f5d04098340d60920a3d0b51858dc2dba1ddd0b0982c4c162e95890b71857ac17d666b10559856cc3f42bb90d824e96259f120a090bb282eb58093bf894f389790d6d21bf898400876242c621e317f708339b9f1355b30f569c78bef131f5d041e830f43fbe0d03608882eb4a5c587898fae8234517121fdd041e830f43fbee031297162e270712098f0ffb8340cc8360a090bb282eb4cb2d83898fae8204d0b120d0372c4828f42d461ea30b1b85b743bbaae614ac4c2eb54cc1e589ecc4a962782e2c58985d69bc6b0b130c3f04cfb662373138231065376627f912f188ccc4c336c16761ebb0ebd9b584f475f189ed4485f3dbd12154f568485edc2ecabe890601aea237d13ab09578477a278d120c033376876ac175617ab055987acc2b661f8b0b258286d4611c6898eb685edc2ecaba898f569c65bb513) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eb904b7a86e42f9ef1b9054d8326c3c761f0754c87c6e7b1d20c471600afa254612154ed0dcd74fc19b2d5695ab0879555131deb9ea74bd5833d731fff435c8e6ddb1d2ab390bd5856cc3c1626f104b687ffd10721e16c35cc204c3ffed8e90468a6ce44b6e89d9559c8280c3c061dab05d585eac3f56086b055987acc2b661db30bd9825cc17e61f8b05a587b2c2bd6091b0b458592c3c160b8b050d8752c176626f104b682ebd7d529f3905b7ba0c415360a5b39f0858bda4a292e9045c8264c58b67971062ab6a833e7308010ec48204db1d2e219046a82e543f2a17953476832e4132608c90aa085e8cc4dab8e8cd9cc79150132cb38d59cd9bb513b1cb398fffacce412da1e5ed99ce2764180666ed0ed582eac2f560ab30f59856cc3f16164b050db94e412da1fff05b7a3d642c5ea4196ec8794e7d0620a9b052d825b4e7c21fff0b17aa4e5b1321f4ed49ce7f651131c9398fffb176312731fff0634b17643ffea13904b687efb42731fff0f56b826410021d890fffb63a5347209810b18878c43a920bd734458225d0bb21ee9047685e5c19ce0b3704b2bf02334731fff651c825b42c3dca398fff825b410ce1e5f0b3bb7f6588720b6f0b32b50e4175e0b6d0b7fa27651072e2190f0b82e5485bee3190b17750e63ffe8099216fb20e43c2dc4398fffba0c415360cdb216f8785d907217654a6c720e769b28839ec74a2764cddadd910ed5821ac156617b3401cc7dcc17e60bb37d7877f663c66b4d8cfecc23742e36099b0f8d8566c147608870f9c85ce413324926d3ecc216d7a32581cc3ecf63a4cdda1dab043582acc2f661f7305f982ecdf5e2096d6ec874f6611da1e9ec9ecf7764141aa3d98fffaf64507b3176d0b3b7f7663ffeb8990fdf777661002add90ac0ba3a35bb399d972ec876dc133e618b6c74aa1432bb31ead44ec79767b1d225d1726c7176612da0afec2ecc26d501322320dcecc56d5a1e2649accecc229d2931e9d98ac087c3d51d2294ec4ecc5d95b1b1f1d98fffb63a545b20a0d456cadb64146217d70b9bb1b2415ce16cd12e882bb4192e15690b30a91a36db31fff536c82f5d8d92e298d36cc7ffd83d2aad9047f82bfc3c3e095f0fdfa9ba355b382590ab685ffb15b308010fff83204158e08670eb3b716345b3b4d9726c70b67d0620a9b052d951542e366c1137937b3663ffe7a5b047f733663ffe8a510fdf7d3662ada1736da6cc7ffc12da94d985b685bfbc9b31fff0bef820fc17be1f57051fbe163b1b31e3364748fbc45c12b0d904b6828fd04b1b0d98fff82bfc3c3e095f5374afd643c2e202977ac6fd67b1d215697978b7643deb308d10fc2a5d65eeb18f59d118b0c63eeb3d8e96ec8b1bc516b197598fffb63a42d6a42df066da026415360baf0f839bd6d06c25d3f0b1762d6726b2081b0559857ace5d99359840087ffdb1d215e30af5877ac15661eb305058292c3e96084b6574b156411ca0b6f0fb8afb84bc16411ce2acc7ffd22b20a9b0f1d87c1dd062836105b785ce4ba7e1f71062cbe6442c5d91598fffb63a414b60cdb059d832ece7c2162f0b5caf584175e54550b8d8266df4b21f1b0acd82254110e1f4f41b09d043f4b31fff6c7485c6c13361f1b0acd828ec110e836137149d0443e9d9259857385c5c3e2e08ed412cf7164107e0bdf7c2c7716791d2c6c9462cbae442c2ef858c62cc7a142d9a9391722ca5167a9326e1cf22cfe1642efed499422cc2bb414edf8598f56aa165b0b31def6474855b42d3da859eccc82214190a0a850b4287a14186a0a35056a85f55ef328f9977cc82fbc3fbeb798f7cce958535320be75bcc63e673762159efbccfb4c42eadb7998ab682005b1d2f9990f74a9584101e0ca70be78553c2c7eabc968c885eb48dda9d996eb08339411ca6e950b57825bd46c215e30fb882885d6c19d998af1857acda3e5d0f0559a22643aa20a8b0fa582a6cc64e45ef2776825bbf3330817647487c5bb333e6990bab8567c17de080f0fef8329ded320a097f4c8205c3dd2156d5758b4063fd33d8e90ab485eb48dda156d680c878cc2ecaf2f0fb4cf63a4d422d0190f19aaf23cd33d8e96474baa6414ce9a99046885b3582219a99d2b08245bd53308010ec4b1b25c532dc990fb09235dddd20cc6f14cc20043b12d8e90b18878c5b9d250d6ee4cf07a59932ec998ab687a7da031cc99e27487f9c15da0bb76a4cc55a51dd194998fffb926618ce849904b682a9b0933c8e922a77e2662adac4e8dc4cc33b414edd899ec749515478827410d44cc2a6d3311c8998ad69511b11330c01052d8336c8c39d099847685cdb2133156d0b6f7826612da1e1ed04cc266d2de2ba50c04cc336c15b60a9b0f4d87c1ce0128361328573c67b1d21ed505ea820d4f8225dd1040d8306c14361e1b055987acc2b6617b304b982fcc16e609b30685a37a36633096d05f774c663ffe67e104af78c6619b60a9b618cc326c3e0e8361369f6f46681e68360ee8cc7ab410021d896c74a2064cdda1e030ed582eac2f561fab043582acc3d6615b30ed985ecc17e60b0b0f6587bac2bd608cb0f058286c3a960bb31378b186416e215710ec0823251c321e35710c85c5550318e198409b63a411aa1f95307c8264c2ca609e2e30cc20043b12d8e9064487c2412821d810510a48642f2a08c90558821149ee59219a668b88663b12d8e93376876ac175617ab055987acc2b660bf30f65857ac11961e0b0f1a87854f5da08c8d20cd9bb417561fab0f59876cc11961d4b0422b20635033086304f1720663ee22810c40cc25b42c7df019d40890f449dd9d019ec74858fd87d2f7e93e088286c2b6609b30bd59e2458d921f170b668dd850e21f7e9fdf487c5c3f0af568cbf4f63a44de22d7163f4f63a42cca88e8fdf4f63a411a216cd2a4885cbd75d29ae90f3682efdf2d25a61788487b3c130a9ce8e1f4c31a42dd21ee905bba3ba43e2d9de9ec7482214190abf690b97637a7d3d220b1040087625b1d2d40970a88574413a2c1d17b7482e2417928568f4f4c20043b12) (ReplayFast.packedGroup 6 0x1677066da5fa41536dfa8ede2c304c3ffed8e90fb6859dc4de297e916b882dbd7d525c1f558482ebc153616634e048311cc9361fe37bc28758cdee18dc58fff822143f0ac3450f0b65717e38a09ef046fb5514110a0c85054287a142fce1ee912db82834ba1e1d9ef8e2e7b14124e1d676aa282214190a0827317cbfb17b1d20a0d6474afda33d8b0c13566285f943fca0b1f054fb5514110a1e85061a85f5417ce1ee97e62856dd558ab318cd62e9f65413279f0d562f63a4141ac8e955c8bb5a43d3e0c03065787ccc2dcaa58505da7f31615da0ced0f4f82fbc1a068258d662c75b5698a0a0d0ab6aad13698b84c56aa2828fc3aee08ed5f0285ffb098b0885064282a142d0a1e85061a82b542faa096d0bdb87f7c147e17cf0aa78205d04b21ee90601a3644cdda1dab05d585eac10d60ab30f59856cc2f660bf30b458232c3c160bb36f5ca93a411ca096f780cbd583568bc8e90bffa77a5aa89f3458fff8757c11fe6bc76474855b43bfdc345ec748283591d216cd7828856157ed1ed458fff87e9c3bae1fbf0ebfb55136a8bc8e97a6c755170a8a0c5f4bbca951791d2156d0bbf615161002e9450ac082a5c131e9084f4a2c7d75a28a0a3d04b6830fd91d26896e8a2c20057c8a0c810b40bf915420a0ca6ff22f23a4865dbe458faeb3914107a877964749a65b9c8b0c136c74aa1142fca1fe50b2b827bc2bdefc850601ae1141412944564749e2443d3e1dab0bd5821ac2dca1f330559856cc2f660bf30f0582ecc4de22d716a2287ba43f0a1ead05dab1fa55612166eea22f526417cd944585f7b4f6411da1e33058185d958cf1b8458adbba11419da0beef422f23a4c26da845ec74b5e14141ab785502285ed51d0a0d03484c68117f90ac8e93c4885eac2b660a1b3e089d8742adac3e90f56bdfa3ef0ba98506096de1719d26f72ebc2c20043b129d8504c0858c43c621e010b8085d5df90acb8506768225b970bf3850bb29fdcbe70b083951c282acc3b5666ed37b968e1618e60bf30f569222c3e1215690eb067617a632096d04cf87ab57b220a09041cb96143c66ec98f2c2eba15d931a58584bd875ec16f61f1b054d87a6c160e1e3b5a046a6162aaa085306318237538121fe30f5282d8c154a09a50b9c828ec3e361fbb058398784c15dae85857185d95ccf18e8584cf855b42dbe1e335302ae0143cca15650632876dc3cde0aaf0b74bca142b6a2c016e648311be50bd285787c85f9ba50bd8e9046885b356092158549ec8773bf90b1fff6c74a52658c0ac885051882b1c3d2e17d70573825b43eaee5d9647485b3541d2173705768325c2ad21661678caf7c3910b1fff5f8282a5c3e1e0a8f4842ea3a43fee08ed067685e3d7c0a1f36df82c23743ffea705045e8599c106e08ff068bb9c14107ec8e94a2c79c16141acaf0d382c7ffd9a0a0aff043382f5c3c3e095f0fdf8785db1d21ead5e82b9365e5d2a6e90b669f04527520a1b1fb08dd837a0b0a0d05b687ffc2dfe1e3352fc7341610021d896482858c43c620ce76c8282cdc3c668ce90f56833b52321d905857187ab411dae2990bab724163d5ade050eb3a4e44198e82590b66a841611da0ced0fb387b1d7c0b1e3367bc77817e40a0a0d6474a9b6504b292590b1a85ffc2d9a0aed678c875db4c0b1e33457c7181611a2b2050f19a68156552d6f0cd02c7ffd940a94d90bef72817e40abcf90ffb7c81612dae4d8d902c20043ffe8c050f40828c413ae0bd7660285d5c19dad1f9044b85d94dee5cc058f56bb4c3180b1fff6c0282b1c3d2e17d747fc87d5c19da0c97684cae0162eca8af8ec02c304c3ffedff90fc982a3c11fec005041fb47e5d9b217650bb6825db800b0a0d6474b1b2591326e1ceffcc7ffd4ff20d0f0fdfadfe51ff30a0d0f56b1b236ff30bdf57bc823b59ef2ccd8d3fcc7ffda3f20c6545fc87c3d51d21ff7067687cdc2eca92a8c5fcfb7e43dd2fdf961fc8329c19da632f0f6370fe6141a572f0b537f7e612dae4d9647487ab54db1edf98fff82bfc10ce1e1f04afa9ba4141ac5f90571a97e79ef283d8e2fcc7ffc2dfe16ed0b3b825942cca0baf05b787e1573b28939404cb0b63a3f31fff677caebe4152e1f0f0547aa3a43feef2f9067682b8d9ef21f36e77cc20043ffe0c8104338599de5f20ae36474b3de5d9d20ced0f636ebe63ffe1ead78ecab3e515f2096d05eb62be615c68cf8f97cc7ffdb9f2a2f90ac78237dd9f1a2f9c84cbf3e56552f858fe7cfb3e579f308ed0bc7773e63e1e1e5f767cc7ab5e3b1acf98571a33a519f31fff687c85ed416ae09ef062f8797c3abe08df4178823443dd229b70506bb3c561f21db7787cc7e15bd61b0f98504b3ac3a1f3c8e9657887ffdfef21f5777bc85f7bfef31fff04b685f5d3ef3cf7951ec7bde79ef2bd90d7bcff76417bdcf798fff828242ecae7790fdfa5de612da0bdef3bcc7ffdf6f21f7f43bcc25b43fbdfb798fffbd9c43ffed8e96b3c82bfc10ce1e1f04af85f7c107295d90f0199bb43b5617ab0fd5821ac156615b30ed985ecc12e60bf30fc582d2c3d9615eb048d8782c17160a1b0ea582ecc4de2c17910588785c3d5a1f8550bc8339411ca0baf4f9c82dbb42f389394f5c705e7b1d2be790f56afaa37cf31fff05d7833959cf287d90f0b739e63f0a8099449c87ab59671d679841c98be5ccf3c679649c828fb8cf3d8e90f56aace42f5615b30f0589bc5c4f2ac790b5a826d43dd2f9990ff3a24e3c4f3d8e90f56aace43b56086b0bd682acc2f66803923766b1e76632d3196c7487ab513b2ab3906018280dba321dab05d585eac3f56086b055987acc2b661db30bd982fcc3f160b4b0f65857ac1236168b0b258782c17160a1b0ea582ecc4de2d7b95bdc87e158b71b7b9f2dca5ee3af7308e5353065ee7b1d29eb904b785abdbd72ab094adca36e42f9e5d3f066c87954153617390623828ec58021f1b05da826ec3f760a1505229a3b4bdd61e7104f187d143e118db98409b63a5a4a292e97e74656e794620800f2dcc33950b72c5b984b6be6630b73))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16850f42828d415aa15d50bea834bc159e0b177f6287ba4187ed26104768278c17fd95258fffa57143efe0aff04338787c3cbe1fff041caa0942fbee1255e128221569b20ae30f19a7de3c24b1fff6c748319415ca16e50472833942cee16ff05b782ebc3c66e7790642830d415aadd910fb8aa894cdda0bab28cd87acc2d1608cb780c6a8961002d8e92e078fbc5102215e30f84857ac2d620ab30ec087d2d5021bc258fff82db42dfe1e33621283214150a1e854212858bc3e9e1e1753ec9cf83884b1fff52fc610963ffe0c850f42858bc3c2ee319216f6a0963ffe0a0d797485b951b8abce90b1783215f90ac34506019e2443c2e1dab0bd5821ac156615b30bd982fcc3c160bb36de282ba485be) (ReplayFast.packedGroup 2 0x17d704b6ad5143ead8ca58fffb3c94174e0c5f0b2f87efc14fe167f0abf875fdda8a0885064282a143d0a0c350bea828bc2e9e16170f74afc943b5e0ce54d62a951417bdbf25cbbcb63a591d2ed69422c85dfb9e4b1fff4b928257df1320a0d33f065c963eba08130fffbcd152a4a0a3d055185a8c3d460c9f0b6e8777419fed545044283214150a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d705eb820dc3c6ed5450442832143b2efec528796aa963ffed2a50b778587c12dad858e952c7ffc3d5ac2a50bfba07a3854b1fff5e528229dc931bca58fffa329416ae) (ReplayFast.packedGroup 0 0x20043ffee9d90400876243ffeaaa504c0828c43a9216c70b4b8595c3aae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| pos 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| pos 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| pos 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108)) (b32 : f 32 = true) (b38 : f 38 = false) (b42 : f 42 = false) (b56 : f 56 = true) (b59 : f 59 = false) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b108 : f 108 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 76, 84, 113, 118, 136, 155, 169, 193, 207, 208, 213, 217] := by
    by_contra hno
    have : (neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| pos 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 76 ||| 2 ^ 84 ||| 2 ^ 113 ||| 2 ^ 118 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213 ||| 2 ^ 217).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h118 : (2 ^ 118 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h217 : (2 ^ 217 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h76, h84, h113, h118, h136, h155, h169, h193, h207, h208, h213, h217]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 118/2=59 by decide, show 118%2=0 by decide] at ek; simp [b59] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 217/2=108 by decide, show 217%2=1 by decide] at ek; simp [b108] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b59 : CertH5.Sinz.extAssign p w 59 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (59 : Nat) = CertH5.slot 58 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (58, true, false) (by decide)).mp ⟨i, (coord (q i) 58 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b42 b56 b59 b68 b77 b84 b96 b103 b104 b106 b108
