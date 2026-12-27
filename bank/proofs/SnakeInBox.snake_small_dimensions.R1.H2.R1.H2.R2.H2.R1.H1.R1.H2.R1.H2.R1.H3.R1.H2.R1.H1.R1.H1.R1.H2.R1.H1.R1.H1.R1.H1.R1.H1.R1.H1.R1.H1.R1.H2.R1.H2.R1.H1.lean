import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313))) (.fork (leaf 22541129293831) (.fork (leaf 22541129293829) (leaf 79791760605869319544422404)))))) (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 42334217707533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 112711552868493)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561)))))) (.fork (.fork (.fork (.fork (leaf 44531361898509) (leaf 44531361898505)) (.fork (leaf 44531361882121) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 46730922074117) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657349) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650327047) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))))) (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 119307280490633) (.fork (leaf 119307817394313) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080595987))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 127005338443943)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104984289417) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 33538124898317))) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 131404458746027)))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 106114751783085)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661720085) (leaf 93091568007182266614972436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322573461)) (.fork (leaf 103915996881045) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135801968418983) (leaf 135801968418967))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042021381)))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 56630687948871) (leaf 56630687883271))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 119311039013001)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306960629963) (leaf 130305886871693)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 61028197523471)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532717255) (leaf 131406606491851)))) (.fork (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395921)) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178579145)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 65426915254295) (.fork (leaf 65427317907539) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526963769431) (.fork (leaf 66526963769429) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))) (.fork (.fork (leaf 70925010329693) (leaf 70925010329681)) (.fork (leaf 70925010313297) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 139104396091621)))))) (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 140203773255855) (.fork (leaf 132507192107241) (leaf 132507192107185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 132507192074417)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 132507057856689)))) (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 140204310323383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4309253) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4325717)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4292991) (.fork (leaf 4325759) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4505997))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4506085) (leaf 4407783)) (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))))) (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 11543470124)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12550848566))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 14698332214) (leaf 12214689846)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732)))))) (.fork (.fork (.fork (.fork (leaf 38521847846) (leaf 38924746820)) (.fork (leaf 39058980934) (.fork (leaf 39730249820) (leaf 39864483934)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 5046837))) (.fork (leaf 5128759) (.fork (leaf 5128809) (leaf 5210681))))) (.fork (.fork (.fork (leaf 5210739) (leaf 42820592185)) (.fork (leaf 5292603) (.fork (leaf 5292669) (leaf 43491762747)))) (.fork (.fork (leaf 5309055) (.fork (leaf 43625996859) (leaf 5374599))) (.fork (leaf 44162933309) (.fork (leaf 5390985) (leaf 44297167421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5407371) (leaf 44431401533)) (.fork (leaf 44834103871) (.fork (leaf 5472915) (leaf 44968337983)))) (.fork (.fork (leaf 5489301) (leaf 45102572095)) (.fork (leaf 5505687) (.fork (leaf 5554845) (leaf 5571231))))) (.fork (.fork (.fork (leaf 5587617) (leaf 5636775)) (.fork (leaf 5653161) (.fork (leaf 5669547) (leaf 46981849669)))) (.fork (.fork (leaf 5735091) (.fork (leaf 47116083781) (leaf 5751477))) (.fork (leaf 47250317893) (.fork (leaf 47787254343) (leaf 5833407)))))) (.fork (.fork (.fork (.fork (leaf 47921488455) (leaf 5849793)) (.fork (leaf 5915337) (.fork (leaf 5931723) (leaf 5997267)))) (.fork (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583))) (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 6243057))))) (.fork (.fork (.fork (leaf 51277341265) (leaf 6259443)) (.fork (leaf 51948511827) (.fork (leaf 6341373) (leaf 6423303)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6669093))) (.fork (leaf 6595163) (.fork (leaf 6677085) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb430546875d47e521ef10ae187a243eba0a3506314d2a611da08cc9254c25c416861e0512c84c2a6125609069054c27f42b453f2984c2856147b21372984c989ca63bc60d329d94c2cac140e15a29994c26341686171d0f8e8327418ee1fe10f2887a4c132609e30ef185ccc1a663a298ecc8791418313229840085c2c191609e3040987b8c3b261e5104a885f841742168097e4c25c4168609f90afc82712579309c904664cf2618aa1d6e91e4c23d42b453dc98564879a25b931ec90b404d72644820b3c92e4c2d0c19461f23050c4c72612e208910b888f244759136c98ec98204c19153ac98400825c43d260d510bd08a802599308010f658572c13c617e30f4982f8c3ca20d510b888e5224e93080106a985d4c13c617e30f4982f8c12a2254985d08e5262f42168094a4ce70418013149865e85e547c93378904bd4b92612e20b43044487fd4176215c31b908294a789316ad05e64b1263ffe178b066585bb42b05284984b88ae241685204985e68599416292f89859582c6a6f13092b041d49e263fc21f5906a84ae262aea259099c4c336c2db6092b0f95877ec3af621889cc4c30543e820c6498c4c26442c812189855e8ba0419792e898595823ac1a11268985a18758c16c615c29944c300412c20a610b204b2262e860d4316d08a9042e7928898f5a8b1426113080106a882544168216210b4049c26186e1e1d0bd74ac26142e091d04cb48c261002098d0fff83294154a1ea504d28291c3c8e17a7043387a5c2e1e15cf0be787f3c145e1e2f049785c047be124098f15824ac3d55280984b88c0262fea1ef09004c78ac2e560aab049587cac2d56097b0bfd82eec69013df1860082d0c3b620c4915b88558c3ac60b630bb18570c2e5e1ecb04e585be413c61de30bf98582c3e9e0c610f30858743b6a16411628878ac2d9e092b057d8e18256e32e2114b88d5c43e9d3d718bf687bb41799357186008b4043cc2280094b8c300412e2333117a0859043c560d2b0b9582aac12560b2b0f9585aac3ed6097b0f75875ac2ff60bbb1a608b0047fa232b10b4685c2c191609e304098214c14161d930fa7876d46ca2172f0aac824d41a6a09510b0185c24156132b18f7a87d3c49620b611a58c23643fad24b18ab887b9418e20a710efa8d204178a0c2515188ecc6592209709598cec8411a933318f128349418022f410b2087d3c72631e2b0b9582aac12561f2b0b55825ec2ff60bbb1b284a8c613c61e930b85825441aa21e8d0688877843cea1f891018c34242c113fd186008af442d9e389114608b00257a30c0117a0859043c56172b045582aac12561f2b065585aac18d60d3b04bd875ac2ff6093b05dd8d30458021f4f05b087f5c11b230d09468c22443de130d1972887ec476a209e306a98282c55013b518f4985c2c1aa21e8d0f3a85954690216d904db87f84199e0a6506aa85f525ca316310f384d9462caa34809328c278c2fc60d531928c564c11163c51922885a3258a30aab1d008a14248a3097113c88254250a31e2b0b95824ac3e560afb0bfd8c0824f230a890f784ee4612560afb04a14ce463bea15f51ec8c25c416861d7512c8c7bc42b8608d3050982f2a43231d750ae14fa4618d61e6b049585aac3bf615fb18104ca4612e222918b858f24613c62c9186a987bc269230b231248c5e8c2b85389185aa882425123096b1848c24ac12f520918600855c42b1a17430fa78318416c21e610feb8590418921e2b069585cac11560aab049582cac3e560cab0b55857ac2b360cdb0aed825ec2ef60afb060385fac18b60cfb0683875ac2ff6099b05dd8fd845b42172f0ebc827742dba1ddd0b2a8d20461021e23054182f342f520bc5061288a841246384106678203c2cca0c7904f287ac42d2a1609067a824527ec333610f2a8333c454230a10ace85cf266c3158d0ba182cf4197a16d905e28309445420ccf042e82974179a1e290f11889043bfa17391130c24e446421dd906418203412c5386186a18250c3f7a0bfd046a82434126937a184bd875ec12561f2b0f5d877ec3df6374096d0c78ac2e560aab049587cac2d560afb0bfd82eec6e8136a18aba89a863de21ff50ae14aa8612e208490f7848a862db209b70624825d43fc21e8d179087f92614309750f4685f945e4329810f854dc8613c61eca9390c204c15953b218ff98778c3e1533218bf18222a46430c010ab8830c43fa23ac09290c7cac3ad53921845a8d7047c4131218495877ea424316550fa74f8864c422e21863087d3a6c43177d0ad14988664422cc09d10c788c16fa0bcc9910cd0844b822bc119e08c08268430c01057d824ac3c563f409810c56342e860d4304a185df411fa3bc192208788a578328c106004cf0618020bbb0b5582aac7e8135c18b7189706156a172e9ce0c31843cc2164098e0c56341a860943047e899026d8309c51360c26143de13ac18b04859043ad622c18f9585caa79830a4504524b306196a16ce9a60c55c4149216490b044a3062ff61f2b0b958fd062c822f418f3087d3a6e8339410ba149d062e86097b0ebd824ac3e561ebb0efd87bec74812541842e82f327283094310a08c50614c61e2290a0c56341a86094305be8990612da0bcc9d20c350c548322410b518788a4483158d06a18250c3e5a24418b8182f327083160315c08278c2e161f4b0f4682e0c3cea1fbd0ad14ae0616860a0b0f65824d45b0315f50ae14d6062aea15c292c0c30342f2939818bf18202a53031de304f94c60613c61e9290c0c778c13253e818b6e82f325d03158d0ba18217414ba36009540c25c41a620d351e40c77d43de12c8184918788a69030abd1840832f271031eb10b044a2063fa216089840c5b742b1a174305e687e7413ba1e229d80c277414ba1e229980c5a141a520b989e80c7b7417992d018ac687fb413da0bcc9c80c56342e860abd065e831742cba360185e682b743c453a018b5582eea540316811900c7bc417c63c018bf185d4a58031743047182b8c3c45380185e68a0062c82300185dd85aac1555) (ReplayFast.packedGroup 6 0x168c910aca05412560d1b04bd834642c4a173c940ac55c412d61dfb0b048b0043e0a173d068c8af965f12157a99f2c7a3443ca168c9ef2c7fac1a362f390fb449796131a0b430f5e826f4170521e58aba8ff127dcb097b0abd875ec12560b2b0f9585a6c3b361efb069c8590c11061dd89c72c55c42e8615c50622829142c121e230fba8d88276cb336505e64ad9610520d1899b2c7aec2b76092b0f95825ec2ff62c01045e4a5965a720bfa98b2c216c16f20c789f32c20a42c220d189b32c56442c81266584c6820bc1a5e08cc9932c55c42e8608a5123c831143c461609067a82df42b4520659e608788a7f4b0a1b064d82ba43cb127a58b7482462774b31a506004ae962b1a0d1d05e68a3642cf52da58eee825626b4b0beb042d85ea418f129a584f185a2a634b0aa10bd4486962e862c0114ac4ba9610020a530f6985f4c2f621d690ab4823042eb217c89a52c7d2c684a0cca9c52c2d0c12ea1e8d0b858222c13c617e30f658332c564b17830fc188c962ffa3d25863e8570a5a4b2c011a404d496731217e49292c27d42aca09349492c56342e860a9d0b4e87cf25c4b1e2b0b9582aac12561f2b0b55825ec2ff60bbb1c804d09613c617e3044587a342d1a1d751fe2c25c416860d530f6589a82778b15fd0b9c4af161686168b04c58278c2fc6170b0ae58fb12738b09e30bf187b2c11163ec58f4685a343aea2d809362c7a346722168c9562c5e0c658b1ee304f187d2a798b1ee305f18d31613c617e30f4985c2c2ea63c509062c7aec2b76092b0f958596c3ad62b459a6082292668b158d0ba187cb42d461dfc9aa2c25c41686168b04c58278c2fc6170b0ba98572c4c8b1e8d0b46875d44d413245849585a6a448b27b906004f116161216089622c30042cc22bb89222c258c17721fa89422c5be41a8530458ba185be474813f85855a85eba5f0b0c5504374de1618aa0a3693c2cf4e412f53b858b958ae167b322c0099c2c264c53020c149ec2c2bec2ff60bbb174249616100209710bd882ec42ba22a049f42c324465212e85857c8b2226d0b267914a449a163cfa17c89d42c7cb417992a85862282562650b1e75068448a1612560afa9e42c2dfc14fe157f0f3f492162fa61d8b1f6c82bb416d12085846682bb42d1609e30ec549c16140a1fe89d82c7bc42b8609051182c761413893d058400825c4168615c316cc87b2c1796168104f18284c3d2608d3199c82542540b1681059887bc2440b098d1bec82da2580b1d7505514d0162d06176c9202c55c46bf20c3506aa878c43c762ff99290858226ff3080104c6835245df12bf984c6875a43cd20a2d0be44b7e62c6217d49afcc5d0c134616a305ea4a7e614fa16050551487e611b21e369f7cc2364142d2ef984008263412921e69050b4abe62b1a17430b4e826bc3caa29491b3c87cf271f31ddd052a87cf261f30c010ab885d0c2dc215e10be38789c168e1e230f2a829943bf60b1504958576a72f30a9b059582fea62f31e2305e68e0642ff52e799aac82c526cf3097b133cc24ac3c553a798eee8ab6254f31607061a889e63e56173a9e3cc7b0458f31e7106508590248f315dd052285cf4114a0b7b06558556a5f730a550f8a4dee6110a1e2293dcc2a8411420c5895dcc21842c8133b98fba834224773092b0f5d8ce225b730ae9052c4d6e619b6092b0f5d877ec5802338890dcceca42af53eb9861b8bae610c236b9860085634168e166704678565c135e0baf061b857b4103a16611c004c2e610020d510410879425e73173d0bcc858624e73173d1d9cc59743c452b398f5482f3266730b110f7848ce63c5616409e9cc24ac19352d3985958316a6a731fff0b9b82d842b5d2939840085a043f421ee304f185c4a6c73080104b8826343c420b110f788354c2ea609e30bf185f4c131635e8981ccf2442fa5203984f18354a7fb3098d1dec8df667db233d893eccca646bb13bd986a88f26416d133d986768233247b30c0105e085f042e7135d992a4820024bb31dd9069c4e76610020ba10f34887663c4209509f6ccdb6413192ed98f658570a6db30b690ed6879a275b315cb13444ab66180208a105508256279b3174304ee8788c2eea088510544a36612561eba986ccc484580120d985a187a342d1a2b590ffa8864466b12b598f78825c266b309710544820443ca12d598f8a8d566157a25598eed82cac2af529598f11827741179215986a88db242d192e59989082bea6cb30d5104a885f8473d12a5984f187b2c4d1122598eee893a278b31e890ec28570a68b333210f4649166630217329c2cc56342e8608fd0bbe8d8027f33174306a18250c6382177d0531856ec3c463d998f9585fea5b331ee305f18278c2fc616730ae58906243331e5d0b0c4fa6618021e590f50829624d3309c51d4cc278c2ce52a998b408ca6613c61ee2914cc7c0c3c453c998ac98b2662fc608329a4cc2a8c3e161de30fe54a2663d962cc904f185f843d2639e904a849c663bf617fb049587cac15f615bb1b744b4662b8637210b85494663d76092b057d8bfa262330a5510c4484661aaa08349f0cc34a42d0a0a050b64879a4543317d304198278c2fc61ecb04b9890664d1209c49c0cc7cac2b7528198ab885d0c17f21ff912b44bfa615fa0d429bf4c7d7418c61e35054a4afa61a521685065c48fa62d020b290f4c4b7a619da34a89af4c233411da1d689cf4c200412e208910b888a8027dd317e30ba987bc26dd3158d04a18e3a41a852ae9865a82ad42ddd22e9865a87a3a79d30ad30ef18272a69d331c1065e493a62caa0cbc9c74c23f451d3088305e64c3a6165608ea9074c22c43d113f698b818258a5ed3097b0ebd824ac3e561dfb0f7d8c08246d30ab5060b4f5a6196a0cc696b4c32d42edd3569865a8263a4ad30afd0b188350c1a7221698b7d8f9a616561d9a9734c263416861e510f498264c13c61de30b9982bcc2d1609f30af287f94182a162d05ce823342b8617290bae8218c173133a984b882a4464521e5113a487a4c13c60cd304158c02412e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a50ee1830342f2a0b91042c85e14680926038b7182b8c3bf92a038acd8b7743b3522038acd8b7f412561611119c4900e1802097b0abd824ac16561e2b058d8f9942c8127fd9f7c8dfe277fb1e950fc44aff66d0a15da99fec78445bfa1fd1069c4b7f62b363aed04958286a73fb1743050687a8c15e921fd8ac685d0c141a1e9d04ce8308c2f8629250abd82cac16361ddb065d82464122a1e11057a483f6180215710ac685d0c16aa247d0f6685a743d3a099d061187b9c524a097b0abd824ac16561e2b04b5820ec163609190b08878442c8216090fb2826443b29247d860085634647a16110f088e8f4477a1da505978ba3419b62acd0b6d48ef63ef2342d0600855c47a7a097b0abd875ec12560b2b0f95878ac12d60a1b041d87aec16361d9b0b6d8c2f42c82160919b68b2b2617b0c010ab88563419a216d10f1c830a4179a09b50bb2827927a7b29150f9e8b0043bf617fb0ffd824ac3e560cab068d856ec1236348c9d1ec2f3c143e28ac991ec55c42e86303d043a8239c179e3e1506928c4b2607b0c010ab88d97466ba0cd10b6887f9c3ef229dd11eec346c16362ddd849582cac3bf6157b16664a7761a320c29196e824ac2b36097b069c87cf413fa268c996ec563414361ebb0efd88eb4179a2c010f9e884546712157b059585d943b3609e504ea834e266bb0c01114e8b1741a4a291504bd855ec12560b2b0f1582c6c56ca16409b2ec30042b1a0ba505978fd545cf230d90aed4b17618023b9d068c820a42c821e2b0b95824ac3e56097b0f0d8eeb2773b0c010ac685d0c1a360b1b0b8d824ac16561f2b0f15877ec2af60b9b0b208a454126208291600876f42e71229d860085e04643a251d1fe68a4542af62f8904bd824ac3c56096b050d820ec3d761dfb04838b0047f5a17c51ab6494761a4a1dc5148a8b89412f6157b049582cac14361ebb058d8adb2643b158d0ba1876f42f7a23ed069287714522a097b0abd824ac16560a1b064d82c6c12323a790b7448fb659da22ed04958286c75da0d391dd682c6c11360b2b0b5582b6c3fb6276c9d76c2e6c775a1f2b0b8d48bb62b362f6d069c4b3b62af61d7b059587cac3b361ddb0b6d89db41a712f6d866d8576c4edb306d0aea87c5256db23ad11064cdb6131215891a4687d942f29356d8600855c42b1a1743048c83464422a16e90bba87dd43c4616090eee82034131217951bba87d94179a0a290b204c1b6180216a104f24feb62e8621151b5a85dd43c453bad98aa82462575b0a29068c4ceb62c22164091d6c563412320d190b74830a47a0139ad8f0883422535b15710ba182834555a1609057a87e143d4625d89556c5d0c3c220cf51b5a8788a595b15710ba18ff346f6a29149456c55c42e8608750b3a85dbc14ca272d848a8576c3bb61fdb049582cac2d560a1b0f5d855ec113625cc9896c55c42e86342d157c880b410ea0a750b3a85dbc14ca163104da8d332685b0aef04da8c332705b1f251a608a2445229202d98a68ff3658021dfb0bfd87fec12561f2b06558346c12f615bb048d89736691a1f3c9ce6c55c42e860c450522858243c461fd10f08833d41a112acd849587cac3bf61d7b1666cb004522934cd848a85f5444f20bda9466c95346a9930cd8ac685d0c3b7a0bbd0bde82bbc14ca1631041a834e43e7616ab0fcd4d5365802314c92a6c5fec3e56172b14a44c5365c4a294890a6cda1412f53e4d8ab885d0c100a0c4705d382a5c3e1e084f06a78263c2d1e0a650f2a85634136a298d0b0c830a452921e2b0555824ac2d560cdb04bd82eec13ca1f3d0ab682f32531b3685068d4c6363c56294890c6c30a42bfa0aac9746c26d413c9368d8fbc8a0324d1b158d0ba1827742dba31789146c30042ae2288d0ba14d2362b1a16dd0eee8e1d2511b1f95055e8b89412f6157b049582cac12d616eb050d820ec3bf60b1b05038e4543c4609dd1106858443c2216410b048203413221f890ad085e52441b0c01048c8346463ea16e904148d992501b3bd5064782d1c6fe93ff5848c8af94157937f58acb8233c2cce08af0f2e83414135e20750be282ebc2d5e3d7506574c7d61802158d0b9e825ec2af6092b0595878ac14360c9b0f5d82c6c12320d190b74830a41052095905e6876a42c8137758ab885634131215890bca875b412c53d758ac685d0c698220c504b582dac2ed6092b065585aac1a36097b06038246c100e173d1c8a8788c2bba0add1c3ac5ba4179a0c290b0c481d6175e16af115a832ba6f6b097b0abd82dec12560b2b0655825ac3bf60a070aad8e454114a1e230b228dad43c2216089b5ac91e4506a0b2b0b0d82c6c4f4922b58b188d2d4526a33349a5ac55c4506a2135059585cf42ad608eb05bd8fe54195616090aad89f52666b17430f118e454140e0a550595855ec157929359a4a877ea626b1dfb0f11484d62b1a1743141a8798c15ba0b2b106282f343b360c291de24b0d62c1216451c8a8788a706b1f850b044a0d62e861e5b0abd822943cc6173c9beac9c84186527d58b228229277ab162505718238c135e35d50f2e822ba6bab15710ba18855469aa1ff9040282a5c3e1e098f0b478b9542c32171b0f9582e6c2c621e389a6ac22bc2e8608cf0acb82ebc2d5e3b549faac30042b1a15a505d282c5276ab1e230efd87fec12560cab068d825ec12362e550b0c8c55671f216e890aac55c418122794972ac323c175e158d06148be541256097b0b578b0042ff61f2b0add82f3414aa16dd0f9e4fe563c2233b897cac77ec2d5e2c0093cac30042ae216e104f0828243c4e091916008965662420d1a9ccac3414432a092b1b4a486563c562c449f4ac58643f3208a49b4ac346c12f616191ef28b1142dd2172b0f958786a692b092b04bd8295415792895904a82542612b1e1b0b74482563d261d9304f18204c1aa60c8b140485a32662b30a904bd48c562af62f890b0c4b4562eea09fd153c882a2722b177510544a4563cba1e55055e484563caa3e158532879745ab1361584f185f8c1aa62a1584458c8567902) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e30f718354c112609d30ff98564c12e6088b1fe58a0ac12ea16810408878842ca1379b8400825c4131a2c9b054085d4411a21e01138d8232c15961de304098274c2ee61ff3061982da46e3616d5056a824b412ea0864964dc200412e22b1b0470833842c02271b1f8dc332c2fc629e29b8dc59f44d09271b8fc1859f441552b1b84c68feac623609e30be987d2c3ad2178306368d72a62370b430f718354c2d161ecb1b758886c3f06256b1e924886e100208cb066582b2c3bc617e304098224c3fe615930445830cc191a0b690eb48e7ac2d020ca90f108e32c102216509cf5c2004168608c1056087b5418fa2d809b75c200412e2098d05a1855d43de215c30ec2895ac11960ccb05658778c2fc608130bd9825cc186609c505b4875a4120a1dc90ae48c84c1199256b8bc185ff46b95296b85a187d5c6ff217d30fe9820cc186609e30ef185f8c10261ecb0bd9825cc159617830fc1831f43cfa342a9fd5c200412e2098d05a182a94134a1e2f048087e3441561f4b04658332c159609e30ef185f8c10260d530f658274c3fe60973061982da42f921e7d0b6a823542fb215751a65482ae168617830fc1831f43cfa3e2b0be482da42fa61fd304198278c3bc617e30f6585ecc12e6342a9f15c2d0c3da609d30ae98278c3bc617e30f65879cc3f66342b8ae187e8c120a09c49415c200411820ac10b6a4ff2e10020971064682b5411aa0cc10be485f643de2168904e24d72e12e2098d05a187e0c2cfa0c7d0f3e823342d16098b04f185f8c176616730ba98572c760934cb8f7888c142b8538cb84c6825d464961f4b046582b2c2d9609e30ef18204c14261ee306a985a2c2f261ff306198254c4b0a08cd05b4877242cfa092d05e48a92e3ba21ed49925c2634168617830fc1859f418fa08cd0b458262c13c617e30b858572c49220c8c9dc5c26343dd2388b0626829344316358b861989a2c10260c7d056587e0a4317098d0eb489c4c18da2ac49345c2d0c2fa60c3304f18204c3d960acb0ae185ff42f05388b84c682d0c3ffe2d5304a682c742e3a1f1d044e83274178e16e70aab87e3c105e15ef048f82c7c3ef23a7304f187b8c1aa60ab30ad9857646ce6240b15b98295414dd340b84ee8258a4817080115b9829bc6de6168119f98b0042ff61f2b0b958a5243d5d33f384b887abc49e622f3054287bc46ac61ef70bc28783c3e521731065c4dbce3d920be105b4820644e521fd29179c55c44ee60b051e228ad6249e7096b1848875ac2ed61f2b0b55856ec100e243293b9c83145a022d7295b9c25d43fc20c5519c28b9ca5ae73cb31a60825ac2ed6092b0b55825ec7ce7080710c44b9ce18aa27889b39c2b646ac61ef69d39c20043d260b930be9859cc16e617f30b8587d2c16d21d690bc187e0c15921ec9049487ef4766616810af182f8c3bc617e305e985d4c12e23ab305f487bc45d67165104488580c2d513ab384b882714117226c10b544f2ce418a08a516808596c2ab6092b0655877ec16f621889799c55c412d6388118b24ecce10021fc10b90834843c420b290f9487bdc3c1e0ad90bc28db4c3d5e3a3304ba831543d193a338537821943caa28d30baa8e0cc3c1a09509219cb404431138339fe982d4c3bc6160b069a4ff4e12e215710f7882c2446421ddd1f69824ac2b36097b0b9c832f4160a2d010b04894842b753ed3850d8326c5b7136d386008589458021dfb0bfd824ac3e56159b0b9585ce4186216409469c32342c6a1dd1066a4fd4e12e22f539e40832326ea71e2b0555824ac2d56097b05dd8b40415792d538400825c4131a0b43114982da43ad21ec91ac98278c3e9625e50bc187e0c119a0c7d0f458262c2b161de30bf18284c15a617530ae58304c2b8616810fd185e8c1a421e2116c9c7a243de1359384008263416861ee3050585a2c2d0208cd0b9083484137a15bd0b9a4ca4e3ba216d49149c26342fa60c3304f18204c2d160acb12f2823324127167d04e487e0c6faa0b689389c984c10013b138ac585a0414260c129189c263477c609e30f718354c4b0a1e5304a98204c14260c330b6589f8a4c270b690eb487b2464270ca90b404884e131a0b8f0b278bf242ce609731409c278c2fc6168b04198332c119a27e391f1875a277c7098d0fa58ba9447c70c6d0bc14f78e191a08cd14d285c2a4bc7098d0fff8821253c715930b284c78e3e66159890f1c25c42bc60be30ef185f8c3e6617530f788224479c7098505cc4b38e131a1ee306a985a2c4b0a08cd04a989794142616ca9bb1c56342b461efd1f404ad8e14aa09dd059e48d8e76ca158c9eb1c5a04658a1f829ab1c25c41aa617330f788261411221d989f31c2d0c3d96082b06318570a74c70c010ab885634529216d1069c878e4115a1e289c31c7b5c182e29489831c585c194e29489fd1c20044f46098c9bd1c7ffc490927a38b52826941a1e09cf15c048e8e19fa0d389ed1c77742cb12da38b6e8220c2ed925a38f8c820627347159b04bd85dec12722603055e4ba8e1802158d0b6c834147146174904648595c3aae0ad711ee85862714715710ba1883f443fa2b23043a859d4179e0a1f13964ac8e1802158d06308c70c3b4a0ba5063382cbc6cba2a030f0887de47446092b1c168908a74470a0d0aed822ec12f60915148a82b8c15e9242384b585a6c3bf62c01148a855ec3af60b7b059587cac19561ddb065d85b6c2ab6091504f28229414e229ac98e1c30042b1a17430fbc8b50c3b7a17bd0ff382f0c48061f3d19fe8e30c44060d389c61c3004141a0c310b20878ac12560cdb0aed822ec15ea09150b4a829c413c92d4386008a80c58862403148a8b0043bf617fb0ffd824ac3e560cab068d85cac123633ad1dd64b10e18021571066885b442be217f1069c878e418522d830b7182b8c58021dfd0efd824ac2ef52d838ac685d0c141a291504bd855ec3af60b7b049582cac3e560cab05d58286c10760abb0f5d831ec11f60b1b0eed832ec3ef616db0aad82f3473fa1f151a4685d94182209e50eda859c43bfa) (ReplayFast.packedGroup 6 0x92b0f95825ec2ff621889167c7aec12562ccf84bd8c33a699f17cd055682b246f4528cf8fbc8fd3a619f0cbd194b82af27e9f384f069385bbc169e09270ba78305c102e1e9f0f8f89a243d960bcb04f18284c3d26170b046985d0c491e1d6f12a68b13c449f0cbd1d8082af2589f097b0495878ac70c5384f98878e43c611e204f940785d0a7f1f0a5d18a04be3e631e278e9bc7c2154591d278f855e825ec3af637a1049587cac66ca1dfb0f7d8d7da731f1f4714c7cda3c631f2741042e829744d1a0cbc9b47c2af45cf2097b1bd082b941256083b0eca4b23e1aa2348f85f08f412491f0975062a891441119308f958782bec3df6092b0f95877ec3af636509587c350c1286250f04bd824ac6a1f1dfb1afb4943e681e158c9c87c311c174e29489887c56343c560aab1ba9824ac2d56097b057d82eec197a0d431c078250a681f0cbd055e8e03e12da3a849407c7aec2b76092b0f95825ec15f617fb1dfbc32f4157a0d4304a185a8c62812df78eda8e7da6bef158d1e7b85d0a73ef158d0ba18a5243c56172b0555824ac3e5616ab057d85fec17763cf786a18250c19fa1f7d1de04e3de2b1a17430f818220c74413f778fff82d547aee08270af38293c2fde35d70b4f4f5de1002098d163b85a941a1e170f0ae785cbc3d6a1da1047c8d25c46120cbd055e83154652e0cce963bc25c416862ab70f7c877e42b1e0b4f0f5a8768411f227b79a4b832f4157a3f990ace82bec12561ebb0efd8862472020a8f0b5b87f845ce63729060c49ade135a1dad055c4aade7e6e1f8f0af78835c3e3d2cb78400875a416d21f290ae485a02616f0cbd1d4b82af27e6f233705a885c1c2b4e1767040b8ccde2df225d6919bc76841802157115eb833443da21ff10404857c4182e1eb5047c898de2e860a0d1a4b832f4157a3f99057d85bec12560b2b0f5d877ec16760cbb10c48e1643faa09a30b7a4af5e73ae162704a78307c3d3e35d7847c8975e511229489cebc55c44d121ecb04e58572c179609e30ef185f8c14261e930b0582fcc11a609551eab8302414120d27106bc7ad411f22f579a4b832f47f320afb049587aec3bf634809eabc200412e229570470833842ca129578fbc8ad646b2e3a57172bc2eec2d560aab14a44e95e50ae174f14a4878ac2e56092b0f95825ec2ff63480942bc7ad47f2e2197065e4fe5e3af634970f9587bec128636e905fe87fdc11621df5059a4d65e3c3e1eb5174b832f44a32219798e08fa5e6d0a0afa974bc75ec3e561efb17f44ea5e2cba0c5d13464ca5e14ba085d13464f25e14ba3914964bc34a41331349793a08bda46f423364944bc26341a523e190f3485764145a0ab904d682332562f1eb5138c4cc5e2b1a1dfb0bfd824ac3e56097b0add895041579311785a1879cc1196228704e24d85e402e0bd6930bc26343d9615cb04f185f8c2fa6098b1fb3875a416d21587180bc5ca4579120178bc38bf247ece17e304b949f9e13920b689df3c263416860b23043e8f78a7bcf098d05a185f4c186609e3040985a2c3d960acb0ae187e0c2f06087d06018233265cf0855144a48b9e16d209c904008263416d21d690f6485ca4165229669fb3c2f8c1066098b05b4827245f4d2b6784008263416d21d690f648272411521f2914b3cec4c119931678aee8296242cf0a051e338278c2fa61e4b0fa582da43f0609c90ebe4f19e1686168b0f658ff142b860c8d13d38232c654e0cca97d3c26344e2608cc93d3c26342f061f830bfe8fa9c3f1a1d7d04a58352c3bc617e304c982c2c694d3ea784c68233413920b690fe9820cc654f1de30bf18342c2b2634a7973982dd2494f3e810eca4e29e2bd6159b0f1485ce2414f0b43186d8824c79b631271bfc85f4c186609e3040987b2c159625278bc187e0c18fa2f469893c200412e2098d182382a043ea208d10bb882c043ae2374713638278c152608730b4587b2c105608cd1ac582da43ad20c6d045487eb42e521783066585f8c2b26097304e2888ec17d20c6305fa87a442ca126c784c682d0c2fa616730fa5875a4138a17830f02831b4518f08cd04c585f8c2b962f478ffe8570a6e8f098d05a18d91c13c617d30fa5875a42f061f83063687e8c18fa08cd0ae18262c2fc615ca9b23c26341416168b04668d62c3ad20a6d063685cd2688f0c611ab84911e131a170b14098222a608f080104c682d0c72760aa504d28291c120217010b26896ec18fa1e7d157d88c1c710e3c87064685c2c111609e30bf187b2c199615c31143c7e8c2f053c8784b882d0c10c625909243c5a642ca1388785a18ca44191a2b070bc185e8c2b8624a9134c87b2a560f1f4b04f18ff12460f097105a18fbec6bf609e30ee985ccc3d963fc50ae1832343e16088b05458778c2fc60a130bc987fcc2ca608330665875cc19aa0b690eb485e0c138a1dd105d18200c13d20bb10b5485c243b3135fb85c985fcc2e160cd506468b9243ba13efb84b882d0c2d121d85168c8323255f70b431abd8570c50921ecb04e58278c3bc61e930be9859cc3e960bd305b4875a42f063d7b045c826142d513d7b84e282fa45d65357b94bd87ff42f05397b852e8568a52f709710fa58332c159609e30bf18204c1aa61dd30559856cc2b260973061987bc42bb20b690eb487614138a09e905f488eec100616b90b848594247770b430b548fe8c1746356292ddc25c416861f830fa58232c19960acb0b658278c3bc617e304098284c1aa61ecb0bc987fcc2b26097306198254c11aa0b690aba85b243de215c3194987614176209c50b8482fa42ca1393b8400825c4131a243b1ac5875a443160c6d0470833847e361782911dc2d0c2b860b850f02827124877080104b882634168622930466875a42d161e8b04c58278c3bc617e30fa582f4c3e6615cb0bc187e0c18fa15c30fd182e8c10062d53067082b841a021d990b544f36e131a174d0fa68309c3bce0a4d16a94c36e1002098d05a18a5ac6f36174d0f5e856f4184e1de70bc6829344bca22930fa58232c19960b690eb48278c3bc6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97b06038201c722a21a4b8d0c55c412f6157b049582cac12d60a1b058d858242dd21f05048c51a862e0a3914bd50c346c1636092b059587aec2af664410b6e822f2f94372c10b04572862b1a0bcd146c855c42b1a0c070ad182574179a38a70add87f445ff150a18ab8826ec2b760b2b0f9585fac18b61d6b0bd4858243d620c78bd90c281413895b21867187d8c3c454b219bcd8824cda42243b11898ee2afa4308a9068187ae2da43097105028fd9c2d9217e305b485d4c2da6088b0ae59c48654321ef13090c25c43e120c890b449610419194e21964085e72ec43778113f3558862b1a0bcd15d288b3af443158d0ba18217414ba3178b910c27743e062b63198a8258af84317d30499859cc3cd26b010b8c82712c8431739056482862f043174304bd8fb9412561f7d189a540862e860a5d0f11877ec17f617fb049582cac3e561f6b061d85cacb7831fd126e083422978309710b458262c13c617e30b8585d4cd4020c8ca6e0c300414221e150b208239411421d94ace0c25c42d16098b04f185f8c2ce617531b605fb063c2239ad17dc834642fa26300ab60c55c42e860b050b82858243c464ac184068fda2e5831e232960c29743efa0cf50ad15f3063cba1e11048c88d8c3bba16e8aa60c9a3446c564c18600855c42e860b050b82858243c461d8905c4827742f2a15a106725bd062b1a097b0abd824ac16561ebb0fdd82f342fda085d067e8d30418021571045282c142e0a0a390b0482ab4b2821e6518c45e506101a1f88aca0c5d0c2dd61dfb0fc494506101a1e22b0a0c596c2ab6092b065587aec16f66440bb20c25ac3ad6092b0f95825ec2b766440b520c25c47dd23f66b920c56343c560aab049585aac12f60bbb05e685fb410ba0abcb220c5634619e17ed05e65610612e20b430f06855d478b21ef0b020c7bc419121f090f9057e0612e20a89044487c82ef030b430be987f4c10660c3304f18778c2fc608130f658342c11160acb0fc185e0c10fa75818ae185e8c16ea0c8ca2c0c2d0c4526268b0fa18f79a93032d8105a15c606180215710ada82bf42c622c5106a182bec2df615fb049582cac2d56096b0b1d8766c16761e6b1a60879c43d6209b10b04835542c820b0511ec820d289030b430691855f2b10316f90b215a206112a15e4a440c7b8c17c609e30bf185c2cfe0315cb0f469e8042d194f01844591c02ee03168b04f185c2c8e03168d3d80cf20412e15b019dc88c592d60316c9138252c063bca0b94b980c24ac62c953018eee8c522c6034d010ac650c063c320d190b74857145b494d01865682592ea0316f9121f5540612e21ee305f18278c2fc61e930ba98a34412a15101852e833d43e2941018b428b25afc03097115e782542dc03097105a189a244c89560184c58d5148c0317e31d6c5e80612e236a105a15a8063fea1ef0a500c25c4168617b50fda8223284031e93152c88252b803097105a185bc43df209f90afc877e4108e09a70ed387c5c1a1e158f05c785e3c2c9e1e4f05b88230c1986211f05f28a7fc14f21d7905a785b8c5bee088e94ffc26347bbe27df05a785b8c7fbe1e25056c85b642aee16b7052a8223c56fe1ee30af18278c3bc617d3049987ccc605e25e30ed68f1ba56ff080104c687ffc7c7e08551f9f827142e1a0d0d05868c6fc140237cf0f6482f8412660d3305998278c3bc617e30429823cc3be60a0b05a587f4c17161e130f348fb641a520aed05b282c0c185a16c11cdf82ac43e6939bf8ae882554126931bf840085a04165217110f4c85ccc13c60b9305b985fcc3c96379f1bd1821942d92157d0ed88a92c58dd3f3f8400826342ce61e7304b98278c3bc617e30b99834cc106637cf181785a044bc60b291e374f8fe1002223f0b408df3c17c20d3310c083542447f0b290b888254448b21e98921fc56d4707f34971027832f44dde21889fefc223c3caa37df946f8a5224fbf17631f0f827147532168a91efc8ee419b53ddf84c68ca7c4b3e0b4f0b71823e4111e1e5514af8837c3dc60c1304f18284c2fa6158b0eb4823342e521577056c8d67a51bf0aab1d008bb3a41bf359f040082b642db215770b5b8fd9c2fc60b3304598df3c2d020b290b8887a6252bf098d0fff876345b3e379f04f185ccc1896359f056c85b642aee16b7042a8fd9c139208dd0bf187664166608510bf44de7e2fa60933181785adc2db21e5d0eda89e3a5b3f3c9f1acfc76d4709d259f8bb1827142ce6097304f185f8c2d16083306658b87c44092a9f8ba085a02653f088f0f2a8f47a793f0801056c85b642aee16b71fb388b9c2fc617d30ac982ccc13c609511be787b8c463f17110b404f47e4a3e0b4f0b7189eba4a3f17631b0b85adc2db228cc908fca87c151d3e1f96f4826325c3f098d1109878b43f053a1f935b82632543f0c5518f7829e4158a1d7905a785b8c7bde088f1637825d43d1a0c8b04098764c2caa2e730b5b85b6462993def93d78223a5bdf08010f4985f4c73df09510f10875a263df3aef0447487be409e3497065e8e4044ddf2e591fcc4ebbe131a346f0f498264c2b261d9304f18778c2fc608130b9985a2c1a6608330ab9827142ac6176305a789ebc11f21655163782d543b6a28cf056c85b642aee16b70ff08c0bc45ce17e90466831a478df1ead04cc4b1be4bae1e8e9a37cb9cc1aa209510b5b877842fc20d110b6c85954775d27af999b88ba2775f25af045a88ba4156a0b4f0b7185be44f6d25af955787b8c13c6167304e28558c2ec63f7705a7876d4519d2aaf840085a043f8217110abb87774515e38af92a68b002515f0c010ac685d0c5c4a22590b20825ec2af6092b05958276c10761ebb0efd82c6c3bca1d9505ca85d94179a0c5d0514888541a32080d1bdc4c8be2b1a097b0abd824ac16561ebb0fdd8a73c1799302f84c68272416d21fcd0ff44df3e3d920be10bf44ef3e2afa1ed495e7c32443de133cf859485a02479f1db5069385d3c4012386292e7cafe413921e6894e7c599410ba0cfd1a674fb3e17c20a189767c78ac2e56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43891aec87b8c2bc60be306098278c3bc617e30509859cc2e161f4b06398572c2b161f830bc1823342ffa0a030ae1888ec2e460b2304e285a2419194b899f0f8562c14260c131aec50e26c312098d1aec87b8c182609e3050987d2c2b1679898bc197c241199698984c682d0c2d161ecb3798586266bb2418985a187b8c17c609e30bf18242c2e161f4b0ae587e0c81121782b544c263416860ad9058b8d7643dc60be306098278c2fc60a13048585c2c3e9615cb0ac58f87c3f0617832f84823348113087d0b3e9d602be13098d0b9482eb443c577098400825c4fc1215590b6c82b64122e0b1706249d3c4fd6269b10bf18f87c11da15930ba98562c45260a130609967043de208910b2882fa417c233cf0f345f826e3e21ee90f2e92fc4162e1d59210483124d8121f6d055e855ec16560b1b068285862841316251600896542c316c098400826341686379b2df89160416d21d690b9482ca4119a168b0ac58278c14261e4b0fa58304c3f0616810ae4875f42e4659c0adf8c2004cbe2098ca5f8c77749ee208bd04bd855ec12560b2b064d82c6c14b215c50b0c597c6ef020b690eb4878b417920b291eb15c7c6122e17593a7885f8c2ea62aa13f5895bc4d3626770ab78c7db43ef27cf10f928d30412d6176b049585aac12f608073e585f3c6fce20b170eee93dc4c9e174f184c58f87c7ecd64f1bf5899dc43eda3e1f112c8262c12f617e3049585d4c193643b10ae2829629ee31fc516008e5e414b1677184b88263416863f6722c08ad9c727617e310c5829cc12e60b0b0ae582334a162168b0f458271413c61de30fa58c45c3f0615c3111d85a2477cd7e71b4d887db47c3e168b04c58278c2fc6090b0ba98572c554259c106029bec43f8a0ae304718b0043bf60bfb049582cac2b36177b062d833ecff6250b113ef85a142e2e0a830fdc5fec616aa1dfd049c5bec68762092b0acd8596c12f6177b045282af4150a27df285882d54668a0938a1d8c25c42ae2096b0efd9f2c42af60b2b0ecd87bc4161228810f1c5a6c67ece17e30ba98aa84fd6241b1a2c088b9afd630ced10499d882dd6309710fff8354c2e660c4b0f788237479c55ab185a1877cc14161ecb049a8570c18fa0954be58c893c2e855cb18aad9850419561eed05bd8c33ac96309c10f14512c62ae215c50fc28568c19ea1608b858c29748d4150b185a1878142b860b7525e057cc6160a3880b798c570c2ffa08ccbb98c576ccc621ddab398c300414220cf5068482f045f714b31860185e0ae66315710f0482442c6630aab100485aac17766d318ac6857b4f86175318600855c42b760bbb0f9585aac3ad60aab3b185c4c6180215710bfd8201c3e5616ab0b9585dacec63164104c885822cc63092b0595855ec3d761dfb160085634117a0abd0b369f0c6103a0bccae18c562418196c318ac88900a98630c010ab885d0c3e0a08850b048788cb282080d25608268448896031860085634135215a90b2082f342aba2bacabe8d6c842e8567d18ab885d0c188a0a450b04825ac2ed6092b0b55825ec100e3b39045e5b74618da08cca6e8c25ac2ed6092b0b558566c100e09390fbe8788a93a3158d285082f32a3a31da30ae1587461002097106849b1443cea44e104f187b8c1aa616810f9887bc2b5a315710ac685d0ceaa2092b05d58216c10761dfb34c88788c13e20a110f818277417220c791ad2879b416da5d512c40876542df6161517445bd462b1a1f7d052e9d54412561ebb2ea882f342c5217ed0f3285ce4155a179b0655821eabaa316dd0f768fb941679755186008566c13821738a2a8c2844d8a255e10475833ac15d61e75059587cac195616fb05cd85f6c952223d917dc59946f4420b3ca328cf24489c17a518ba1855ac2ed60b2b0b558341c100e09630f115f1462aea349906465b146142232852af05d1462c16174b058187cd288a3158d067e9be4418d6092b042d87aec3bf60bcd1c7b82ea418f16f918600856343ce20aa10b508210c14860c79062d8296c16560cab04dd829ec5b460bccaec8c7f442c6269910495826ac3ab615db045d90a44fd2169918ab885d0c12d61dfb3f88945042c117e918ac6826ac3ab615db045d82bec9522509104b282cb414e20d42a548c78f4b1021f0304419e88285230cfd061c825944d1a50910f1e9038411060ba9047285db418f20a7b06558296aa1230a0d057a824443e297f118ba1877ec120e1e230f818d02aae234511060059c46131a158d049485ca4119a17cd1c53824ac3d7628e918b25f446165209690af487a629a230c01053896444132245118b20890242ec15911860087e242dd609eb0495832ac3d560afb051d85d841a8616a1061e85e52cc2320390b85518461802158d0ad18301c140e16070f03824ac16561f2b0655878ac2dd6157b0bad876ac2fb61641048885c543e2a099104b287e24165a1e95059e57f86131a158d05a18e29c2e7217cd04ae85cb42b4658810f3a82ff4191a170b04f185a2c3d963e63046685d742b8555e18400825c4191a170b04f187b8c1aa641e10b4085a443de141e1a970825c2fdc316ad15e457b863d627940b770d8c0412ca0cfd0b9c55b862cb6155b0495832ac3bf60b7b10d252b8612e250e105a154b861aa60cd316c950b861aa60b5304f18778c2e160c2b06468318c509144e184b882d0c2e1617cb064682a8ca1c315f50efa8964281c3158d3d1082f34108a1f0304dd8b4e410f167618ab885634c282406135b0c55c42b1a174318678cc5c12f6157b0ebd824ac16561f2b0f5d8281c3df60bcd067e8590c3e061e230b8294b04706a08a4bf30c563414ba085d134694984f4420bcd042287c0c137620c505958341c874152618ba187bb4110630cf04bd82dec12560cab0efd8241c2ab61e23042290e841149486184b59d90412561eed1667501862fda0bcd2a6087aec2e0a092b04528301c3f0a52c10b0456e8612d67641049585b7412f608bcb1d0c7ef43f0543a18ab885714160a0963040685822eb43096b0bb5824ac2d56) (ReplayFast.packedGroup 6 0x17e306a987b2c11166e00a53cc7b8c17c609e30bf185c2c2ea615cb37005b1e61a56172b059587cac15361e1b16dc5e1e6190a23c8ac3cc5d0c3c56172b049587cac180e17fb0f1185c1441516fb98ac887644de9177b98ab882834b86167b98bba829745f717bb9855482e62b7731d6305b1835143e8a0ac535148b23a877315b528945f6e64f125db98f498764c13c6081306a987b2c959145b98400826342d4a09cf1184526e6132e1eaf045787ddca9723658bf5cc5e1444895eb98f498764c13c6081306a98322c8e0146b98f7182f8c13c617e30b8585d4c2b9670b8b15cc56342e7a0959062e8ace2d9730a450eee89ce2e9730b593cd4552e63d261d9304f18204c1aa61ecb06459c2e614aa6e010457582e6177616ab05558b112be734f390b718fe129e7351291fc25dce6196a0caeab9ccb114458217faa39cc7a4c3b2609e304098ff1419160a8ca99cc767412fa0aa2a19cc300c4a497d39845a97d62ba7309712aec830943c4a0ad90b6c87ddc3b6e550138d487a4c132615930ec98278c3bc617e304098354c15e615f30f65820ac13e674f1064589a242f5e7c390f0289b04d4517c3984b882d0c2e8615c30ed1856143c466a290f788ff143efa0b09044885a34151a41e1045a879d46fd20d430af282bec2df6092b0595825ac16760a073fd48568c115e159d0ff0825d4102a0caf0bd289012abb31db12c6c8758c16c6176306a287d144d1217af351482f2c2df20a13046991b64115e56d986a885f847a0946d984b88354412a2348f0edb87bc43cba0891052a96e843eee5cb1055e834146982157b04528c3a4739958d9b7ac822d4beb23f84b86cda6243afa1d82b06cc7ca416520b84bfacc5c6419d15f598b7c9faa2deb3655906a985d4c13c617e30be985c2c3e96098b0f4685a34ab3217af1362877d42bea08af142482954ea020caeb2acda56413c61e930b858f142d2b308010f718344c10a60cd30ee982acc2b660a0b0b458312c3d9632510bf187e4c2ba6083304d98202c1a960ccb2acc85ebc2df27d9920b4828049f321e8d06458204c3b2630890400826349e3208cd1cec827243b9221d915fc53e66100209713d8085a343de20bd1064587cc43eaa0813069a8764c12420950beccc2004afd20a0f358c9c6642d01559984c68f87c440a52c90bc1875a493331e2d36e85c6661002098d05a1972643cd20b691f6c834843c4217210466820b4185a7181065787b54f60215750f9a8570c3f4641e0ae4cc2004131a7b010b468322c10261d932f8c9c264119a0a2d1cf75c266131a0ca90eb2875a4135a1f34af8cc20042c420950a78cc25c4131a0ca90eb2875a4135a3c810f9a5ac66100217430500900642f5e44193b0c82b042e820bc90ae487b243b6e71810682832bc9c321ed50fde855f412461e23042287c0cce525880a70cc879442b1761984b88263416861e6905b48fb642d5208cd0416830b4e3020caf0f6a887942aea15c30f788761411221e88a20cc25c415621df50b8485a34191608130ec9825428033098d1f0f888142f061d6905e49b742afd3080126b485a04ebd21e8d0b469b80443ca08af065782954ea0217af3a788da343b6d75e985458284c3ae649e90bd7987a411623290a4f4cf87c440a0bc91223587a6131a16f930748576457d21f77237482f24fa4208cca374c25c4131a0b691f6c82334105a0c2d3e7487a143de17ce985a185d0c138a16b906028240c2b86092306518788c3daa0a450657856d4a15160e984b8826343ffe15c93b34879a47db20d290466820b410721fd90f22858143e721ef11fe28f98c3e6a20e9064a833729ad3097104c687ca43cd21d690516823342b5a09ad065887cd4bf021ef0a0b4c20042d020b4115ac877d442b1766984c682da43ad22cb70ee4970a2b4d31571062a822bcb75217d3150c8278c1aa60a330b9987b2cff521db7047487974f98223630b0482d743bba1f850fbb90404141d7fa984b8855c4168617430f028570c3de21da305849f282b7530b690564976a43b6e53a995b388b9c141e17850fbb576a63cba23630b0c8fa542dd155a98eee82962cb530c551867822baf3536ac92cd4c2954115d69a98b3c9c604141d71a984008354412a20be1118f5faa6196a0caf36549f0a43d7615bb0edd82eec12561f2b065585aac18d60d3b0eb5824ec155634c12a145b2a658a27329285485f145fd20afb0afd824ac2d56169b0f35998a2a15320c533948c084fe531dfb0403824ac2d56165b0bb58ad12ce530afb0f7d824ac3e56096b04ad8ad12e6530a2532948fa445fd20afb0b7d824ac1656163b059d950a2ca531ebb0edd824ac19560c6b069d824eca85151299622878ac2e560aab049587cac2d56097b1ec2558a611223b30b314c58c44ad21e7104dc87762d4531e930ec98278c10261ecb0ab989062f8533d710ac6570a6182608a905098562c11995429860082bf42c621e7106aa83284106a15c10b20540a662ce1e22b014c300478f20d08bfe4caab4fd815fc98be682332df932c9913fe53f263d261d9304f18204c3d960c8b1f6256f26879273c914a485abae793294931e454f263bba0cbcb1e4c323c5ead43c98f1582aac125616ab04bd82bec177634e8b2e4c30042ae216d112b4567262db221eeb4e4c2264103149c99243879a2e3930afd06a1885a4167141c9a7648322c10261d93356453b268d920c55144c9b802cd93086d05b251b261aa609e30f499ab2618aa3658a564c322cdc0172c9862a9a322a593098b06659c3228593096b0eb585dac12561f2b0b55825ec2b76080716925e3262e562b8510045a326694a35453864cf87c3f0550c98b958ae145c4940c98fff87a64ee921598b7a4c300475821570bba4c561411b9574985cb82364b69277090acb56d2618926a8925c498624a49209170f2e92fc4162e098d1aec85e843dc615e305f18304c13c61de30bf18284c3e261e930b8587d2c3e6617530b198572c2b161783047482334175a20d90636831442b31524984b8826341686))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f9584b8855c4168617430fde8260c126a160b0ef182d4c13961ef10ae182c243b4616090f1182c1472f5759584b899c5418fa15750efa82354792217f2a4cac5c2c3e1609e30ef1912543fe60c7d0aba823529d2b60f90b858278c892a67150efa8ecc2b52b16f92e025aa562ac617630b9785be43e9e161d16fb5f2563d2616731bd1915142ca1749584b895c54e12a2290a24ac2d0c3d962f471fd15a25618aa5db904a85c256192232e6a84ac2354191a4095863e92b82fe2b0ba90bb657c5610021681040882ca4d2295715842a9bde2ce2b1575063e8acc419195b1584c682d0c3dc60be306098278c2fc60a130fa58572c2b163e1f0fc185e0c2cfa0c7d3798564562cfa08ccb48ac79a43d3215e904f49a8a42ca14115a0e483154fb720ab6b70ac2d442dce17e704b3907242d4d4615973983154bb715a15851b834dc3e6e08a71bc29f6e413ad4215847c82bf4b7920d4306129f9e2e82b72f9247c9d514af4a17e3379256056e5ca08b5377292794164a16d92ef29ff9646d22ae937f2c2994f8ca1e6114a4878ac1156092b0655826ac1a76093b04889ccc41aaa1f750bea577961802157116fb8334415a21e710635824acfdca1ebb1f4852796f19230cf2f728d25c52927ee5865a8759abdcb236914a45bb96180215710f928b0043bf6092b063589534d5cb0cd10568879c2e5cb50e50ab185d8c3e8a6ce523b292392d9cb48e50b6c9639489ca64e58bf38b7da89cb5bb905538b7dab1cb1e9f2ddc825da91cb3f7711e78a33aa1cb72f9247c9d514af4a17e334b299594b78a6b652db291d9615b216d92f3256d96f1926544b5b2d7ae412a20d51068887784aaca5ac50fe28589411c60ae333d2555962e4a4164b2b2c5b9c2fce0ca737928305ad2cb16e316fb85b9c2fce714520b2c2b642db25664af32c263416861f1d064e98be2accb7a650b5396494154d7a6596fb97ae4c4ca6f250bfb9c6a412ed62658aeb9c6a413ad7c658ac685d0c14ca09b512a68a5243c560aab049585aac19b615db04bd82eec13ca67b90bb28788c179a085d15b15de962eca1d94abd2c5d4c64a167a58ba19e294c94a1e233c64877ec17f617fb049582cac3e560d1b04bd82a6c2b767ea520d2983e42e1609e306a9958a4f9f217f73d52825da834b5aa535425fa96c1f2170b04f18354cac527cf90aeb8275cf54b1e5d1c7c56a963af21e790eeb983e42e1609e306a9958a4f9f215d704eb87774c0620958b252c787ce78a0936bc52cda142ae217430aed97c9410ea16750bb7829941a295f25bc648a522de4b1d792acc53c962ae21743259282fe42ff20805064787954bff14b25852a9cc962b1a692504e6857343c4e1fe705d797ae4429a2259148a82fdce3521e76ac92d7ae4e3516925860085634d84a17490fa4823242b2e5eb904a8835441a221de121128245ce3525a25858b889644f0a3da2b912c33e43ed152258ff59c5e4103542258f2e8786457ca2914b612c30042b1a53c50ad287694179e0d2f38125609613ca0cdb38bc85b6ae04b5eb904a8835441a221de11b2e879742b6e7cf938d4935e42eee1ef5298056f163e6e1e9f0ebc89792e78b1d79354254f16b58a16af21e2d0b24619e697904bd82dec12560cab0efd8556c168e16671a60930143b5e0c372aec829e43af216790bd78283cd6c216dd0441949843efa5880ad62c55c4e28a64c505048589c47be28df18679a5e412f6092b0f5d877ecdc8964c58ab885d0c6fbe0875063a859d4183e434505b0824dcee8a15930bf195664da89774584a8835441a221de13c028797410ee71a90b7b87774880a2258a1a2db5143af20b61049b5b5163c3e680514a45d5163e9626510665595162dce2948a2a2c2fa4138979458400825441aa21f11327c5c5162fce4844a8a2c5d043c421680a0a2d7ae4f9f26611307c5b9161802157114a485b843dc215e12a228349c848a0cc705b087a1c888a6a84a122c5634136a0a6504f28b9e42eca2540aa22c5be43b6a298ea222c29e43af20d270eda8d7da908b0c010ab88334415a21ed10404857c4619e697904bd855ec3af6092b059587cac10760abb0f5d877ec3bb60b3b065d859acbd72095106a8834443bc20b61065391214ed0a09b505329d4042faa0835060b879d43f7a345929645da163ace5a850b7c876d4950a1e70ad42c305cd50b3e1f105352a162b1a27411ba08350c128639fd0f8a8599415ca0bcd0bca85c0cef714485853c875e4182e1db517c752216100209710ab89d414940a080904b3976e412a20d511b2c834442fc216a70b408777444b20b1104bd87bc412564d7904ed820ec3dea4b00ba82c2004180209710ab887b842bc21f472edc825441aa236590bf08761c2d021ddd112c82c4412f61ef10495935e410761ef505ca52816c40a0c6f2902c8024529162058400947e412e17c059f429bde2b80b29490eda8c43a980b1eaf0fa78323c2d5e4df8a202cf92417297805855e895642e2968058f159c904125616dd04bd832f2800b176f0ada96f22bff35eb904a8835441a221de125fc875dce3521eb70f2e8ffd297f31ddd0f2c89e14197963f98f498764c13c6081306458cf929bf34af90ed7917e4f3f20996a2fcda7e4f3f316552cfcd8cc4651169f98400825c48df251f9aedc987e612a20d510bf085a0416221ef106a98278c2e1626c4a37cd6be4115d7af98fe48e652b5f30a5531988b11295f3573916005cbe62d1634c504c558be618ee44f90f7b5f3e612e21ef10400825441aa20b11327cc2f842d0144f9aa809c6a43d2609e31ab1523e62fa626510419543e618d61e70b07cc7a342d1a1575257057de62ea64f00b7bcc7a342d1a0bf52ebc55de617c63c01244051de63efa0a5d0b2182bec2df6092b0595825ac140e44b0bebcc7df41a855d798bfa8a122daf364b10600535e61aa608d304f18284c2e160bcb134485a32d2f30afb0f7d9c5e612561f2b0efd875ecf9617e798b7d8f9a42e716e798bac879a29cf317d3333c820caacf37c291692599e613c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161138985fbb6ef024580af76d7a343d0617633696913b4180a0d052d765ebb6156a6c08ad76c76dce5da1f6d2e765cbb6859230cf04bd824ace9da5ced855a9b3b6d3627eb133b85d3b67c3e47f52ce087dda89db586d0edb9d3c42fc6175304b98572cceda42c918678d30416f60cab0aad87de41149676d8ac687db4e09a0caf0fbc9e9b42fba085d052e958843cda7f2905a185d0c3c461da30ae187814138a416d1a60822942cb6092b1f69929b282db156b05b582cac19560a9b048d82ad415d269b1359a5e9b6e4da08a53ad08d30294db40f50fbb5c9b62b1a1e5b0aad95b8416560cab0bba8281c16f615a3045e85bf42cda5620ac36c7ba43cba5ccd3cd687db4c59a704d06579473412f6157b05bd824ac16560cab050d8326c1636155b15a285634ce5a1ddd36188256412521e6d0eb48ae942f9a0ab522c05e6b6f19230cf04bd855ec16f6092b0595832ac14360c9b0efd82c6c2ab65d3915a282494ce5a0b190eee9b0c412b2092936568f87ce09a228d06575b2b6180215710b4587a2c13c61de30f4985f4c2d261e690564834643bc21e110b08859442c121641058487f043d21672d8fbb85ba443320ac9055a9b02411da0ced1149879a42ef20d2905075b4b62ae20a850ae2877142f8a7f4d0f2e97334ff9a30cf04bd855ec12560b2b050d877ec11d60b1b05ad8776c140e6c2d0b74824643c2216092d5a85f4c13c6168b1f0f9c13440e96c2d8ac685d0c3bba0a4533e88788c3c22510133988aab42b460d190656827f412c97fcd8ba187db4e09a0caf31669473412f6157b049582cac143608eb058d8776c140e59cd0b7487774148a67d10f11878447f2a51010eea9e1e2b39b15710ba1824643c222c34a8e6c5634117a21a50eee859b42eea2ba50b9685bf42b460c070f03824ac19560a1b0f8d85ba4433162cd8ac6877eca99a1ffaae66c563412d60b6b21649533612560cab068d825ec123608bd0eee859b42dd22ba50b9688662fe9b097105a185d0c3b6e74f10bf185d4c12e6088b0ae582714140a1e050f788570c16121da328a6825ac2ed642c9049585aac3eda0c0704039c1343c463c970657545362ae21609282694ea42fa61fd306198278c3bc6081304a582b2ce09a0caf10b39c3643c621f75045a85f34ac4216dd2810961e4117a157b0ebd82cac3e5608eb0b35980a2e09b16b5105354136180217430fb68f87cf19230cf0b45825ec2af609e3049582cac3e960c7b0efd823ac3bb60a070f119c2c414ba0cf5065799cc42b4616b50b2087ef43dfa0b832b1082ff4100616dd04729fc54141d5e8d8bd792184b96275750edb9d7d4c21a510d0ee29ca343eda53a8b946cc33c12f6157b049582cac2d361ebb0efd856ac3b360b5b0eed832ec140e158d0bc89d404b21a1f77117396c34141e530d069482174dcf20bcd04e485ab44bc55b0d8ab885d0c108a1f853e5054c36141e1dd906949b9e415921e39049c830c43fa21f7d067e82594a121590d8ab885d0c148a0c453e505443611f22b44b086c20942b8a73f53c648c33c12f6157b049582cac2d361f5b041d87aec3bf609070ecd91fd43eee4ff50ab885d0c2e0a0b050f1185824d32209dd25608283c3bb223630694833f4c9826e7937a082b2416714ff58ac68c20410ba56c105e651fd62ae21ddd1fd287644160a1608b9fac7db4f8521d691173826ec2b760929205a87ddaebeb17d30419823e413c617e30f718354c19a61ecb0ac98222c4d126f750fb69f0a42fda1eed0f5d826ec2b76092b059587cac1a360c070bf582a6c3c3617fb05748d304f9f27f75060285714543240f50fbb8777414b23e9919b29f9843f5140f59360825c2feeb08a50542969a2deeb30cf04bd855ec12560b2b0efd8281cba7234c13a80832bc196a6d7504529fea4150a2a18b6bac25c4180a7120babac5d0c3dd21e5d3d5092ed42fa609e306a9828cc11d208f93bda8d30480ea30cf3a80825ec2af6092b059582fac19360907047582d6c3bb668750602857143e0a0885150c8788cd32209dd05079dcd42d0a1f76b43ac25c42ae27fc9283ac582416121ef0a03adf0a466ca0b5d0eee8d58c3eed77b58efd85fec12561f2b04bd856ecf85230b6a5dadf2d412f6157b049582cac14361ebb0efd823ac16b61ddb05039f0a411f20c010ab8952d42b8a17c52d5a85824555a1e111cd683464e3422fb90ee08c99471ca0964ad5ac7e14188a0a0f0fbb85ba41a523dc910cc5f2d6616e08bd0bf6992d4110a268caa5ac3414568964b58fb69f0a416d215bb19b282b243e561ddd184a88662816b0b2b0f9582a6c3c360ae92ad45dcd62ae208a50f82858243b224c3104ac5acd6ab521f76a59ac76442c11733594b28788aa66b098d05168c0bcfeb21e68ae9ac7e542caa6534a69aca7e4142a0b410ee8594d6119e0a55249a5e4d6798a48f93aa293c92926b43d52a5c91ae4132e159704579cb54ac0234a5273c9f7543eda163d04c682d0ca86a27090fc185e0c4d8a1ffd060185c2c119a09e3043e8bb62a86b0b690eb482b2412524bd50bd79f0a43d7609bb0add8354412a22789049582cac3e561de10688876dc1a360a9b0f0d90c0297ab098d0fc1926642f0563d59c528c92a87ab0ad924dc5f7561002098d0ac68265c980a0d5104a889e2493720c370bf0876dcba721ddd0b40877ec2ff639d90f10824ac3e561d6904bd856ec145a173d046683174789172d58b9285b8c2f5e08af3e6ad580494f234a5273c8265caf4a4c050bf19bc94186d58d5840082634194a0aa50b52826943c8e08670f4b85c3c139e15cf0be787f3c3c5e092f048087e343b626a95109087d3c2f2234471c57948143c4a1ed9056c85b643fae0b7704db981542d9e615516fb85cbac2ab20a7274a83154199e465514a45395614ba21b9059e559563c460a5d059e519563c56172b049587cac180e1d6b0bfd87ffc932a7595224a8278c172617f30fc585e7490aa3293050285b24f8414855a84a92b843cea6f94b02ac26d48b727f95862a9bf94199d) (ReplayFast.packedGroup 6 0x970a711c25c4fb8609e30f718214c1aa60cd30ee985ccc2d161ecb38119e08c10662a190bf18564c3de208910b28877a43d31782384009a4543cd2171116e45c08e1002098d0b9482ca4119a168104e482f843f4a16c10b098244c3bc6081304c987f4c181616513b0c8224415617dc38be9859cc16e617f30f2588b9c138a1e05269e879d4d5860c691bd185f34ed860a5d0fbe918449caa16dd2e505db0e2e865d910f1188c843b460b0914245ab0ee6861e690b8882724f92962c38400834a42d0a50c3050085c44196268c304f187b4c2fa625cf3e4a5a30e156615b30aec832e2a187080139a18278c3dc60ab30ad985a042bb21ec9055c8afa43cd209030458892a4543173438400826342fa622e70f34827243d9225e30b4087ab443c565438efd82fec2ff60807049582cac3e5616ab0fb5857ac2b361d5b0bdd825ec15f617ab062d830ec2e561e9b0add85dac14e208010600825c4131a6a830f2285a14130a158505079360c1a6209b10b20879043de259c106a982d4c2ea61f5304f18778c2fc608130be9824cc16260c7305f18fd9c3c661681299a85c44c1b208cd0eb287c829b070c011d988278ce3061641377091144952234cf1c535c60e2b1a1e413aa88210c19fa0c7905e6824a42d5a7502ab41c30042c826ee1222892a44a1216a83a88198a0c3bb223a3317e58a0e180260830b209bb8488a24a911c5382cf4699e0b5d04f185ccc2d163b3133889420e11220b98b041c300412e215710ac687a043c826f513aa887b0410860cfd063c82f344d1a092905b685ab4167a79030b0482c24792275038f6985f4c4b9e25e311735e40e2ae209f1068482e442c2a1d94a881c30042ae20d313a018278c2fa616730b85827143c0a4ae10646879d4f8061eb104d8858242c820a1106845f00e141e1dd906948f7243c7174038600825c42ae20d530559856cc2bb22be9050787ac4136216090b20879043de21df536285dff6bd723cc538d459ff610aa5adca3fed7f74d57a6ebd0457996f4ba6a63bd3a4a9ba74164a0bc5061282b643eee757d0ac68250c1a861f7d067e935f4125615eb0acd9c3f42ff608070f9585aac3d3615bb0bb582f342d5a08830507877641a5242fd317edb5e43c7142fd84b8855c4131a1fd10b0482c24d4821ef112f18354c145a09e30be9879a2e1fb15710ba18d7dc3c4609bb0add876ec3e061663059587cac19566d790f75875ac13361dd90f1c87f4418621fb10b049d4c43f114d7d8f5d8d43aeafb0c010ab882bec2df61efb049582cac3e561e2b04b585bac2d361dfb04758766c140e1d7b2a3e87f44186216090b2082c24132216b12ca087e2414ba1f7d0f7a8568c98fb1e75194883232a8fb0c0104b885d0c3ce20d310650859043c8209c10b9c878e43f7a1f7d0eec8788cfe22699115b187bd4c052159d3628879d43c8a0985232858ef618020caf0b188b144707e42150592956f613822c78b2ded9af4ba720855374e83094196a0caf3c2e895a4e3020afb192287762dd7b0c551739974e4bb7266bd8efd824ac15f6785d3b9c5aaf63ac60b6306a287d144d122a1916cc9a8a43d9609cb0ae58278c3bc617e305b985fcc3c961db306798582c2d66098b1fb396ee45ce6378f0b8683434161a6e9d059282b643eee289705079c604195e4d3d04e8879c41a62493ca69ec2634f27a37a30616820b43da9793d84e487b2410ca3bcea49ec2004131a6e3d04e487b24119a70990b405b8f63cd23ed9059482d94e8a1663d8b0e876d49bba4a3d0ff39d772947b0c010ab88b7dc19a20ad12fee879c4144a0b2532e48759c907a1f452ddc85c343f2a48e4a41ec5954f7ba278f062a89d04619e0966afeec31ac3cd6092b0b5587aec3bf615fb1afb5ef7687ba096717c782b642d4e55013eee9c6a287bb2e733eeedfb94c7f15ddd92b4830944c6d4ddd8b2a95372ebbb158d0ba1876f48bbb3e9714225e7762caa74dcaceec7ffc153e082738eec579c2eae0a4f0b1785fbc1a3e169f0ad7823e48dba66dd92a695f428dbb2df7172b9cb72b5bb0cb52bbc97ae4f28972dd8ac6877b4183a0bcca16ec58742b2d7cdd8b1982ccc12e6533504e25d3762dc65a94aa6ec56342e860a9d0b4e87b9c113e16e310a682cf2a1bb5db91e62987e281bb09d10f385fd762dc63336afaec7ba43cba08e919b282d743bba41010bfb5ed763ffe0ca50f238219c3d2e170f0ae787f3c145e092f2c6a87d3c4b82161d0b7c8e4828abb080104b887b2c2b960bcb04f185f8c14261e9305f18234c12a20d51364e87bc2acbb1f750f0887c528cbb09fb04a15e9763cba3cd911b15a976462a0abca52ec5d0c19361dfb2814589762caa5bc8a12ec200412e224510f7882a3416222a990b85591765ce66ac9055b5e17615fa08f906a15a1761706082d0bc15c1769f920b42a82ec288416c9605d862a929e280bb098d05a187ff4180615c3043e82332af3b158d05f68287417997b9d85a187a346922168ca5cec7fb4127a083d051e827b446c57d9d85eb82364b8016d9d8afe820d29b3b09fd0bba830d2ab3b294906308d5c4f191799d973482a32b33b096b0eb585dac12561f2b0b55825ec2b763e72af4ec24aca1f16e9d84678599c175e16af3d8e822bcae3a17af0b719d2743ac60b6306a287d14d4520c552b6c5b276162217e10b405d27610020c553e9c929e4bb725d35273c89e241aa209510edb85f84ef6a16812e9c878843eda1d68ab8ec5d8c18aa0ab53e6a5ec7617ca0a552f768558c3f8a1625069285b8c11c62c010bd7877ec17f617fb0ffd8201c12560b2b0f95832ac2d560d1b0acd825ec15361e9b0add8246c2ed663ed0edb82ba4e9e217e306498564c2ea608b32e76855c43eda3e1f0b458562c13c60a130be98304c8fda1f770eee8e3e414b21e593d10824a43b2215a9373c858243bb20ac90fe8878e28fdb09712ce0879143de208910b2882f84be2963ed8f7487974dbda1f6d12e65b7b6e09a7aed0fbb87774156a7eed05b4875a415920929068c825643c22))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee306a987b2c7f8a0c8b24d987bc42b8608b50f7285b9416121da320e48323417220c0d0f11875bc3cea728aa6c5c25c42b1a0b4305068b9ccefe61d6f05f1879542fc6628b0ba98572c2cca0ae50f788570c179a0b090ed185b7417222580ad45c35143e8a4992a545c2ff4e601728b8bca829746ec5628b84b8855c4168617433bf982f8c2fc617530ae587bc42b860b0904488768c2c1216510f1187784a2017f0b8fa292392be1716f90b7191bcc138e08e70ef78287c2d5e161d0eda94c2c1a8a55f2a985c25c42b1a0b43300587b8c2bc60be30ff18304c13c61de30bf18204c14261e930be982b4c3b6617530ae587acc2b162e73063787954a0162d990f0287bc42b861ff5337985bdc45ce6ac304488a25c12521e893e4a8583c1a6217cd3d6982f14b60208833805cb95c1799500ba07a95bcac01757f327f985bdcefe609853cd953fce15b24df2bbf9d86cccd2557f38f498278c1aa66df3059282b642dee40f524d98da1418d543f394a4834c4bd3a1e2ab6f9c5954f5a54df3973995b4c18dd55f38fa289a24b7722d99150c87b2c139615cb0fca8278c3bc617e3049987ccc7ece7de32b79c5bdccde70ad93d6951bce18021571241987b8413c20c090be38789c168e161d0eda97f74de667b7306a287d144d125bb90b868a8643d9609cb0ae587e5413c61de30bf19239412661f331fb382b64fbc61d86bdb9df6cca6e62e730fa3879545f1d53738400825c4131a0b430f498264c2b261d9304f18778c2fc6081306898354c19a60a330b9982acc2b66168b0f65820ac1a6608331fb3855ccaf6609c50f0287bc42b863fc52fd9926cc11227823144b85f143d1209290b9482ca418d20b87069896c044bc6168105fe87f3417c269c9063157ece3b0e165527d9c9e3c4e822258abd9c200412e2098d0f2294cd4119a4bb39f6c876b42b5a1ec9302085a02fb670971059282b643b0e49b304c29e6cc8b673c910f495e6ce12e23039284988b9a936766930f0299accc3676eb304f185f4ca72622e6b759c200412e20d530b999634acd67080104b8826343d2609930ac98278c3bc617e306a985ccc7f8a161304198fd9c3de27823044885ca416520c6920f08978c2d020d31061682f8481ba16c0b799c25c416861ee30af182f8c3fc60c1304f18778c2fc60813050987a4c2fa60ad30f99876cc2ea615cb0f598562c5ce626890fa387954c8662d990f0287bc42b861ff50ed1958cc3b0e0ad917c7558ce45ce6ac304488a25c12521e890b2882e1c1a621de917c787664178a0b5d2d808220c645e6650b219c25c4150a683313608761ad0670ad925fc520ce2ae217432a8982fe42ff21ff905d38213c1a9e0c8f0b0e876d45032098f2d69875dc15b24dd306a29c74cada6168f062a832d4c7f14dd3bce99674cb772170d0fca8fd3af3a769d30f715674ea3a669d384f187a4ce3a72e7337695474e1aa666d33514878149da66ed3ab6985a3a9da70975062a91ce2ada71e553d6959b4ef9f21f953d69cc43c52915ad38400825c4163259930fa2879143c0a60d30be9820cc13c617e30f718354c2e6615932c69c7bc41122165105f0877a447d160d384b882d0c45ce59530f718578c17c609e30ef185f8cd5860ad30ba98572c12520d290f788570c3fee08910ffa87a241a6217b9062d82cac1a562948aca9c200412e2098d27c987a4c132609e30ef18354c19a617330559856cc2d163fc50b0987bc4f04628970448824a42e520b29063487fdc3d1225e30b40834c4185a1e4105f085b042f7209d1042d8316c12560b2b0af58566c1a563a62a7c9c200412e2539304f18354c2e661ef13c118224416527562a9c9c2004131a0933356185ca416520c6912f185a043f9a0be112d185942b327569306a29264e4d122a1916cc87b2c1396261704f18778c12661f333ef155a4ea526669384e28a8645b32167311738278c2e665362a949c26142b0a28491ab490c4c45ce68930f7182f8c13c617e30b8585d4c7ea56893a8499224e3d2609e31d985424e1002097104c694c4c2d0217110594859443cd209c90af487bc44bc60b530f568778c63c553138f6482f84939143138be9820cc13c617e306a98222c7ea55513b31e82ebc135e1667320987db4f8523f670f5d856ec2fc6092b0f958564c2ea615cb0603875ac2ff6268926098309415b21f77173988b9c115e7fa9150c82614d4814c13b74e82154fa7257a4b209d1ff4116a15b506579678c3ac60b6306a287d144d126a2916cc8a8643d9609cb0ae58278c3bc617e3049987ccc7ece378f3ef19ba7487c70ad90fbb5f78e1002098d3c1185ca416520c6912f185a043f9a3eceacf1c25c416865d350bc899ff4dd3a0b2505e28309415b21f77208a822bceffa654331618283ce1465f630be9820cc13c617e306a98334c3d96159304b98222c7ea61e750aba9ec042b861ef10ac282244138a70633fb1c7cc43d115f6384b888b9cb4c609e30f718354c19a617330b4587b2ccac626c129b1c2004138a782335148fcfc16521f193ab1c5a0417c21650b2b1c200412e20b430ba1879143c0a78230f7892b842b860b29044887a243b46168106988788c3c821f7d33885698e131a1e930499859cc2e1643a304e29ab0c3c0a17290594831a495c225e3064687f343cea706304288968ae0c7080105a185d0c2ca20be10ef485a042bc60be30ef185f8c3e6615cb0ecc8570c16ba1da30f1198e8e3efa4e54a1d1c26343c8a09850ac28a124191a1ef53551834c48d461e6904e487b244bc61ead0ad695a8c2e223f530f9082d4c3bc60b12ab51c200443c61680a351c5ca42e32302f12f15aa8e2e864ca32b889bd443c465ad1391087ef42b3a44e0a651c5d0c88a24ae104918788cfe221f03049582becb10170a384c6827443fa20c3104389388c3c8a09850ac28a124dc4622e721918fb644bc6082d06169f37473021ed4a191c5d0c139225e30b568ecc413c60b730bf985c2c3c964d3d06468248c3dea5d910f1187c0ce442085d24e85b88e6072) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd10f78877d418e20c8d3fb1855d42d021e410f6495c44143244510bce99c443f9a0968bcfdc2004180242fb0f408790418621681059482e6416ba56fb04959bd44d32156fb84c6825ec15f60b3d0ace92a4410ba0a1904219fb8493a142fb84b8855c4bcf6092b04d58566c3ab615db045d82bec180e0a71207d85cac3e561d6b283a503ee1802164104d891144766256830efa8248cbfc1477bafee8be3c178a0c2534bd82bec2df61efb049582cac3e561e2b0b4d877ec11d61d9b0ebd951f43fa25e7ab4bdc250c1a861f03044187df419fa268d224d579ee2ae2096b0b0482c247661567b845a97f7484f617c5051282c94418a672913c799af46089427bbb9c8300458a216312ade90852e8f70d11044885c44d0f62df72aed921ead0f70b4523f5521ee10020c0104b8855c4131a1fff2eed91fac115e69a904a2859e4195e0a0f1d988278c12661f8b0f259cf6c3de20b530ba99846c3bc617e30b34829a418a60be304c585fa414320ab10b4082a642b3a1fcd224087904119a179d0b56826b42b5a092312e490b843dea63db04958566c3ab6097b057d8c33cff360b3d05e28309417f617fb040389a3416561f2b0b55833f43dd6172b0bb58257c2c86164105ff826c42bfe179f0fc49764413fe0adf0b049bb8447461eff0eef856e42d4216ff042f8297c19fe0a3f0bbf85cfc3afe0cbf04bf859fc10fe1dbf0b5f822fc1a7e083f0aef960ec18be0cc105cf87d7c19be1edf0baf85f7c3abe1e3f0acf87cfc12120abf0b2f826fc11fe3c850bdf560ee2ae21ebf0adf85efc157e0a7f0f9f879fc3c7e157f0bef82dfc3dbe08ff046f8597c2ebe09090eaf8567ae7b70b252cce8d302c7b7096b3f8882f14cec15ddb845a9b76ebfba08af065a98ef2abb70c5518e45976e3ffe1f2f0f0f8349c2d3e174f044f8305c133e47eb0bd782b14128a0b450b3c8243c2f22641b059285c94178a0c25056c85fdcdeb60c55173987f848aba41c9220d87a4c3b2633a904f18204c191631c93cce825d42c1a16ef20f0858c487e56f5b8eb7879548eb655011a23960528eb708553b4d8d11c100209710ba18798418c229490f15834ac2e560aab049582cac3e5616ab04d5831ac2bb6097b060387bac2ff60bbb29cd87f44ff361ef10448877d42ca21e9304c98764c13c61de3040987b8c19a641e106998322cfec60d310b40879c43d9208b504da82864191a619b0ace879d413ba37630f115fe6e131a17430fff8354cc23609e30b34824cc3f160a190ace87f3456c64e20a9cdc56342e86091137a482c243d62719b068897b843f121e23384d87a5414ba16dd10245c66e12e245b30b285866e2b36097b0bbd82cf42b3a334532105da6e131a1fff0ef082f8410a24f1b05a99846c3bc61f6d053487ccc14960b9905ae87ab411ba1da3384d8e18a8937158d05e69e8843d763091059e5c26e2e861e2b0b95824ac3e56097b0bfd959529e3709710ab887bc41612731b0b04875ac3e56172b1c315cc6e10021fd106308a5246ae21e2b3e32824ac2dde1f6b065a877d41a121e750646957842e161f31154c5846e10020d5305a985d4c13c61de30bf187a4c2fa609330f9982f8cc436165105f09f4442d01621b840085c442d021ec91be787c6412d1741b8f92893cc6981641b8b2a9206a883708b504da8f314828a16eea40dcd11cf1923862a80dc7ffc2eae16e30f6b5ffae1802157106208290419a20ad12fee879c28fd70c010ac685d0cb3ba662b0ba487d2411920cc9054387c9c152e16570eab82b5c17020acd0f6b8565c3ef216e30b0e876d485d617c5051282c94698267293b95855ac2ed60943059585aac153608070f118c59c3e06476aa175c5d0cf6d60a850ae282f144ad21f97389582e5c3caa576b3a35825ac2ed6092b0b55825ec73460807065e829743cc61e22abb5c7e14188a476bb49585c5af6d76bab3b959f9acdf56446b0b8b835143e8a2689150c87b2c139615cb0ee58ad9c13c61de30bf18204c12661db30b598262c3c665e2abf35c5d0ce8d6096b0ab585dac12560b2b0b55831ac2cb60afb04358201c114a094306a18788c2c721f030ad8879c2e8d715710b0482c14cd55446b85849beac2e2e406b049592974b6561685058b501ae12f662c3112c82c5adf571eb12b558216c12560c6b0b2d82bec8e561e70b5d5c5d0c184a0ad9058b96a2c895666ab058493aac12560c6b0acd82bec3c72093904a187ec43efa5eab0b4285c5c2f721f03399a57aae12e2320124d953aae10b67f2b2b55c7ac42f7166ab8ab885d0c2c121fd10f1c8566c3b36092b059587eac3bf60a6b0b7d879c412860d432795856c28957096b0ab5824ac1656159b062d878e43f6217b93f95d8b0c2e2d5f2b849c8250c9e571f7d114c5dcae2e0a1f7d33948a1128e5708a50b1c8350ab65709710f788354c2ea609e30bf187a4c2fa6167305f18fd9c138a5393060282c5cce527d79252e5a4ae162e5a8b31615c4ae5ce60c55351496ee43c0a4ed2af15c5764743e289712f1833a4605d662b860085634f69615a50ed282e94128e0c670f8782f3c185e0b2f0ac0833343e5e08cf0b7c85b8c2c3a1db50ba194f2c5ce60acf0f2a8279419b61edb0495832ac10761dfb04fd8250c1a861f7d0f118598c14c61594a9e5c200412e2098d0f498264c2b2609e30ef185f8c3dc60d1306a9828cc2d161ecb0699820cc7ece26893b659a8a4a66a4bb313325db2e12e2157105a185d0c180a1e050f788570c16121da3386582bec2df6092b0595825ac3bf61deb0ecd858243c461e290fe887df42e7170cb8ba18350cf0ba1f7d0f678788c9da61dfb0567824ac3caa0cdb04f25ed2ebe161e1f069385d3c113e0c1704cf85ebc3ef217911c578d11c8a9639311c315952e3caa28dea2a5c25c4164a0c25056c85fdcb5165e4b04c29224c640279b2af25c25c416861743050699a4c3c0a38630630878ac1a56172b0555824ac16561f2b0b55831ac2bb60c070bd5830ec2d761d6b0bfd82eec9b161e930ec98278c1026) (ReplayFast.packedGroup 6 0x158d0fff9976cd36e09cd0f1387f9c153e16e305d7876d42c3a75dcb4dbd46dcb3b949b7b36e856bae36f1fff0ad7546de2dc64b670ef09ab9c119e5e370f7685fb42d5e09af3e1487aec137615bb05dd824ac16561f2b0b5587aac13560c6b0fb5857ac2b361d5b0aed82bec2f5617eb054d8316c11b60c3b0eb58786c155677370ff0966a2ee6f0c8f229b8599c2f221fe1289b91fac168e08af06218290c158a09450b3c8d304141e72c7056c94f1c3eed45378600822d4a26e09810ec085e442ec151378bc89119c16327f0730e3578de2f221fe105f085abce82e08b50ada96a1c8fd60c8f05a3826bc115e0caf056282514168a167933fe8283c14aa73db2e0b82144bfae48612e589c01cd6c216dd044191de4a4c15fd785e28309415b21f7704008300412e2098d05a19135c3f821e8104d885a043dc60be306098278c2fc60a130b8585d4c2b96158b1fa987bc43cea157505848570c3b465ad722289b35cce22088310f182d742eba5fc9224d56b5e2ae21fd12ec88582414ba1f7d0ad1825ac12560c06b66bc300488a20aa10b2188a1462c944d784b8855c4168617433aab87b8c17c609e30bf185c2c2ea615cb1fa987bc43cea157505848570c46421da32b889bd443c461dfb0403824ac2d561f6b0bb5880c2eaaf08010b4082ca4180209710638829c4ae2215c104e09bd44b5a21fbd067e8210c4d1a7e17049587dac12f60b3d0ace9495c3bea1e0d23285495e100209710ab8826342b1a0b430ba198744f8a249d10b569745c3de20d5305a99846c13c61de30b348978c172644e10f9987e7c185a1dd1142482e6418be0b9f0ed182e8c3ebe1e230aaf85b7c17f608070bff82f7c165616ab0eff858fc18b6176b0aff85cfc18f2160904ff832fc16da1eff0f5f85bfc19fe177f0ebf825fc2cfe0c7f05df85afc117e0b3f061f99c5c19be0b5f0ecf85e243cbe0aff0fbf82dfc2afe1e7f053f87efc2f7e15bf052f82afc16421f3f0bcf824fc3fbe1edeb38bc200413be15df0fef85e7c127e0b210f9f8297c157e087f0adf5745e2ae20b43050682c24fec616090569855acf4a21de305958272c2d7615c30ed183032fc2f0b430ba1877ec6b4a7f110f1185ab43dea1da337588278c2e160c8d0aba8a1242b863ce93fb15705eeffa3cc521f190f12e82f59a904d78323c2cce681705a39b76ad02f0c0104b8855c48fd60b47045782b14128a16792fee98ef4e7b60a0f17c79a5ec178a0c25056c82bec2df61efb0fbb824ac16561f2b0f15825ac2d361dfb04758766c3af6547d0fe8830c4d32216090b208248c14ba0b09055092b84167a1ef1179982d7417fa42e0b573c58743b6a47eb0b3c9ed9c99ce09c70473877bcae0d4ce78ff085954b1ce0c4705d38213cfa4d58e7aa53830042ae2158d27b38b7dc3dc215e10ef89e91c170d4f678f539ffac12ce0b2534bc9a5eaf6cf1fe1056787954de4d4b67a8b387e542caa08cf0b578323cb7720d512ab3822d4bd71556784d78599c8fd60b472a5c9faa41a7a69a93b9c5459eb64e179133538233c2d5e09af06008323ceb4e1eed0bf69f0a43d7609bb0add824ac16561f2b0f55831ac3cf60a9b0eb58786ccf4e60272233c2d1c69820ae90ab891fac3eee1679056c8283cfd7217610bc2830c4418a5f310f3859e9eb50e47eb0fbb82d1c2cf20ad91a608283c2f0a1ddd106288d8c2e0a7e610eae5d69edd4e08b52d4391fac3eee0b470b3c82b64141e178521648d304e00e461504575ba9e3eee0ad913c789d04a79166a78b0e876d48fd6167937939729ce94e0c4705d38213ccde61d76ae53c271c11ce1def2b795d29ec94e54a78be395372c94f0c010ab89fc9c5bee1ee104f08761c170e0ad90bc292fe2fe4f16a7056c93ecade4f0c010ac6856943b4a1f0f05e7830bcd90d5b27858c9d49c188e0ba70f878213c191e7d278b0e91fac2cf267070ffb5d49e2b1a69270f6685f1c135e161d2a6e5a49e2b1a5d470b0e87bb42fda08cf05e687aec137615bb05dd824ac16561f2b0b5587aac13560c6b0fb5857ac2b361d5b0aed82bec2f5617eb062d8236c18761d6b055585abc180217913f839ff1cc04f09810ec085d82ff8f61c7045a8310c1486411523f582d1c115e09450b3c8d304141e72c729e3c2f14184a0c3d36e38ee9418f16dc78600834c413621eb104388590417220ce52850879042f2a1ef522a85871e168e34c123f5825142cf20a0f36bc8ee94e68e0caf065a90454115e52c73963df984cec152c78600855c4178a0c250f1e830f4818e0d3104d887ac43f62164105c8833942c121e410bca87bd4d8a140c78ab8879c42f721fd10618830e4e662160904b2934443e2a0b090f7a931f2e68f1631057e879c43c861db9059c5751e180215710bc89fc1cb30e6a87042085b843dc215e10504877c4828e1db505a35051e168e158d23f5859e4170e5d8706129fe1c822a7a478fa39a5ec15f616fb049582cac1076163b0f5d8776c16760cbb28239e11c2cca0ae512535e11e2e860a0d068a82c5413460af4a823c58c415fa0a65108c5fe1e2b1a7d87057d85bec12560b2b0b1d877ac3b360b3b1eb4858c415fa173936bc832b442317d87bc2e8f5a2bb0f204f13c78be3c4e821f4720e48d944562e3d68acc3c30042ae20a41066885b443da208090af896a1cffd65ddd059289e3c4e827ee518679b852b50f1db50b335aa1e1802158d2f83856943b4a0bcf3643876d4119d6c878ba191fac119e167904f28303c19b61edb0495832ac3bf609fb04a193cac1a857f07856296a2abe0f430723f585abc2cf257078b0799c1e2b1a1db518c6824ac15f6094306a18220c19fa700aa183c55c4e8f616510f498264c2b261d9304f18778c2fc608130f718354c19a617330b45834cc1096083306458b7dcacf6411523f5822bc128a0b450b3c9a6a4e7b60a0f065791dec900e15c505e287e14108a42c91867972c4d6c216090fe89e082900f6ffb3803d0b24b9626b61045285b742e0a5260b7fdc200412e2098d0fff83094f3f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d9f3fae967bc10de2f8505b7878dc196a4a010b858322c13c608130f718764c6bb22e730fdb85b64f3b9579fb9cf87be4108e1da70eda967bc3b427d9cb9cfdb67c190e1727044b9f67e2df22df6aecfc7954a13d6d9f84c6876849d3e0d4d05e385b9c3f1e16f90eda967bc1a6e08d90b2a9427ce9ba0a6f062a91d929d3f609f0b7c9527cf53e469f85b085f5af53f729f0b1387cdc3b6a59eeb94fdf27c2ab25ef7214fc5954be497c9faf7b9927c3b6a59ef3fae858daa93f0b6106535927ee13e1db52cf7828dc3fae0cb5398f5c27e3caa65f6a84fc76d4c43d609f843482364da3e0c4705d385c3c129e6d6f0b7c876d42db25d1f065a9bb4ce63f0c5522ae9a254bb7226892af75747ec4ba098eb68fd187c3b6a791f0b1385f9cfeba0ceebc8fc5954dc3e611f0eb39087c2df259c8b08fd987cebde561f0b6c96a52dc3f0cc70b7c967249ddd561fbfae85edacc3f7f5d0b675187e16aa581f0f1285b649dde64e5210f8b7dac43f7c1f14a45087e10ce52eebe0fc78ac15562da1049585aace136097b057d82eec6b91581f8600855c48fde16e10f70857843c8e16271eb485be43b6a16553f85937bc731d47efbcee8219c2fce7ee5297785be43b6a16553f85937bc12ce1e5d13c7537be17ca65eebaf7c7ba4eded55efb80783542cbdf0c55302e92212f3df7c051973567be3db25128b4f7c200412820d410ff2547be2e160c8b04f18204c1aa61d93327753bbe190e1e470f6382f1c2c4e44f704c356bbe3c2e37f91e4c8b9cae5df16c90bf454bbeedee0aa6b177c24ac1656097b05fd8b492d9df0d450fa289a24d4527ff6b277c25c4579e1e50bc77c200412e21f910bf087bc452720c210f44503be955e4d6f045a9edbc2cce0c8f05d785abc168e5f58bdb7c7b6414ce1daf055787d3c132e1eaf04478351cc35e0c36b6b7ddbdc3d6d4d6fa0b7955baeadf15cb3f87555be191e270905d78599c168e16af0657830dc3db243b8b0b7c2d64d591416f843487abc111e16af04cb96ebc191e16670fa782ebc168e0caf05578351c14ce1daf30d78768411b208f923d7859e4141e15b52f9783414e3027c290f5d876ec177620c50495832ac2d5617c50635834ec12760aab2a1451ebedd3a4201269756ebe3f2a0c8f05a38599c1a8e0a670fa782ebc195e0aaf0ed7986bc18aa08d9042a822bcdd5e34c10b7c9d4043dda6e2eb0d7c55642db21db72f57c7684eded6eaf84b5875ac2ed6092b0f9585aac12f615bb0403959e2955f0baf3217878743dda7c290f5d856ec12561f2b0603875ac2ff6088f0ed785abc14ce0d470f57902bc11b22708a057c30dc196a6f2eaf97d13dc3b6d6f2f8557823e43e9e0c8f0b3382d1c132e662f28979c43c6bb2552f06a287d14158a6a29374e934be13ea4d793f00554bec7f20d5104a89c03c698208af3e02829549c5d512f8fca8215418aa08af1a609b8be3b424e2fb74e859e4e58e0a0eb317c25c42db21db73b7b8d7643dc60be3302e8278c2fc608af0b8585d4c2b962689397b87bc2c85f0b43252785564164a0bc5061285b643db20ad90fa78323c2cce0b470b578265c3d5e088f05578351c14ce1daf061b876dc3eee76f71aec87b8c2bc60be306098278c3bc617e3050985c2c15a60c2b0ba98572c2b162689065a97de4c0ba1f950628822bcb19e0923052e8570c2bea15850646879d4b082684f069898e8c3efa0a0f05ae8568c43c60c630603824a4951558cf84b89c33c7902454eb867c25c43fba2f5304b8855c4168617430f3a855d43de215c305848768c3c467a21384d877ec17f60807049582cac2d561f6b061d85dacb7821608b2a7c25e4f641454f84b882634168617430646855d43de215c330908768c3c461dfb0495825ec167a0b5d13468318c2f9a1e0304665293eee1e08b50b5787d3c191e166705a38265c3d5e088f05578351c14ce1daf0ed09813ad09f0971257087bc4112220e8b027c55c42e86768f0fca91ae4a9727a0f057c9d2e4be1e1f770edb8b1143c560d2b0b9582aac12560b2b0f9585aac2cb6097b054d875ac2ff60bbb24c78d304dd1d498f8ae287c14110a16090f11857743b2262b8b747c5d0cd97208a4bb47da23c186e08d90b7c9e83c10aa0c552164996a4dd3a08af1a60825ec2af61679049582cac141e1dfb050395bdcb61a7006b447dc23c18aa46f8b847dc43cbe1e1db728648b112fe1f26892fbc57c3e3eb25bb9260253c3e3cba7af8bb87c2abce61e1f95064785abc2df20c5517c7822bae61f1daf05339343c2cce16af05a38323ca2514d0fb087832d41a8e1f4f0447830dc132e1eaf2487cd764e21f0be3230095de2c21f4e0f06478599c168e16af3e9c5383e3e9e1eaf06478351cfb3a7a0f861b82d1c132e08d92607835143e8a0ac513449a8a4ffee6e9ca607d5de4c7f248f9397c9d51412a20d51380792c94115d700f84ba85f843d1a6611212e5ffde17960a1304699f8029fef15c3299c82332afef1ed933fbd67e4580217fb0f9585cac65114bf78ba18279419b616db0f6d824ac3e560cab0efd875ec13f63bf6b2fbd7bdce3ee0ba70beb876d43db27ad2b8fbd07dc3db20ca716fb507deca967ef785b08c18abdef0b610f435bbdeaa0263f938d45dbde10d244f6ab7bc3094144a15c538035ebde131a1fff0f568237295ef7f633ab15cbde2ae20b430ba182c243bea1609064682c14a582157528e88788a89ef0c010ac687ffc3b620bd90fbc98edc2e921f49066482a1c3e4e0a970b2b8755c2eae0ad705c087b5ca03615970eda858748fd60ac50b3c85c5cf76e1f9734bb832d42caa4fb73cbbc3154ccee0b96b4bbc5d0c2f8a0a2505928d30484ee772b0bb587ee42d561f0304038788accef1743223b82f14184a42772b5587ee4e8d61f0326e8509de2e86085b062d824ac1656159b057d82fecbe5544778ba19a5e4508a09430fbe87c0c3c4608070b5585dace8d61f8537d553ede91f23cc53aa29cbe4c7f25bb6bddbc58c4e3915bb797399c6a4172e7325056c82c5ac76f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9812e1f929e4bb72172f0f978305c3c3e174f52a08d7649bbe09770b2a98bfb4a830ad90bfb93bfcc2ddf9419aec9cc7b72831fff054f9c77332831fff58a08327c3f8e0a2f7340bf9036283e641253fbe604b87efe410b97b9a0302831fff61c07f9063ffe9641054f8579c2eae0a4f0b1785fbc1a3e169f56c085cdb2c838a417320c2a5c2cae1d57056b87b5c2b2e1617280d8787554831db50f6c95afb14835c3f2d3f82d84196dd2418ebcbf1043e0e1f170faba09069cf2a840fe20e91055882e0410f9b82d843b5dac418fa782d843fad8c4184c682d0c3d7a09bd0bc6829345891a44185eb82d84111d8441ae1f85cbbf0831fff0f2482d5cb87e16d6f420c949c1685a841c420875e5e0818841e820bc106142e0b6104cb7410610d21da113fe78107df029f815fc07010616c21666c020c2d842d5dff8185b08323b7f030b6106a3b7a033f030b6105337be07e702527f15e2a5e04118a1d790453a3a032f031db15a408229c7c3e1f830bc1901743ffa15cb1ef3823642fc61da137927ce0610020971047083384eb7e1686d1c0c31f41705c381864b8313cb87e0b4edec0c30043ffe1f813b7f8209b5b031fff0477856d4dc7e57392be87560612e21f4b1b0a8332b4b030ab5062aa7a030b035c3f0b0f7e606b87e1e9edcc0d70fc3e3dd981af1f8787b33035c3f0f0f7a606b87e1ed9065b72606e3fe1e86c4c0cac941685f18185a185d4c11a617e305099e5fca59263bf05e588c937d030bbb168077a063b62ee80cf40c75e56201ee81e64082314198a8e818400825c4156a1da1062a94373cd030975062a976e494f226c50b8587c2c13c61de306a98334c15e609f30400825c4e63edc810af29a7bc2d0230b91e409e3bbb9030971398f947bc601278eee640c2ad569018c818bc1901743f05b481c88083155d402b1014b808d514694a5f79136285f8c2e161f0b0fb982fcc3c16178b04f18778c12aa0af304f9a7404131a0b430ffe8300c80ba15c3046687e0c3aea1fcd06169a2042fc9970184c685d1455420d5305a985d4c3ea609e30ef185f8c10260b730f798762c3e9617cb0b0582fcc131616f304aaa7404180699010466674061002098d05a187ffc2f060b836c8085bb42b5a4339049a8579467224ae106918d493b203685d04c66640616861ffd202e8570c3b3a2c04f880cf2041269b101baff8aa84dbfd910184ba831550201a101baff9effc7c3d810184b8826341686ea0161008d514694a26c520ff85c2c13c60d530415ae80480ba082d063eb40041199ba0185c187ff418069200f500c7b2c179609e3050985c2c11a62aa1136264806168615c37a00b08062e8a2aa106a985d4c13c617e30b8587d2c2f96098b60007d0061002098d1aa28d294bef226c520ff823342fc61f0b0fe6830b43f26080b0ef187b5413e61fcb269a740062b861ead0afa91ffc18c5c00184ba97ffc812a1f0cafffc263416860b830fc1826b43ffa4ff6a3ffcfbec3de17bff84b885a2c13c6170b17a95cffe12e2467f04ba94b242fc6088b17a95b7feee023e1f263f5d7fe2ea608d30bf18284c131652c93cbf82f2c80b971ff8624985faa3ff0baf05b0822da83ff097531ea5fbfeb87e089eaf7fc20c414626f48a77fd81746bb176ffae1f8349aadff1655237f59bfe6bb26f24a37fc768418c229491ab89377ca1920976a97fd70fc133d62ff86308d5c451997cff8600856343ffe1749046483324150e1f270eab85d5c15ae0acd0b669ddfc116a0ab50f6b9406c11f242dd2b5f5ddfe8efe4b7f0b2a8565a8eff15630bb187b5cbcfe1596a5bfd65fc2c4a0d25280d85b8c58021d790efd824ac2b365749396487ef41271797f84c59defab2ff15973f3f87a0c3af2574930bfc3154c0ba7c7ebf3fc7b5cbcff161d047c939fe3b6a56bebb3fc263416860c031463519fe12ea0c7d2c3f569fe3ffe6c7f0ad7529fe3ffe55bf0fe3549fe16861f4b1ce28332af8ff08d91aec9d052d8ff5c3f0bd7531fe694a68c9136285e0c2e163721202e561fe168667bf0ae187ff42bea0c8d0b858222c13c617e30b459defe19963e1f0bc159efe3d9615cb04f185f8c3e96098b31df8f87c966163bf84c68262cb22a52c8aedfc5944d50a29a50f495d6fe3af265beaadfd70fc124d65bf846c87944f37f1e930ac98764c13c617e3040985a2c3d960ccb29648322c7c3e76bfbdce85e0aad7f1e83249f9b4fc1802158d389f978fc3c9217490fa482324110e0b27064b87a5c14ae1557066b83124ee7e40bf0fb48585c3b424ddf209f8245a817f081b060d87cac1956533f232e5dcfe172e0c55253c96cfc16c21616ad9fc23646bb241c9349f9a252a67f17430ebd85fec197a3f8f055e5b4fe1802158d0624970fc2e920cc93c9fc32d4f76e1f96b49fc3444b449493f8b2a9c4fe2b2e5e3ea89fc2154921e4e3ea09fc34143cba6a5caf1fc3124b87d6e3f8b7c9d8fa9c7f4bdf3cf75d8fe3ffe15af14a4878ac2e560aab049587cac2d560afb0bfd82eece5ba35f6ae1fc30042b1a16e32aef832942b4a1da50b2387e9c2d2e0b0f0f878773c179e082f0617834bc165e5bdf0aac85b643db215b73aef820dab7bf53df0b2a8233a97bf0ac50b629b3baa7bf5ddf047c8233c3b6a4bf6aeefc5874119d6ddf85d6823729bbf17593af75d77e3b4275eeaaefda77c2f8e59df0b0e826bab3bf4ddd04d75a77e81de161d306f82ed42d8e09c70bb38239c18ae158f0ae7857bc183e0a1f0b7c876d4a9be64df0ed08a52416c2310f049b8795411b20c6f398f9437aa9bf48df326fc55642db21ed9043b97abc126d48dfa86f82d545ad150df8b2a90012c1bf158d0ba195d7c3b7a1e270ff3876d48bb9575fbeaf82d442e0e15a73ecf56d7e15aa0cd504be82192e6bf098d059a99b241a69435f862a8799afabf080104b89a97c3ec208e10670833c415e20b070fc38571c184e16f90eda9767cfeba59ef0ba38231c2d0e0c55065a823643ca21e93152c9c172d4bf579f0f6387d9c10ae1d8f04e785be43b6a) (ReplayFast.packedGroup 6 0x8d95d08b25846bb26e9d168087fb413da4b9d0f5d856ec1776092b0f9585aac180e17fb05559b3b4d812891114a49e974154d89118bdba3a8419edb1119adca0444168e08d95d08a5044dd398111ee10830042ae2158d6d0885b842bc20cc70532826d413cafc610bb290914179a08e305718217461f1ba11842ab0983b4230c010ab885635f8c22949066887b443ace0a6504da827942eca08d905e6b258410ba2ea30afe82a9c106a8661059d85a9c1656157b1c7c6504792c235d8f208c23645f9227df12cf89f642ce5b811ae1f8305bb023158d0ae694bfbd0230c010ac685d243e9208c9066482b5d20230acd0b66a098340231ee305f18304c13c617e3050987d2c2b96158b464073f862e16088b04f185f8c2d161ecb066598efc7c3e8980c3f0f25850cc1fbe18400826341686b5e10ae1b7784119a1e8b04c58562c3bc617e30509833cc2c160c13049a94175eac1dde184c685d7418c60a2b68f085f8c14daae20daf0c25c4131a09cb0ae582f2c3bc617e3050987ccc2c16098b0469824d4119a1ef10bd6829b4a105d1e184b8830ac2c561de3040982d4c196650830f7877b86131a0b437420b9b84191ac0e10afa823342b860c0351c079b8612e21e0d0abaaf5843de2089104c682d0c3b1ad9010b0187ff42b86284904e5826143bc60ad305e987ccc14967f633d7b9eee339c3f5610bf18202c3c16178b0665b13843f0617830b3e831f4ecfdc4e184c687ffdf6c2c0e10b768300c2b5a1ead05c1831f495c20c8d0b858278cb56215851f3170386131a0b436c80859f4185a1fcd0ffe823542c6a0c8d0b8587c2c13c61de30f6587f2c2b861e0505517ed8610020b430f06855d57ac2d9010ffe8570c50921ecb04e582614112209e30ef187a4c15a64af6deb0c26343ffe16ed3b3f856b417068d618baa824d3eac3080104b88564c2ea616d304458572c7ea61e0d0f789848411224af6f4b0c5edd0cc20cf6e4b0c7b8c17c60c1304f185f8c14261f4b0ae58562c7c3e8c80ff30c26342fae1eb70ebb875e418aa86610f718304c13c60a130fa58562c7c3e41893cc4619866bb26ced3f589d3c47c3e08ed114985f8c192615930ba9822cc8fd99261ccc0b0984126da261848e8abe384c31d79783060986eefe1616fe30c7aec2b76092b0f95825ec2ff62c0118676318611167f00fa30c21a52241b46186798582c10ca0b656c3082d0c17061ed50ffe8d603b0c30b43063e8260c2b8615f50f9a621870482e040f830c2365af827c7f0f7182f8c182609e30bf18284c2e1615cb0ac58f87dff81afa1f0208799b9f4317a704e7a4483ef431da171d06de863ffe0b510ad385d9c15ce09e705f3bf484123a0a66edd0c7fac61b25224f5d0c7fac1036092b0f95877ec3af62c01052a9f2c3c7430b430fffbd6842d7a16c30f618309c2c4e17e70b8f8327c3db2f120fad0c7ffd4d4217695cd08211c3b4e178f06278793de041b9a18fffbfa84153e08270af38347ce36e3289180095e73a343c1a10ae287c14df720958e0d0e1c8576422a84ff50c2474168ecea105838771c144ef020e750c599d6d418ea18f2e8777466c9b6a185d7b9a8413def020f350e2485e241a6a18fffbbc858142f4a165508769c189e1e4f0f6ca92839543e2a10b938219c3ece16e768908259bc5430b61055a8351c155e45b9785087b6549420b1f046b8207dc082156efa50c7be4112e170f0ec787e3d6241a4a185b082ad4111e45b906a382abde142e0a1058e8255d1143de810b377c2863ffe0b57048fb7a043cdde0a186a382abd2241c0a186438211c3c8e1ec705e3b44843e8def21ffc087ffd8e421f61058385b1c3b8e1fc7051387b65fa41c721f5908d4e30e4315714d908582376431d9137dca6c86bdfe3f94f590c7b65f242e3214a9082ed43d8e1f67040fbf483c64308470ed38563c3c9efd219622878ac2e560aab049587cac2d56097b0bfd82eec58023118ca90e948416c20b46d290c2d842cce0baf78907e4862f8e1ee71622878ac1256097b052a8a4931243091d04d77c487ff029120d890c5a3da2430ab57020644870082a120f090c5b742b29a1218400826351c4216a50fa7824759c420cf91c906b8863c160934e710c768446118e21eb10822d416c28fc0eb10f50854c421763631069887b442c621d610969fb0c430a790462825158b81da21c5108795c132e2b097e10be0831443098d05a1af0843e3a0c9d0f57b8f04123a0a6f7e10c79556841bc21f020a7083b8433b8532a567087184208af5610c24742caab420c610ee0843caa67f6da10de3246511d42184b8be6042ec68c410bf185d4c5429f821c1208765b70430cf9257cabf056042f0210fac93c3c3b6df021b05c9b4c36043cfc104cbaff0320430b430fff820642fd208a30bce7ff06ed7e1f82dfe0c768410c236b9397c9e4d35f8317632d3f73f06116a8fc19f5c97ce3ef830c7705ec8ee2baf831f4b13ec9d513cf8308012f5caaf046bb248f904a8835443ad2514505b46af0612e21ee305f18278c2fc6170b0ba98c853c7830c4904b8b9705ab8215590b6c82b6418ee1ef7062a8cca489f2089119008d763ab831eaf4ae0cd11c853de5c1869b82d843d5dc5c18ed8830042b1a1fff6e60822d543821749066485d5c156a1ed7280d8565c2c3a793ed0e0c7ffd3d82cec1052782ad5bd835c3f0ba767b063ffe0827055a9dbfb9d831fff4b608279c17deb0c15ca065b06156a85817c20a050494fe52ff3f7fbe604b87e08170b9787cbc182e1e1f065abf905f98208690b6c825dc3b4244f6fe60c5ebcadfe9640ee60c200412e21fff7c608320415021f71047882c9c13ce1de74260b1306b87e0816c260c3155c081f8c18fffbc30414ae0bef42c0875e43c6e0b6105577c30618aa80c0d860c7ffc193e1fc705ab8313c145ede80c060c30042b1ad2415ec0be105028299415ca0a4d042e921f49046483324110e1f27054b87a5c2cae1d57066b82b5c159a16cd3bbf976e42db20ad9277f9917326834a7f297f9fbfcb4fe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e30f718354c11e60a0b0bc985dcc3fe6f0f14c78ae3c43db2d8f0dc78fd185b1e335d90f9b663c711e2f4610f9b82364af4988f18aac9d513e1e31f9567b887cdc6bb22ce3062a8200410aaef7105008219417b23292f7b8c25c416caf100e7b8c7b64cfee1daefbb8c2004131a1fff48b88792412920d4905a487c1c190e1727044b85a5c18ae1e5704ab82d5c109a1e4d7c20b75c4142e1ed9489083155bea21d96eeb8c21a43b42f1710fca8236418aa085513fe8765d41a217d30fe985b6415b209e30ef18785c1a2eb17106998212c10a29020f8b8dbf24eaddb1718b998312c81919171ef58af60598e2fe715ca0605c63b6a71b6ff38c30042b1a82710ba487d243e4e0a970f4b8595c2aae1d570f6b9406dd4e215970b0eb69c43c4af1b0ed38fa04415f2aa40f538c2955a4e20869740885564a27e8c70e938c585c3db21e1d057cb09c6a44a1f68c138f7b0533025a7f0b2a8225518e1ec71f4c0bc484196dcc718443929fb18e31f795838ae604fdfe4a7f2e1fa110570221f2f4438832dcb4fe46ff7438c5b6412ee1da126ef621c63db267f72d3f6c1c61802158d0ba487d24199208870f9387a5c2aae1d5705c087b5ca036f1b14bd887b643c3adba10fb465ec6131a0b430fff8585dd02208d9059285b6415b21597048b82c5c2c3a4ddf1aec87b8c2bc61fe32bbc876d413c61de304098314414a209330b3987ccc3b660a4b0f59a66c42bb279770b8b85a141a523301055c82e8cdbbd99b185029cbbcca9e0c990b8c8878be3630b970acb85875548216177408855642db20ad9277f90453bd63098d05a187ffc3d06993106a682c742e3a1f1d064e8571c178e16e70aab87e3c105e15ef048f82e35c7820a6f5158821a43db28e210fca99fdc3d5da2b1869bb64c42ab20b250b9282f14184a1e2504ec85b6415b20c770f7b87abc3caad0b10fb6876c5ef8235d973e087b8c2bc60a5106288278c3bc609330f998e8a3a163158d0f308318452921e2b069585cac11560aab049582cac3e560cab0b55826ac2bd6159b066d8576c1176097b0bbd8301c3dd60d070eb585fec13360bbb41988cd143fba085d384d82f343c5222611c5360cc62ae2158d0ba182cf456c616dd0f1182f342cca3763067a85824122278470b4a826543d2a09e5063887e23b263fc510f57664c61002097160988220411c20ce10ed08351c16c21687046c976fb82631fff5718828bc3e9e1da105b08d2c4b1a9ae31f2188d4e4b62af1816130ae84411b235d92590823b47c3e0ced31df85a2c2fc609e30fd9825cc2c9615cb051587d2c12e20b430fffa84043c1a15750f789d9fc2b861d8505c18318c138a1e7d0baa83375f7c20904f218e174569a2f3d14418b20c530629f91051b660c614aab7514fc885f5b90639f91059b620c610d2d0315818c2d84135dd0318ab8b3f45ffa2f7d10604af1443e8dffd18fca8295418de168f0fa38259d4241cfd18f87b6f44159df7d18ba1a1f45e2429bd10fca8588d78a20c6ec3e8c55c43fe209676de8c295541a19bd1f89087e55ff02bc5133fb822bbe7a30c010ac685d243e920a970b2b8755c172eedd14ee8824742b2d9dd1f5d09c893dba30c010ac685d243e9208c9066482a1c3e4e0a970b2b8755d202185d18aac87b642db20ad964e8667462b6e86610bbb6a7463caa0c36e4e8c768503a25b1578c0b3f84d50a098b0bf1bb64518c181d18aeb8275cddee08554e7087b8c2bc60be306098278c3bc617e3050985fcc2e161d8b0fa58582c2ea615cb0ac5b7b83d5a3158d0ba187ffc139a15cd0b5e876f4177a0a270f1387f9c11ae092f058f82a7ca5fee0d1045bbc605a9a273ff0ab76d34618aa8860ea68c7685c1a208b75d0882364e82ac96156c882bbc175e0a6504da8a5243c56092b069d858c4106990d18ebc947fbc1a30b6105d7683473ea20c870b9385a5c18aedf51fe288265b3ea3b75106528791c10ce15cf7e2887d3b6ea30c010ac6a19442b4a1da505d28251c18ce0bcf044a8233c3b420b61041b8236584c21d7964b0ab6443d9e09b57ea887de5eaa1fd518f9282894698258250fb69b3b42b6e1e5d3ad07d5463d9e09b564a8877ec12560cdb04f287db4d9da15b73604879742eee1ddd4f2872546580216312c1287db4d9da15b7360485ddc2e861e5d06828b454adc22064cf28c55c43bf60bfb0403824ac165616ab0aed830ec2ed6565d259a876530ca3bc510ebcb894500820c010ab8b49442dc21ee10af0b2144168dd251e02099fdd68a1e2518f438329c126e0c377e28fde445291bc51eb48876852f22a45105a38599da8a208695a28cbae5f121d451861b8225411b26e9cd228c30042ae2f791402885b843dc215e16428a7e443d0dc8518ac682475f8c2b711602882f3410ba16654b88701462dba77a4c028ca525bf2208693f7b77e46194e9f91ad8abc6059fc2ba1146c8b0983ef230aab6e1085aad7d0197918ab885d0c10ea0c750b3a8271c11ce0bf10b57b4e44126e5b1578c0b3f85db229260e9c8c56346512ca91069582aac2cca0b2b0b55830ec1776b690f6c8c21551b21ad91f8c0b3f851b2367bf046c8d764e09a6a850476833b54202168b0f45b86443c1a157504f18778cecfe1f4b06798582c17060b6546b07864612e208d91aec9c134d50aa1010f45878343bc61ef11b1c82b4cc2427f62db48eaa441799d6918ab885d0da92208750b3a8271c11ce0bf10bb785abc14cafc90d548c5d95c241ca9199448758412c21e2b0495826ac2bb60915068a879741221fc918ab08300457fa0915068a879743d8209111b42826ab69230d3b16fc75247ce22c8915c48830dc2ccef0217c48de3245889b891f4488329c688ea890f448c24755123dc213f7b72246180215710b7087b842bc21e87066382d1c14ca091d4b888217414ba158d7e3089a34179a17650ecaadc46107662ef061d65c46ee620b14f388c30042ae20869588887db5fa2216e10af08331c168e2d01053287aec125615db058a87974130e17594a089b3b3fa23) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f2906466f6a74b52086eeed4c200412e2c9c968d48220411c20ce1061385a1c18921d7962d4696a63b42c328e2d4f27242ec61da10b2887a4c2b2609e30bf185a2c10660ccb75e495663a353098d64e4a9aa42e9a1de70f9b877dc18921d795754b82a412ddaea9e4e485d8c3b42616f0ac985f8c19960ab512f269aa61002098d755485a942caa7f951c90b3883d553c9c959548229c18921d795b946caa63b420c490b2ab27242ec6bca937f2b7a04146dbca9e4e4875e59392176337f2b3204176e08f73a7885f8c192615930ba9822cd81520ab534d86e2a6131a0b4306a682d343e3a0c9d04e18571c19cee3c10537b82a63caa6fe4d054c2ad58f91c0a9e4e485d8c7c3e168b0ac58278c142617d3060991fb31e53c9c90f419ff936e531fff7a64b272416a2170705938569c3f4e176705738279c17ce156770948229d425215590b92827642db20ab5729470ca618aa1fe104c6b27245ce61e930ac98278c2fc6168b04198f87c7fb230170eb4794a78f921e674c9487e5414ce09b51a239bf933253c9c90bb18299c3caa34470ed09e6fc1aa21de13e32784a63db2a1298533b2724156afc5163e48799bbc53da290b87878bc3b420c497e28b27242ec60ccf4310b27242ec60c555f4487f5c11b27b5ced14fa8a43b1e95c0f514f70a4129efc5104b783125939217634310b272418aa0ab564e485d8dab0225e4ee14fdf2417ca0a650f2abd0a48d3efc50fa14c21a4189215710ba1b2725f8a20bf9046c826d4156ac9c90bb1b09842b1af4c964e485d8c529234470f1582aac125616ab066d825ec177609e50bb282f3410ba3e4d1c7cbf983ef9316550624baf25f792c7c905b0828db8f93c9c90bb1a1303f793c9c90bb19c7fc2d1e559cf5e4c2ad59391abc98ab885d0de9920bb5043a829d42d8e09c70bb38239c18ae16570ac78573c179e15ef060f85dbc2d5e09b505b0824dd8b920a651b42ad2438b93c9c90bb1a960418ddb9c9fa64b27242ec60be50f2ab5a439393d4c90fffbd325ed920a9f04138579c2eae0a4f0b1785fbc1a3e08ef0b4f856d4936e6e3ee764c3004d5ca1570fb64f8b25b3025e3f05a78267c2c3e1e9f040b87c7c113e172f0ba787cbc182e17af069385b5c1892d309743895bfbc5930c010ac6bd3242e920cc90f6b87e5ca036159704da858742df27bb6fa64c2d54196ae4c8ea64c221c18924a7ef264c7ffdc09215630bb1835143e8a0ac50b6287b157b02f8416638a05054e920b270f9382a5c3d2e0a570b2b8555c3aae1757066b82b5c3dae2d995ff8ba04415f21e1d2b5f876d42b2da7498fffa59257692b981048f6ed271292b9496c08b1304b87e85814cc0ae045f3028441388787cbc54326a291344bb1c43d9609e32d3fa35242db235d92c72635261002f9490f2a8d764fe160d510fb682da45bde2a9efca4fe5043addb9498fff82a7c2bce0a4f0b1785fbd0c9189498fff87e55bc920c9f054f8279c2bce0a4f0517858bc2fdea648ef24f604589825c3f4cc0ae045f30284416f6087cbd749196498fff9fbfc1a3da6498fffae9250c93169f40b89b8fb74935c3f42c08a8645b32268904e58772c3bc608130f99878cd04920cb72bfb85ebb049317af19e4bb1242db2aff104bb7b1266bb27f0b26ef87db45a021fed04f6825dc16d21ebb0add9d06cbeba1e5d0564824ac3e56090f2a608346c2cb61e1b0bbc82214bb51e04984b882d0c3ffec3890f7c827e42bf2178704238269c3b4e1f17064b8343c161e158f05c785e3c189e164f0f27a8e241892b3890fca8223cafee0bd70ebcb9043671393897208b8e2327131d7971c4fde8417ada3898624a05038713097105a187ffded120bb50bda87ed4158e1ec705b387d9c10ae0a570ec78273c3b9e1eef04f782fbc3fde081f0ed0831250b020c8d0b858222c13c617e30f7185a2c10660ccb6f44b3a257d1308697ad077a263f2ace890f6c99fdc155dce898f1b887e4cdfdf6898fffb3fc414f208c5066282515351208275ca0aea263af23538ed44c2d84e36d9a898ac6a2a242b9a90d1297f62a262e8694890b1185b1c138e176704738595c179e15ef0ef78307d330286210ebc831bc126e1ed9789087e5541a19489f104bc825a1120b1d0ae382f1c19ce16e70fc7820bc3e3e1d79069b87b65f212f120e844e1885411208176f84682263af2df090b8387e9d7de21e66ef84c5e451e12dec10ebcbfe042fad8f09d18487a7d7b02f84166388227c2e5e1f2f060bb4c2410d209790abc969fc2caa46ff0b6c825dc3b4265dae984c32ddd8e21f95443868c26131a1d795a8485d34184e16270bf3834bc2e3e1f370f6cbe4251c41b509dc8487d842c8ee5098ee385a1c3db2f7a17c84c7e55a4a1b909cc84ac0c4166d9909d70487e55a2121ed90feba218553a20a36e884e0424194a1e470433b3e843fad8109c4308295581420acf051b8259d3841ae09cd0482c942e4a0bc5061287b642db20837065387a1c186e1da11a23b42c4b4299a09c504b1704146e0b6104576282617caa0d0f904c7b5c3af2161705b08565bc4130c010ac687a0c2dc6bd817c20b31c4b87e17490fa483324164e1f27054b87a5c2aae1d57066b82e042b2e161d4c0487955d0119809e2e082e5bd0138009062a82e5d80120b250f6c8585c2cf217170eda999db8013c271740860026e21e4e7f5ff8c7b642db21617048babfc66bb24ddee7f8c3124100209710fffbdbc419020a8105a885d443ea208d10b8382c9c2b4e1fa70bb38339c15ce09e70ef382f9c3c020b016260a07c43f2a435f05f2b37c4114e1ed933fb8299b9be3085533dfaa7c5d0821f4b04658278c3bc608f3050585dcc3fe6735f0f0696d7cb0fda9f184768f87c19da168b0f458278c3bc60b730bf987d2d68c181f1d7d0a7bc57de308a70f6cade833de3cfe10f4685a342aea67bf24c07dbc6131a0b430fffbab45eee2174d0fa687af4137a15bd05618309c2c4e17e7066b8253c1a5e0c1f0b8f85e34149a0c9f7cc0897943e9608cb06658278c3bc6) (ReplayFast.packedGroup 5 0x6d9d05e6782663dd2c098d04cc7ffd7e31c0998fff826d5be32bf19e3e4879bbbe330be50532856342e861fff7a64b27242ec6b1690ed08a52418c21e610f15834ac2e560aab046cbc18412560b2b0f9585aac3f2a1f6b068d8336c2bb60d3b0bdd87bac15361d6b0bfd82eec698281190fb69fbb43ad20b693604824a4159215f768d0859b417ba0bcd0f11855741a5a1775044285864186a09154390aec843f321fb11dfe604662b1ab16904f285d94179a155d10c66b8662e86abc96b0c8288c2f8eafe8eb0ced06410d2f4c964e485d8d62d2d21957f482e9c131e0c8f6e1482365e0c216d9056cbf983a433157158b483024168ecc1905f2ae7242ab216d9056c8261d41d21d86e60cf27242ec6c9810fa36d0662ae2b169780c87b65b0320c0905a3ae7258f921f46ec0cfd32562d2afe905d38263db8520c8ef80cfd32562d20c370f4385f5c194ec8690b1b600662e861fff0fe18208c3c4e0a9f57f4c30042b1ac9c959f487d25cfd2a0a905cb79fa617ca15975df482d84f9fe1616ddf4f27242ab21ed90b6c82b642c2e09177ef482c5b67d3158d0ba1beda52bd21dbd05deaf7a56bd1fde98ebcaaba37bd30baf05b0b27242ec6b169045b875e4156ad4d0daf4f27254152156ecaf4c56342e86c9c9797482a74133ad6e974f4a82a42cdde9e985f2826bde992c9c90bb1ac5a544c22af9059b87db43af20ab55008823646bb27eed367682da414ee0ac906828a6344331d6e9e4e4855643db216d9056c82cdc14ee09f70ebcb2ba417caaae9855aa83a395d3c9c90bb1a2283e5d3fce97a64b27242ec6b1696f4087ebdf8d208aefe74fd3259392176358b482f95b1d2fc690f2aae3a42c6e1d79046cbaf257392c9610b6c82b65d2c1b8e9d8b495fdbb1d380e90aac87b642db20ad9061bb27243af21db70fbbbaf2541d3c9c90bb1a1f8301d3c9c95bb4875e59392176347b487e55d792f060c7b4f27242ec68768dbb4f27242ec6b169061bbd1843f2a8769855aa2823f6d30c010ab8bd32419a21ee70ff3826043aced36960208329ba6d3c9c958b4821a43af2166704dab25a417ca1e557cb482c94184a1e250b6cb3b2418d60a6b049582cac3c561deb0ecd8e98bf2d3f4c964e487a0c2ec6b16911b4b9c4392d3c9c90bb1a960412cdb1698ac687ffc194a1dcd0b2387e9c2d2e0b0f0ee7820bc185e162f069782cbc1892c9c95934855643db216d9056c820dc3af2ca6905f282ad59392176364b0a674394d3c9c90bb1a9604159db2698467b89a416c20836f134f27242ec6ebc938ffb3f43f8d3097105a1b21a413f215f90bc38269c3e2e0d0f05c78593d48d20c497c34691a793921d7905b082f5bf0d3c9c9055ab27242ec60b61720882f5b90d3c9c90ed8826d52b8215590b92878943db209d90b6c82b64688eb8a96bd48285c18921d7970548765c3b425aeeebd4c25c41686c9c90bb1b76a42f6a1fb5056382d9c139e1fef0fdb878dc15ee0c490ebcaf6a43caa1da13a7885f8c1116))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16bd0b1385f9c19ae094f0b8f833bd20b21daeceacfd3254ab21ec70fb38295c3b1e09ef040f82dbd20b20aaed2acf7965e992c9c960ac87e1c2b4e0ba7054b8213c1a9e098f722c875e42fae1ed958b4b78a4191dc159d72c8289c17ce0c4957f4779662ae20c090f13ab9661802c9c90bb1b916414f208c50662825143af28621792c87e043ec217070be387a1c3e8e1ed9052aadd43e4b3080164e485d8d62d2ec59412c87c05ca118259d8b4abfa416a20ae770948229bd8b30c010ac6b27242ec61f49044382c9dcfd29808f22cc31243ffef4c95b94b81643ec20b07044387e1c2d8e1dc70fe38289c118e0d47482cec5a590d1e0598fffa00653f320a87054b8595d5fd21756cfccc7ffde992c9c90bb1ac5a55c3208270af38293c2fde0d1f0477856bd03321559061287895b512173704dabc28417ca0a6570cc8768452921e2b045582aac12560cab0b55b25842b360cdb069d824ec177691990fb69fbb416d20ac96ccc859dcd8120cd90afb76667939217633f588be9c2d1609e30b1885ce43e9663a0c8ccc58c59131e199e4e485d8c3f2af060c0ccf6a243ffe173704daa826417ca0a65704c859dc2eb20b430ba187ffde992c9c90bb1ac5a43b4229493a789fac43c56172b045582aac2fc6f061049587cac195616ab04b98572c3f2a0cdb069d85fec12760bbb0b18936743c461da30ae187814138a0a85644c87db4fdda1d6920d8824a42bee0bdd363c722662b1ab16904f285d941aaa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc5704ab82d5c11ae1797482c8265b29b31fff7a64ac3643c8e08670f4b8343c2e1e15cf0fe7828bc125e16cf482c87d3b61b31fff7a64a3d643df208470ed38325c2b1e178f06278793c3d1eb1697e348223b1eb31fff64e4b1d64193e0bef048faea25c8b1c759fa64aaf2566b20b1d05e385b9c2aae1f8f058f87dbd20b21eaed9acfd3253ab2) (ReplayFast.packedGroup 0 0x32724156a1fff7a64a53643c920c870b9387c5c112e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 3 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scStep1C 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scIncC 3 1 (by decide))⟩, ⟨(sz.scStep1C 4 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scIncC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩, ⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 5 2 (by decide)), (sz.scIncC 5 3 (by decide))⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 6 3 (by decide))⟩, ⟨(sz.scPropC 6 3 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 3 (by decide)), (sz.scPropC 8 1 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 8 3 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 9 3 (by decide))⟩⟩, ⟨(sz.scIncC 9 4 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 10 4 (by decide))⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scIncC 16 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scPropC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 20 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b14 : f 14 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 28, 65, 72, 87, 97, 137, 153, 181, 193, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 28 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 137 ||| 2 ^ 153 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h28 : (2 ^ 28 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h28, h65, h72, h87, h97, h137, h153, h181, h193, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b14 b32 b36 b43 b48 b68 b76 b90 b96 b103 b107
