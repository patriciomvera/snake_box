import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))))) (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 120295719893927177464438922) (.fork (leaf 120295719893927177397289094) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697059465)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830836371463))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 88520954929301))) (.fork (leaf 101715094462613) (.fork (leaf 88520954929289) (leaf 88520954912905)))))) (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552453) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739125901))) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458746027)))))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 1466419) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412517)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661720085) (leaf 64325524299813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633258007))) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 106115288719541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 99135754491495030974873608) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 114912455598217))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 51132458639373) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 121510062301325))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629901) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 61029271330891))) (.fork (leaf 52232104534031) (.fork (leaf 61029271330887) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 132505178579145)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 140243660158007591654981776))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 48933972254741))) (.fork (leaf 64327403610133) (.fork (leaf 102762974726246480931749908) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301))) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134705007206549)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 48934106488855) (.fork (leaf 65426915254295) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 122609976533143)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601379020)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 144474900589715786290544798)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 70925010329689) (.fork (leaf 70925010313305) (leaf 106390194929471084095471648))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 65427854647335) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 110016824881924623630630956) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127393965))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507191877809)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419347153))) (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)))))) (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (leaf 66528440279095) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243663423))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 4309291) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4292943)) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4276567) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839))) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4424121) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424169))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4522495) (.fork (leaf 4424193) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9470ea385d1c1836091b0b8d82d6c124e16db0a5382c6c45e209411e0c8c7c25a330c010b71892a457d21da11ff487e0c3b8e17c7060d8246c10361f270e9382504783316e10bcf830b43a5a1e2d052f8577c47a2085e9ff4c300c2e3a1f691ae849fa62bbe1d2d0bcf4afa67dd21f831a748297c145a15df1bd08249c5f5231e9860d8736c45e13ee986008771c2f8e0c1b048d8206c39b61f5b04a088bc463e134e9860085b8c2c3a38690e7488bc439b616db060d8246c16b608070f438211c3b8e09270f0d8590c128237a10aef824b43a5a085f0bcf823c43c1a09d50b24826d4159a2c6985268793412a609ec9c34cd6a410be092d0aef8de845f530c01049385c9c1836171b040d8736c29b631f104a04d6a61802171d1ae482d6c11b614db060d8746c2e36081b0b0385c9c128237a10aef874b46192179e9254c5b8c491215df0516824b43a5a0a5f042f85e7c669234f11b148320c525222f117a48564c7253150312404a4a639b60c1b04038f8a62b6a2e29851a892026c530c010b0e8ab246b921ce911788736c2db60c1b048d8201c3d0e08470ee38786c148609410f06823c413aa09ed0b24826d4159a0a4c9ae4c30043a921e4904a4874242ee208f11764c58a4128216db1d64c246c3c352ac9860085c7416b608db060d8746c103616071464c2504619309d51064c26d47e930a350eae4bd263e4e3c11060d8742456930b5b0f244cd26180216e30ed085b842bc20941040d8286c3c361f69060d8586c12360b5b0f7d82b1c3b8e1d3b0bc38231c2db614a7117888d447f1234f10ac94fe262dc615130ea485c7414861e0d0a5a8a624149217710b1482074624217cc94c4c75242e3a1d090f84858a43aba0ba30b8e87574100616bd053285d64691315e5052a4922618021d490b71858746aa238f104938549c3a4e1727060d8586c1236171b040d8736c3e4e15a70eed8261c3e0e14db04a08d3c42b2622f118f88768411c216e1056085b041382179f052487da4185a1e2d052f8217c2d461d0911a8858a414861d0d0a7a82aa4149a1f150e66820ca63e31d490f24825243ae208f10b148217c3a12082d052f48bc63a9208e90e74858a269e30bfd0467493c63ae216289c78c30042e3a16e30e718538c42421e530ac9875743e4e14a70a5e8268c1836091b052f8201c3c360c2d0416825042f3e085f0b708e9c613aa09b49538c30043a9216e304c08e4c411d21ce9062a858a439b60adb0b6d8276c1836161b048d85c6c16b608070ee38249c39361f9b0bc38591c3a8e0aa71d98896842e3a161d0516824b43a5a3a41052f8217c2f3e17610b1a85924136a0b8d0eae85734179a0ba3050e4ecc63f0616431bd08577c3a5a3a410bcf85d844cc139318fb4830042dc625910ed0825842ec21f21045085e7c185a1d2d0f168297c2bbe085f0b998f34473a223510fc18bf463b8e17c7060d8246c3e4e1d2711e8c738c29c62dd18be18fe426ba324411780858ba73a316e304a38751c1836091b0ee38249c294e1f830e718538c2f8636609e68c5b8c6aa23351060188d44488209470ea3858bc1836091b05818249c294e365099a8c9944148523518601891046102162e9aa8c5b8c3b8e17c7060d8246c128e1f270e938e6826ca331a10e71499462dc6161d17c88251c3a8e0c1b048d85c1c124e14a70e868538c3bfa3f918b518564a5f23171d11c88306c3e8e2b918eae8ce46134616bc91c8c5c747b23092716c8c538c6b2309a30eae49646180216e31b608cb842be214a1058485c24121216a10eb78297c145a082d0ef68577c10be173311f087fd4101a0c0305a8858bc7fc21f831e088f8442b2615e504bc856ec3b760c1b0b0d8249c2a8e21209f08c5f0c17fa1ce304938306c117615bb1108c30e42cf13c118ea487c9c154e0c1b0b8d82d6c13b631409008c5dc42c513fe18ea48771c2f8e0c1b048d8736c3eb6314091f0c2b8c3f96082b0615852cc15661eb30b95853ac2a5608cd0f918244c2c66176d0e8e4cb863c920b5b0bad87d6c29b60c1b0b0d8246c2e36149b0bcd8736c170e09470f938569c3b361ddb0b63857ec3e0e17c70b938d00457421f8313308de842bbd366184e98564a4cc31d490b8e828b43a5a0a5f0bcf854342c6a1d5d045e85cf43a0615a10be6859a413a137a18b8e89e8629c6173d0eae4ae862dc60c8310d0854342f3e1d2d12d0c577c73431ce314d0c848463431e530ac9486863a92171d0b71858747c42162919908564c3bfa0b530f298743414aa1ce30eae829a43cd215df0f1a85684145a1cbd0be68297a6643171d0ef2884842bbe0a2d052f820741066312185d187572424332210b8e4f8862e3a16e319e08564c784215df1910c538c44430aa30eae4f0862e3a16e30516874b414be179f0b1a878343aba080305d189f0614ca17cd0fe982952678316e30f32877f43aa61e5305fe8314439c60aa90aef85dc4125a085e9b60cf904680228c10f2482d6c3eb60c1b048d8251c2f8e330104674a30618021d490b84824243d420a5f0616820b42f3e085f0ada8201c2c0e0c1b0e8d8736c11b631418b1485dc412913e418f938306c16b6080711204e9062e120a2d052f4c9062966172a9120cee043f9a1e489620c22443d913441855985f2a48830b5105bc830c4181a228104394fe062966087297c0c28c42f960ab306394ee06180217090f508297c6b020c2d0bcf4d6063f9a15b492c0c306c16b539818b9887cc414a20b1113404fa062e3a16e30efe894024d031d75060688a04179532818a84858a2450314b30fe54f2063a3616069640c536c3c91348185b8858a249031d5d0b8e4e2063aca099905dc4c2065e02171c9040c5c747e030a431780c740c3ab937018f48858a24e031d7914804ec062e3a087d0eae4cc062e3a16e30b218290c17fa25018eae8540c2b2529018eb2826643d7121018400855243ffe1c9f0a6f879fc64012a018b8d85d1a64031e810f6485acc3d6616f29a00c5b8c2a660b330ac94a006128230018ba385c6c1635) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae30e8e87db42eda28750f648244c3b521e03056982ee42c1a174d049e8d1d24ceb3e150aa68ba5461aa1e891c6a8ad6440e934758acc830d248eb09bd042e4e1d618461f52943ac7d9411ca3704903ac7da4105e1e3315da8553a4f6b161b0f5387d4a576b1549057182d442b9e2eb50fd6821b42a2e16370e478797c6c6a1d1c975ac759c556936b5850682034107a0c34955ac20043cae1ef7046785d3c2f9e3d65141a8d8d4626a14b30439820c418621f1105d08acd63d021cb30b5982acc3d661d730bf982a2c39d63014989ac55cc17e61c8b04758c0526c6b08010b95852ac296615b30459859cc10620c310f8882e843d0128358aa482c7415c61e1d0bf682fb43d92089104188879410e60c730489852cc15660ba50f858722c155609eb1112820e410ba16030ecc856e265ab1549057185c943e4a17149a6ac5b542ee924d592c08206a71ab17271c6c8df6261ab1f691aaa8dd54176d2f5585468314a6eab152d056749d563c1a3e289daac8d542e5a152d0b5f48d562aee092d0b7b4b556164e2b589aaaca5544aab0bb70b96820ba52ab29851bb28ad647f8a092705c187a0c18361f270ad387b3c58a93c55857687d4a58ab0bb70ba78a15248ab30450ac44e15618a20aa8942ac59842f9e154f05a8830c410e616730a59856cc3f9608eb0a55896542b9e3ca492cacfa54732b0b1d057187df411fa0a0c9f4ac8b1447492e958600875242e3a16b10f58856c42f9227150fcb85cb4136e2b5904938306c170e1d5d04d1828d4179927158b8e85b8c2c3a094905ad8306c170e0a470eae828d42b9a0bcd0ae9828727c2b0c010ea48e0542d620a370416858b4145a08370fcb826dc4c0a09489c0acd994145a16ce980ac552415c61d1d0bb687db412261ec904728780c17721da91c40856642c1125e58f068cb1273cb1d1d14f2c59cc2b6614aa90f2c200411d61ceb0a5987acc10e616b30418828c43ca22e649672c3004100e1607060d8746c10361cdb046d8bd9667f23f049bb2c201c2c0e0c1b0e8d87c9c164e2d589eb2c200439e616f30a5987acc10e616b306188f99617422e65843087a026ccb20650b6749996391a16d49d32c2c7415c61d1d0bb68244c3c0608e505dc8e20415a6163d0a5148196105a162d05db820bc159e3ba594c289814674b2f25060048e9615c616e315ac8249c2a4e0c1b0b0d87c9c2b4e1ea71e528747412da176d04898234c76b215929e52c2b8c2dc615ed05f68244c3b2615931052c5a8c10653f259e4082c9a5e4b25051f824dc9618021ce10eb082502564b379906004cc9645e2232599fc8d7227a4b171d17128ff126a4b1cbd0eae494962a923bc505714a4966cf23b450fec4849629ba15fc9f12c224414612e2585038781c1236171b0be387cec6af1222584fe8730c18a52c2585d18540c1065242585d28314a704b0801058e875542e1920258ef6874fa7f8b08ad0eda83004115a31c49de2c75b416da330499e2c2ecc3de523c584038281c1836091b0f9385f1c6d8929c58eda8c7164ff221c584ea825027d8b14b30bb94bb1612360a069b62c590c7d020a429d62c2ba413221f309962c7b543b6922c58571828cc2c6609129a62c75241676173b060d8746c39b608db1178858a43a121e489da2c30042e3a171911a2c75743cb2094096a2c30043dc21f6104a04e5163a9216e30b0e87294154a0bc9041487ba414a93a458b718738c5d7229a10fc14f116135a25849622c300412821de1040d8306c2d3530459eac823ca408b1549057185fb417da1ec904768244a570b1fbd0eae4ce1618023b010b708a0025b0b1e1b04a04d616111a0a4c92c2c2c6c54022985840d8786c1836091b04938529c5ab126858ea38d7e4550b091b0b6d88bc2450b0c1b1e42c249c29c52c8586008736c2db60c1b048d82d6c3c363f0584a48bc1611e209409b82c552415c61f6d0bb68cc163d9209130f7982ecc2dd535058bb68244a4a0b26050f248cfe412121cdb1e088b8161836092716ac4981616b614db060d85c6c3e4e172716ac4b0162e3a36790f2c87572700b1e0d04ea826d45ff20acd04464bfe62dc6161d163449fe62e3a15b50f1a8757267f31d490f2482524121220109afcc30043a9209470ea385d1c1836091b0b8d82d6c2db60b1b0f24825242ee208f1167cc58a412120940927cc2d4c12c938f98b8e82cec3b8e3578907cc3004128e1747060d85c6c16b60b3b058d825243fb20bc104a04d5e614863679045e8757252f30c0105ad82cec3c9216a11b3cc53e42fb126798ada8290c3e7a1d5c993cc30043e4e14a705538306c1236171b05ad8201c3c3609db0eda8250445e22bb89ddcc306c3b8d2bb98be08252267730c010fad8281c3c921ea10ada496e63b8e17c7060d8246c128e1d271bd04bae610360b1b060d85c6c124e17471bd048ae610360b1b060d85c6c497309270ba38ad6251731ec90ff68244a417315490eb482da43d913739857187f2c11d61ff5199cc2fb4122523398e84858a27a7315751a2087caa6a730abd05e6494e6296608ea9c9cc5b8c13a60bd30ee6484e63cd20a1c9f1cc2f9414a92e398f59822aa6c730c010ea487dc416e22ec8991cc246c2db522398600875243e4e14a705538306c1236171b05ad8786c13b632d89becc30043a9209270b938306c2e36081b0e6d8536c65b125d9860087524128e1d470ba38306c1236171b05ad85b6c163632d98f248252412821d0912784d3663f9a3358926cc306c3e4d38d98b8d85c24590130d984b4857343e2a158d0fa94dd663bca081d04b44ed662f861f5295accb6442e39335993cc88d6611f208ce9eacc7acc14e52d598b8e85b8c39c614e30be18c5664442159290acc5b8c2f861d5304a64d9665fa216e2932cc30042e660c551a008577c294e0a2d0496874b412360a5f042f85e7c3c362f491bccc5d844531279986008a9c479321733062a8d0042bbe1f270a53828b4125a1d2d060d8246c14be085f0bcf82d6c3c3635c9114cc5b8412813c99860085b8c5a32) (ReplayFast.packedGroup 6 0xc310439831cc16ce14b3055987c2c391608eb11d1857cc107209130f0e85fb44e021ec9057382e9411221ee50a94829542f621fa50a734ac4e2e3a16e30a898764c2f861d5d0aee828d4134609b5046a82754542608670bf38265c4fc52a138600875242c3a3ae29e09c20042a9214b10e588219c55da0b510bcb82f142cc22455061849f8e15c60b511b1a8f5946c460ba10618821cc296608eb199c88e8a63c71d490b0e857242f9230ed0f748ba5275c7094118d1858a4143a1e65057685f343ea616a106418ce4261c70c010ea485c743aba0a350a81826d42d7a1f8304ea8200c128231a30b5082d642c520bcd0afc8c98c14ca1d8d05c687c14165235bc9931c30042dc620630ac98540c2d7a1f830b5089f04100520638b71858742a261e65050e829542f9a1c8905f248e8e17e61c8b056587f2c11d60beb11628edd263471d490b8e85b8c111217cd0bd4859a43cd2081d0ad0829542b2608bd05a987e0a71470c010b8e8948c519120a38400855242aa21e510f40822cc2d6614b30f59821cc2de635239620828c24a47171d0610858d4136a08d50eae857746c470801058e82b8c16a236351eb28f30c3e5a16610618821cc18e614b30559822cc39160aab04b5823ac17d617cb0f4082174458a3a650f888787417da177504fe8244a7d871d490b8e85b8c2cda1e6d0eae828d4134609cc9e61c55243a560b2b0a5987acc3916096b047582fac14e622c51d32820c42fda2c4099a1c7fcc3d660a4a9ea1c30043b8e17c7060d8246c10360a071d38825027c87171d13818538a6c87161f04168247a7487170f04168223a648717bf1121c20b4397d3c43852f820b410bd34438600825243c921d7105848250240871ded05a88d8d47aca3e830fb28d8b42ade15a30a718249c18361d7b0ea282d143d3215f1169e4fa0e6d5a15489741c78ec2d7635bc9341c5c743aba0a990f9c852e43e2a0c831f664d20e2e3a1f2704538306c2c3609270ead8538c2d1227038ad18757276070c011f468543474da1e8915768dc3454061f270a5382a9c1836091b0b8d82d6c3c3609db1d764a80e2e3a16e310ee8306c2b360b5b0f1d85aec3df61e870423896f42ad21c9504ca88bc439d20adb0b6d87b6c2c36091b0e8d8591c3b4e0a87055d8ab347dea0a3904288d9f4145a1eb70ecf8577c3c9e0bff0ef682d446c6a082f1eb287ce439720c8305fe87574153215930a788234c106616491d1685e8c2be21f650ef7876a41332242c9b3ec30dc10fe091f0bdf8297c111e0b511b1a878cc2f8a3d65141a8c4d43a3a14b30bb687db450ea164b0ea585c542f4a16cf0efc8d6f615321f3892dec25243c9208f10a7885dc42be208511a9e830dc10fe091f0bdf8297c111e315d0fb482d446c6a1e3316428f594161208ef04cc87594506a15490e8e87db43d922d3d9216876a26a7b16e3051687adc3b3e15df0f2782ffc3ed236650ef682d446c6a3d651eee87b6c590a1d1b058482aec3bde0a3904cc875941532242d0f9c8d0b42cca3a2d11eec234c2b253ddd8ea485b8c2c5237ed04348564c2cca0a5490eec300410361cdb045d8271c45e20a3918ae828b43d6e1d9f0aef8793c17fe1f691b32877b416a236351eb28cd7412361f5b17b24cd762dc615fb0be38dfb42b260bfd0fc18ba742e05315d861b821fc123e17bf052f8223c3ed20b511b1a878cc2f8a3d65141a855243a9231350e8e852cc12da1f6d143a821cc3a961ec90b8a820c42d5209a50588858a42ee20949055485d6c2c361dda974ec5c742dc60a2d0f5b8767c2bbe1e4f05ff87da46cca1ded05a88d8d47aca251d04ea823c4136a09490f9e87d6c3f06091b05fe857ec6fda1592928ec30043a9216e304a08cfe42eb61f5b0b0d8246c3b36093b0f5d87a9c2bf637ed0ac982ff42cca1cb9045c8214429523875054c4dfb63a9208d31d1685aa43eca16290532829543dca362d0ef74e7b6180209270b938306c2e36081b0e6d8536c75db22f117b24abb6530a26051bb68b564124e0c1b0e6d8c3b445e233a49876c30043a9216b10f58859226edb0c010ea485c743e4e0aa7060d85c6c124e09db0a718738c3aba14bd04da82134129216490f5888bc274db15490b8e87da45b1a16631866858b42f2e0c770b3b873dc2b6e1ded05a88d8d4176e3d651e668cab43e4e0c1b04938538c3aba15a3043b826643aca242d1a168dab63d923a2d0fb6828cc3a3932ad8b8e85b8c2c3a2d5904938549c1836161b045d8291c2b4e1d9b0f5d87a9c14721d5d1be68320c17fa159304698e8b42d521f65060e8fb343dca08771b16c2664485a342c9d16c55243d92370504488747443ca22c49a16c20243b51242d8bf98202c156615b3044587a2c5f9b08390f5c4df363a92171d0b7187e0c3e7a150304da8564c13aa17c30b32872e43ea614a904284fb362dc61f8305fe8564c154608329566c75242c3a17a9060e4f3363b8e17c7060d8246c3e4e1d2716ac4c336100215490571830dc3aee091f0bdf8297c111e166105a88d8d418623d650439831cc29660ab3045987ecc3e161c8b04b5823ac17d615f311628e9943c3a0bed0bf6820e412261ec905d2822442a52098905d887a042b321d210bfa856e25b1b398d0ebb85cb410fd398d8b16828b42ded318d851b858b43f2d3e8d860085c744ff21db50ada827543aba1f3d05218771c2f8e0c1b048d8206c3e4e1d2704a08b5646e1b0a370516826da761b1cdb1586c306c4721330d8f0688f144ea93d0d848b820b42c2d350d8b9f820b4137d390d85538b562521b3f8104184c43612da1d1c9086c736c590a2e0d860d85c245691260d860085c7445e208e90e748736c15b616db060d8586c12360b5b0f438211c39361f9b0bc38786c150e09d11f7a825042e1216350ad085924136a0b8d1a9282f327deb08f11c02859226deb1d490b71859b43cda09cc997ac5d642d7922f58fa7899d279eb0bc50be28271414ee0b9f147ac2abc61eb08230a788fdd639c61f051bbac549c4eeb161b0f3d4edd62a92))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b47847c87d3a568f0c010fc187d3c4a8e1cb90ae0822e24a8f16bb0f5d8a51e1836161b04a38549c6f412e478ee385f1c1836091b0aad8251c3eb61d271623cad642d1216489223c5c7461f61f951efd823c4410e3e4304938549c3a4e1727060d8586c1236171b0ebd8521c1136093b0f5d8261c188e16c70be38536c2c921f0904468dfec510e1f830eae8568c117a1d449443cf01c540e0c009043c3004128e0b47060d8746c3e360b5b0f1d85aec100e17070f438211c158e1dc70b43859243e12088d1bfd8901c780e2a078f9c85ff43f822ff89e03c5264100615d504104901e2c3a16430e5c8fbd4293208210aea874326ff70c010ee0829345ff21cf50b7a8590a7bf726fb04a38306c2b361e3b0b5d82a643e9e2e83045c85ff410a126fb860085c747c860927060d8206c3af60941058482d146a4a1544987dc300446f63e43049385c9c1836171b040d8536c62f5237b86008251c2e8e0c1b0b8d82d6c1636317b8f248252416122f04973dcbfac74f615971da54e9ee2e3a16e31b5d873f415fa1497062e87c4c73da14e317dd87e0c7f7708f90ee74beee3b8e17c7060d8246c39b616270fad8cc946d960a629addc242c2a1614b305598562c2f161ef90b024baee29661d4a9b5dc30043a922ecb0488854443a2209e7058b8225c132e15810fc087f245b360ae71a2d8dd944c0a3ccd0f248252429e214e70e628f16c5ab209270a938749c164e0c1b0b0d8246c3a36155b0a9d856ec170e1f470ad3824ec3d760a5b0afd87c1c2e7616891ded8ac6c48d527db8a59822ca77b70ae30b718564c11a616a3126d8300c16061f670eb285de43ed20b511c408722c151614b305598752c29d622c504898d36e3b4a1714926dc5c742dc6161d10ad853e43fb236790e9887e0c14861d5d0b4c82af42ffa0b39052a87f4c139a1d0d05c6826d242b72b1b05218920454b617591d2dc57943cf12a5b8b5e87b344d060b669e2dc7c9c561a34829a2dc5b8c128e15470ea38306c2c36091b05ad8249c3ab614a70f248738c29c62dd10b444b66e2dc6241b134d8251c1836092710cdc738c29c617c31b4dc7a8c2b25269b93028f90c3c92094904938549c3e1214f1060d8586c2a761fbb0ebd8291c2b4e1ebb04fc8f46c563708f905b34cc6e14e6231b8f598742a7a3716e31a35858743dca1ea30ea28d06c78362a6a9f0dc7cac156609ea9b0dc23ac43ca14b30f88821cc41460c309e0dc2c0c2a061f589a0dcb32c2e39241b8f938529c1836091b04938751c7c852feb860087524392a09950fca823a47e5609110e888525c2b2e158111754a7ae2e3a14e316ac87c9c3aba0c1b0e5e82cec6cf12aeb8b0e8cbae3a1a0a429175c73647ed60947060d878ec2d7609270e718208c40d53f6b93028d2ac124e1527060d8586c3f761d7b052387c9c2b4e093b0f5d8e1ac15ce2c6b0f518c9ac3e12161d1c948a9ae183a08329935c5924168a14f104fc4b1ae2dc6346b8ac9891ae77e60b669c35c2a142bf230f51035cd6f416cd3fab8fb3879e418f227ab8e8182362775708030a8187e0a6757171d0fc18540c3ab92dab8571821cc2ce614b30ad9823ac3e9622c5048985d942e2926ab84858742c29661eb3047585d2c595722c50b8a4d2ae39c62d59041187c9c18362e8305b34fcae2e3a16e31da58e7b445e21cdb0b6d8276c1836091b0b8d8771c3a8e0aa716ac873f415fa1f829715c7ffc2bfe0a97054f853fc73da342b17658b72c45e1342b860085b8c18aa09330e998564c3e4e14a705538306c1236171b05ad8786c13b62f6496e5c5b6c13b6091b0b8d8751c721931cb84a3883e4183629789765cd7e4774936cb8ea48792412920b090a8485dc4590a16289665c59643ab934cb8a92828943cdd38cb848d8751a5197080f0ed18523a4197156104a04fd2e3a9216e30e5285a9451e93b4b8b8e85b8c16860af71cf68738a5a971549058e82b8c2eda1f6d143a8811412261ec90f0182b4c7216160d05dc87d3450953c4b8ef9877ac5eaa15289225c2b143aca17149425c5e143c7a14a29025c5fb43eca2d3c97c5c2c7415c6290b0edc830f43c06085d0489827f42eda1d1d0efa82dd2531708010aa487c4411221e810f6485fb43eca1da90f108a42a45170801060a88b1411d614eb0e7582bac29660ab30f59856cc10e60a8b0b598522c186208310f88820e43d020a210f5c4e42e2fda1da89485c7c2c39162fcc9085ca8cc79861f2c9705c20042f420c610f404e82e18aa2f491a004c82e68160a4b0f5985a2a58171f0919f94d02e4e02200b041c8312c1566088a9005c26643aca1f8497f9c201c63d22ce493f9c564c77e70bfd0b32872e267e71fa30f7282d1414aa1fa504fc497ce16a236351eb28ddcc4ce615470ea38a9cc2c36091b0e9d82dec2f0e1da70b6d8529c746615490ea482b8c2dc63cc31e5987cb26ee70801060a88b1429d61ceb05758879415661eb30ad987c44151616b30a45820e43d0215990f5c499ce5f662bd31bd94a9ce2dc609470ea38e7441836091b04938529c29c61ce30b518c6827f671dbd123a4bece4c6638a29bd9c55243a920ae30b718201c2c0e0c1b0e8d8736c2a761d7b05c387c9c2b4e08db131982e5c664a16f705a88d8d47aca3cb38b30830c410e614b30f858722c11d623a3041c857b42fda0bed138087b2412261def0f148764c2c5215930ef2852243f462c250be687d142c6a1f589319c78cc7467172d1519c2d446c6a3d65181982e84186208730a598a0d44745303384008a0d4474614b30439830c410c22b3495e9c598c56b209270a938749c164e1727060d8586c12361d1b0b8d8206c29361cdb045d87eec15f60b87052387d1c3e4e093b0f5d879ec2d8e1ea7051d857ec2f8e16070a6d8f8a42a1a3ec318f18d94c62a615e70e6b87fbc714531538b718ac4c2b2608d31e294d94e15c616e304cf82f8c562615931e29c5a8c78263853051c8c38a70a715490ea482b8c2c3a17e704cb877243f920b511b1a8f59479861f2d0f44859843dd2) (ReplayFast.packedGroup 6 0x96b050585f2c3cd61d0b0bb58f67c6abe0b190f4087c743b7a16dd0e6e87b7412a215d90eb185dd4173215210e518787429a6160c9aafc2004163a0ae30a8c8530410ba09bd0aec858f43ac60bc305c985db42ee9225f91f78552278bf349f04004b17e163a0a310439829cc29661eb3045982aac3a16259f1ecf8246410ba09bd0fcc857627b3f0b1d19778d67e665e38ee92cfc20043d022caf0f0c876f465dd3e9f84008552412a21d510f408b2bc3d921e19056a831c43981349f8f8882244783e2f1f04a88827e3d022ef712e74bc7e1002154905718d8d47aca0c310f64821cc2fda14b30e8e822cc17e61fcb0475831d42eda1e81050682034122609210e698e42a783f1549058e82e8472de0bd10e598d8d47aca0ab30f6485b2c105617ed0e8e831d46d6923ef84308e5bc116616b30a5987acc10e609f30a6582f2c2e5616f30e75820c43aa2284e9977c28c466361dd89e77c568412f20a9b048d82eea71df1dbd042e4a3be3c9e172d0adb483be2efe172d05bb4bdbe2bbe376f8b96859da4edf0b3f049685dfa56df0c010be087f0439093d6f8b718738c29c61fc31fc84e5be7cca080094b7c57e43e09316f9f7b820c242df1d1d05a88d8d25cdf08010aa4828442ece38810e734c9be163a0ae30bbe823f412e9346f840082e842db2286f8b10830c260df08070b038306c3a36081b0e6d8236c45e221ae99d7c206c3c360c1b048d82d6c2db622f10f244a6be3cca1f5298d7c2c0c2b2521af8600875243c9209490e8485c242c521d7104a048abe124e31e91c6a4b2be10020b1d12e7821cc14e614b30f59822cc15561d0b0f40821743c32332f991782c72465f0b1d0fff8598418620a730f598742c2f561dd90b6c87f742f79362f859f854b416ed3a2f842f854b42ced322f8eec87f742db13c2f8538854a2585f0b1d0b8e82b8c2dc61efd05fe8564c3aba08d30aee8244c10ba176d056a85dd2479f171d0ada8bc046d9d35cf8fd18564a4b9f08010aa4828c418621f11044887544640136cf860082c843e4209789567c2a64157132cf8400855243cc216610430873dc2cee1f770adb87a0411661cb30b59876cc29660ab30f5982ecc10e609f304858592c3a9614cb05e5874ac2e5615ab0eb5875cc2fe60c4b041585fac2de61ceb04d588b14731e284f8f648c13e3eda08910e8e820c46f1f0b1d057182fb417ea09130aba82dd4174a14dd1332854a2731f154905a485fb47d1d218f860d8251a7d1f1d1d0571855b42eda09130a728f23c3aa208309e47c2f4414ea1e75063a876a46c1e0b1d0b7b8e6342f8a16090b8a8748c2f4a0ad31c87821742d8609190ede82772721f0b1d0bcc87774108a1d630ffc87b626c1f16630f9682d3410192a0f926c8249a641f08910a944883e183608069e07c28c418621f1110514903e2f86380f85fe87d4a501f14e504894c03e3ea6164d0f32831943de137f7840082c7410e60c730a5982acc155617cb042e855542ae939f78ea482ea410d20a5490fbcb8e43a153ef79fc08722a5def27db04394dbde2e3a16e30be18940255ef1d490b94872a414a93cf78b718738c29c637a10be18274c3a8e15931fbbc246c294d2f778b7182f4c13a617cc9dbbc249c164e0c1b0e8d8206c128e34769abbc73cc3d9125778aa482b8c2d661eb30b79873ac3d9209130ad285d94476d2a778ea487bc4139208a90e948f8e268ef173b1492491de39820c73055985eca60ef15490e7982fcc5f6f390b0f644dede2ce62dab0ad9858cc3e96171491dbc22cc2d6614b30f598752c39d62caa94dbc2714488e156f16b38ed1c5cae22370bda830042e3a1f4f15738db9c1836161b040d8526c2b76094704fd8301c2a4e09410eae8295439c614e31a73852f4397a1d890426828bc136a15a10eb282664143e0a510f30830c4646f3f811485488de18022547141b88b5c1282300118ab4a0de77ae37a10a938586c12761f4f0bfe88f9a77af09470ea38306c1236159b0f1d8741c124e15070e7187e34109a0a99136b8db5e2ffa08b8936bc7e44176a09f5064187bd245af171d0b0e8c55c128e1547060d8586c100e170705638771c124e2ae70f138738c29c6084d0b9e8298c100616430e86858d4136931579bd08549c2c363d96972bca39c1842249712a38865c6f4209270a938749c2e4e0c1b0b0d8246c2e361487049d8261c2f8e14db0b2485c24111a2d971ecbcdb9c3e9d2d978fa78d6f42ffa1643047a873d4149921978b8e8251c2a8e0c1b0b0d82d6c124e1e270b248538c2e12173d05314925e10020b1d140b8251c2a8e0c1b0b0d82d6c124e1dbb0f138592429c634e70af885c2412460a2f053187594133215dd0b228212c189614b305598242c396616ab0f408217410c215190b6c4a05e2e3a1f4f0eae8f79c2ffa1f8305e38586c12761ebb11f3c2a6411713de795738306c2b7634e705178db9c2c36152715ac8810c2a3d36e78ecd824ec3d763ce69573c566c3c7616bb1e73c21446b792ce7976285f1a69cf0c010f3c8728414f128e786008250410360a1b058d8306c2c36171b05ad8249c3ab6174716234b59e1802098104788b91c768e2b4710538999a7ccf179b0add85b443cf126678aa485c743e9e17fd12d3875746b4e37a10e818871c2e4e0a2f044885c6c16a21d6504cc890b429b63d650b2487b242be2390a9ad3cba9c148525a786008251c7d8e0c1b0fe085aec3e712ea7860085c743aba30a70fe087ce42d761ebb060d8586c2ab6175b0a938b11a614f161d1a934829e1802171d0b0e82c443b821f4f0bfe8fb1c3aba21c705218d49e704e09270a938749c164e1727060d8586c12361d1b0b8d8521c130e0c470f838581c29b63ef50e864e09e2e3a14e315ac872f42a3e3bc7060d87a1c478d3bc78add829e440860a2e91e3c2d6c108e164917fc85a24111a1d5b0b0d8721a438f0c8314634fb1e128e1547060d8586c16b61e8704238249c3ab6164917fc8538c2d9a16889463c8204145e1d6504cc82d44521a290a93a3c2e642db1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161d0bb08ac9413c2081b050d8786c2a360b1b060d8586c12361d1b0b8d82d6c3df61e87042382b1c184e09270fcd876ec2f0e08c70ed385b6c397614a70b4385d1c45e2340118408290c296a599104469e644ab2215930af29b64413da1771157b87934144a0a22b6c8c3134149a14f10511556462dc61d530f2983132f32315251d22566462dc666110ac985794f5c25b610a6282094109215251cff82e8c584a0a230b5e857b4129a1e9904b685de4e9220c0f0e478263c3c9e1e330fb497042e92308013d888545c2c6e1e5f0bbf82ebc3ed21e330e8e85cac115636350a5987acc12a208b30e8599c463d021e190b6c5ec463ed275110aa482b8c2e4a1f250ecf878cc3a3a17150e5582ecc11957511af08858cc3c661e150ecb85bfc2bbe1eb705ff877bc5b5641118618825444b9d5e11858e970442b3a17170a9b98b82cc231d490b8e85b8c3aa61e5305fe87574129a0c390bb896a8483415c11840085524163a16e30ac985794f5c25b610a62821242a4a39ff0aee8b09417460a230af685af4129a1e9904b6874742e561f2b0455852ac29660ab30f59856cc2c160aab0bc585f2c3a16176b0b39830c4142271e120f0879542aaa0974b8f0c2004163a15e90b6c5078610021549058e98b84296214b7058087adc747e0b56bd70c7524144a14f1052a8292410ca2338b170c20042a921d492db08212473fe2c250511857b4103a094d0b14825b43c521d1d0b95852ac296615b30459873cc2ce677618f64830c4146247618b289ed863e221e80adb0c29542e3a1d5d0401854e4834163618b8e87c9c294e0c1b048d8201c3a8e7e60aab0c586c114d65618ac9915863aba79619c658529ab2c3171d0ee385f1c1836091b04a38281cfcc31d5d051a85ad2dcc30c1b040d5398615827661852485c84128166618581857943f060a550fe38746c3bf5726185da827d2a4c30c010b7187c84164236cf063c82c0c187216650ac9591863e420b21063c5e18616c20940ac30c529c2b2568618b718736c3e4e22f119928564c3eb615e537d0c246c2bf60a54bbd0c5c6c154d57a18bfe830e2cf431d5d23d0c24d4fe817ba18ea4823c4bb421d090b1482e4439da0aa8a1d0c306c128e23c4aed0c5924172a0c48a6d0c20943e121648aad0c275411e209b50eda83124700a0acd0f268293415da0a22a0d0c75242e3a0a790f3c872f42da216690e8485f328d430c39053c5ea86e6020c00ad50c27942c516aa18b718587416b60ac70ee395b042c9233250f2487e0c10060b8d056d823a42a26161b0bc38591c143a15cca850c5c74100e0c070b038c1bc1836161b0e8d82e542f2a089504128206c2f361cdb0a9d822ec2b7609470f938569c113608db3490858d42e1244c105689fd043ab96921860087524128209d50478831243a1216d10b1491884187274410ec8820828c430c7913d58f99ab44325e504038c1bc1836179504a38cc3284431e2518375f086100e0c1b04a387c9c680223c4aa10c76ec1776161b048d8229c298e5140a410c30043a92171d0b71858743aba1d030b5e825e4174614a105688564c143a162905fe8573415da1f830ec689ed4178d7dc18b0d87a9abb831d5d0e8187e0a9b8309130fa982fb4621965c1860089a14580a4800ace0c28d473fd69c18afe85dd293831d490b8e826d4171a1d5d05e6857343a061cbd0b34825e2ad8316e305ad8771c664a16490fc182b6c13b60b8d05fe8586c2e361787055398504179974c18b1495306154e171b04ed513063a9208070b038306c3a361cdb046d858a42ee20c48bfa0c75643a063ceeb7a0c75242dc609470aa38751c1836161b048d8566c16b61e3b0b5d8201c2f0e16db0a5383124136a177105c6858a410a20a990ae682ae4103a6240b8a0c2964a28316bd30a0c2e8c2b254141858e82b8c12a20c310439852cc3f960aab0475821741226083505f68280c2c1952418fc19890617fa1592a120c5c741042089b0b0d8301c419174418b8e85b8c3aba0a350e818f50c3f060bfd0f1c8564c7cce4041840e8b092ff030c010b7187c6c16b615db0f1d8201c3d0e08470ee38309c9302658104a0823c413aa0c4904da82b343c9a0a4d04a98288acb03171d058d85c6c2e8e30c9054c5260618021d490b7187ffcbe020941050d8786c2c36091b0fcd876ec3b4e16db0a538e7fc2bba1d030fc182ff42b2608d31612857b4103a16d10b14879e42ee21d390554825b43a3a172b0a5987f2c18d67f01848185832be0308f104ea82084189209b50ec882b345ff17b0186008bfcc4d0a3e293980d640418360b5b0f438211c664a35c90b6d873a412361e1b05438fbd412815901860085c74103628c8b880c30043a92171d05aa85d543fce0c5f04da8201c2c0e0c1b0e8d8736c11b622f12500c25243c921771119c588062dc609470aa38751c1836161b048d85aec3b7614a71df98564c16063a5aa400c2504e003081b0f0d8306c12360b5b0b6d8cc926fff0a590eae49ffe1676173b1a628306c3a361ce9040d8736c11b621ae9cffc5c741636171b0ba3875727dff1fbb0ebd8dbfe13f21544937fc5c6412813aff8b2887b2255ff095106184cbfe15c617e50ed2859143a460912927fc306c3e8e16bc947fc2c7415c617c51bef8250c2a861d430a4e87a7413c60be305378c9fc10c2396f0459852cc3ce60b8b0eb58758c15b209050b02856943ce1327f8400855243ffe26bf050087c443c320a310439831cc29660ab30e7982b2c3f960c6b0bc585f2c10d60c350481824142bfa08c1063885dd43d921e1d1b5fc75442c1926bf84008827c12a21fff1eb2830c410e60c730a5982acc17e61fcb0635825cc2f161ccb0be5821ac120616d50afe894fc3eda08910bba494fe100215490f64879c42fda1e050b0685f941242390a9d1fcf0fc10b92a3f848587b2429661cf29e1fc2c743e3a09190ede85b0c3db209050eb18561410b12fdf8f0c8d57a6fbf0801058e82b8c78be225f162f828c410e60c730539852cc15661eb3045987f2c1556) (ReplayFast.packedGroup 6 0x17cb0539822ac3d9222c5182757066100215490b8e82b8c2dc66ca92a74852c439620ab10a9b852dc2f2e15890bb987dcc11e614f30a5982acc3d6615b30425823ac2f161ccb0be5879ac14e608ab058588b1418621e5705fe98ba42fca1da504898234c2b261f2704538529c2c5a0c1b0b0d8246c186e092704638751cc6c21d5d15ac8320c296a0c2519c887d5c3d321f84b174c7814ff9270290ee19b3a62eda1d1d05fa825d2a9d30801058e82b8c3ffe73690fbe823f4113a169d2088821cc14e614b30f59822cc3f961d0b0bd587a042f7a09510aec8548418197369beb490442a6d314b504638751c57217d698400821cc18e60a730b39852cc15661eb30ad9822cc3f661cf305f98562c3f960aab0635823ac2f161ccb0be5827ac3a160b2b0bd587d2c29561e813134941a2a4d317b11907589a62a920ae30bf2876942b4a1ec90b28921a412261fed0ed4877c43fe21f2ca434c73dc3be2390aa834c20042a920b1d057187ffcdb5209430ea1852743d3a0be30e7b878142f7a090304a885ec42bb21ec90a9085fb42c196da9858e88b142e2a6ea9042e87e642bb21ddd0bee82544cd521d210b06875343e597ea98bb68a03c3d916ea9848c9c0a42db216850f7c59aa6163a0ae304a89b2242c5a1d1d1e2f82fb42eea09130b6a82b7418a56ca98aa482b8c2e4a08a50a6b85c7c2d3e1de3063b958a410020b1d0b8e85b8c18620a5104a885d3c3d020bfd0459876cc29660bb3048582e2c13567029042e857743aba09470aa38751c1836161b048d8249c3a761dbb0a538564c160615e51b67825e411b20c250f518538a9c5309251e228b512ac530801058e821cc18e60a730a5982acc3d6608b30fd982aac2f161e6b0e8587a0412a270290ee1821743c0a1f99041a826243a417029858e824642c0a175d0eec5ff26163a16d50f6e82b742c0977c9840082c7415c61e550aaa82d7c15be09750489894e4179563c984008552415c6091311db823ac2dd61e810a5982ecc10e61ef31d7f830c293936ac90f1982c543b3e1e4f0ecb85bfc2efe15df0f5b82ffc458a08eb0a59821cc82216ac9907793322959308010aa487ec42f621e813e64c77c43d915cc9858e8d67c3bb14cc98b8e85b8c5b1a154d3b688290c296a550924448955417fa52490af28564c3e4e14a7060d8246c3a8e1d5d0aee8200418020b1d17b78a3bcc1a24a49307885de492a2096d3b189b6242e5a1db10b608767c2dfe1eb705ff8b11478be0c2105188b2bc10e60c73048c852cc156632ef045985ecc3eba1cc10f405292618ce172d0ecb5492618021d490b8e85b8c17fa43890add876ec177617bb060d8586c12361d1b047d87bec15b6154704538531c174e1d5d0ac9996c417462c25162285af4103a16c10aac858a4db121d25157b50e266d9e2c450aa095622db131e8706138288c1299558984008bdbc51de60d10bbc92544ec62172d0ecf8765c2dfe1eb705ff8f17c146208730639852cc156608b30e7982fcc11d617b30f408fa7cd91241f10aee983c2d91315490571881143eda176d0f648244c29ca1df10ed4522262dc61f6116a28286c3c360b1b0b0d8246c2e361f9b0edd8231c397614a70ba394c2417fa71411cff54c262e3a0c392e848dffc14f15d098b8e827942da237ff0b3c554263bf21cd90600875242e3a16e3351896fc43aa60b530f2982ff4ab22094d0b6082bc4588a1f210b9082c849fe2162904f28db3c2b761dbb05dd85eec1836161b048d8746c3c76167b043d8551c298e083b0e4c875742d7a08630a66857e412d20b950b8253fc615b61edb0b0d8746c3b760abb110856fc618021d490b719a7c42d820af116229d7c42bca09e526f8dd3042b2575f18b8e8db3ccb621dbb0b0d8551c3ab969f1a7388253412da45712478907c65ede28ef0bbc92544163a171d30789d8c42d3a1e9d0f8e85cb43aba1d9f0ecb87adc2a8e3c5f0b0d828c43b760c731b6782acc588a1ccb0be58550469a948f18aee8bdbc51de60f1858e85de492a276310b968767c3b2e16ff0f5b82ffc78be0a310439831cc14e614b3055987acc155617cb0e85821742eea55718f6e87d743bb145718b7187c54112a0ae50af28564c3e4e14a7060d8246c2cf60c7b14b7539c6180216e30a61981c43e2a08950572857942b261f2704538529c1836161b048d859ec158e1dbb063d8200c2bf20b050f60878e4588a70718f9082c842cf16071860085c742dc655b10eae8551c3a8e17470b0d8246c2e361dbb0a5382c6c6d9e159304a08234c2a824db0aed8c244c2eda0c52a6d8c2004de620ae2aad8da6c4cb630c010b7187c84a84236ceb4d8c5b8c588a154120588564c114e161b0463820045ede28ef0bbc92544ec62172d0ecf8765c2dfe1eb705ff8f17c146208730639829cc29660ab30f59822cc14161d0b0f40945443d320b990b5e8218c3bdd40b1840082b8c11a66f318bbc925445ede28ef3b1885cb43b3e1d970b7f87adc17fe3c5f0518821cc18e60a730a5982acc3d6608b30475825cc141609eb04798742c3d02091328a885db43c420c530ac482e942ae176318633831dc3eee1cf70bcb8df7c2ded6a318600875242e3a16e30f438561c3b0e0c1b048d85c6c1036155b0e6d856ec3f760b8704a387d1c3e4e15a705ed87b1c2af659d10ac9857946d9e09410f6085b04158208030fd28757417462c250b5e820742ab216290afc82a24160a148505e682e54131a0aa8ace8c75242e3a16e305a98794c17fa1d5d37a882254dda30ae504f29d542eda31d0305818320c95a21e87060d8251c61014ad1860085c742dc670d10ea98794c3aba094d04a385d1c2d820c1b0b8d8201c163616b5045082502e1a316e331b08564ac1a31fb70b96879bafea309c505e287edadea30c010f438761c1836171b040d822ec2b761fbb0abd830e46d9e0a7904a0855643d8216c10afc85212eaa316290afc82bc43e09455184a887a02f2a30801058e877a4e3c149518be282f142ded5151858e857642db208dd058c579462dc6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17793fd25c1963a92162917fc9010411197fa584008552415c616e33be293a94b14a14b10e58854dc296e17970ac485dcc3ee608f30a79852cc15661eb30ad9823ac399617cb0539822ac161622c506189e2943cae0bfd0ac98234cd9d20912a752c20042a920c110f08828c418e60a73055987acc399617cb0e859e2943ae97ca5860085b8c3e420b211b67859e42bca6241061c5e296d4720b1cac52c7524163a77c5371287ddc2cee15b70e7b99f143eda17790f1482244822216290439831cc14e6167304f2852cc15661eb30ad98db3c155608eb0e6585f2c3a160b2b0a558b114458a17750e8e855043bda16d50f9687b747b3d6e25a022968942ef25625bca88742c3d660a73222c568963a9267c50f14822443eda162904f28db3c588a1541040082c74ab0a14b3045987a0412a21fd1063982acc399617cb0bba85b543dba1f5d0bbc8cbbaef8b14c516ac92542cf8b1549058e82b8c3ffe5ac505ce8204c293a1e9d05f1873dc2ef241110439829cc29661eb30e7982b2c3f960c6b0e8585eac3d9209030ea885fb42c1a6ec5840087ffc2e5a162d0bde830d42a4215d8ad62c5524dc8a43452022993142ef242c5a088821cc29661cf30fe59d3163d921d51302259316f18a6584a262c8f746e0978c58400830042a9208730639852cc156608b30e7982fcc155608eb0be587b24458a1d513b029b2243d02154116178250418727070a1a2c552415c616e30fbb859dc2ef241110439852cc39e608eb0f6488b14ec0a176d04898234c2b260bfd05db5b91610021f113e2287ddc2cee17792088821cc296608b3047587a04458a0951178f5f1161002154920229be142ef241110439852cc11661cf30fe587a043d9209513022c5fb4732940458bbc85cb4c0b22f6eb7c2c5524bb0a09512ac2852cc39e60bf304759e8143d9222c53644820542b5239e520885761610021e810459852ccab0b087332c2c5de48221458584008552415561eab04d5852cc3d660bb3043985bcc3b660c310f64859443d015685af289f2142a1a37250f0d82c6c1236171b0a5385d1c68022080be42c30043ed24d05054a8d00411061d830f938229c294e0c1b0b0d8246c100e1e87042387e6c3b761e1b05438751c2d6a36cf16a28b1142d821d490b8e98d843aba088d055e8bfe412f209c90b685341693921663271499ce4fea21779237c564162a9276050f64873cc2966087305e585cac3fa20b7505fa87472ec0b17ed0ea88747453ca1fd0bd02c552439e67cc9183b5281613860c52b902c2e1ca40b0c1b049358816180209472bfc8306c2d821e5b0f785d0162ea21df1183b5901612160bab199785ef43bb168058aa482c743f661cf3055587b2410ba17510ef893fe6106a1f990e9055fe63a9216e304a38551c3a8e0b47060d8586c12361d1b0f438211c3b4e16db0a5385a1c5ff216290ac98223413ca69f9840e82c0c414971f9842e85ef4155614b305d55fbe62b4a17b10b8a85624140a1e850f7c59be618ea080ca37cc20042a920ae324dc95de410da0c6d0a8b858dc391e0c7f0abf85f8c16ee0baf3c7c82804c57178f9840087ffce3720c310439852cc11661fcb063587a04101a0a0d041a8240aaef308012dbc85804de3208e6adbcc20042a920b1d0571986e414021e01048087c44146208730639829cc2ce614b3055987acc2b6608b30e798582c155608eb0bd98792c2f961d0b059585eac3e964fb90e5787ebc3f6e0a6f11629e1e410ba332f0a6085dd4d8f31f6d0bb687b24122617a5223cc53942e297879858e87c7415aa15190e6085dd42db20bb10bb6821642f4a2daaa7dcc5524163a1fff0f0c8ccbc2db21dd9042c85ef4113a149d056a873042eea0c710fd885db418ee2dab1f4f87b242fca1f2d04048c1da93731e5f302c5c6e6c372163720dc586e6ea326938a0dcc20042a920b1d057187eb418da1c8f04a887a04116614b304858532c17966a3904ba58ae63c321fb1365c87c4414616cb9858e821cc18e60a730a5982acc3d66160b055585e2c11e61d0b0ac48ccbc2db21dd9042e82164ee73175d04c282412ce730c010b718589410461ce304938306c2b7609470f938c2048a722c450f9082c846d9e3e113fac514e618021ec10b609a962d27308010aa482c74c3b24a3906088784414620c73053982acc3d661ccb0be58742c3aea6a39aab885b52947308010aa497d64181e1749063b872bc2c4a08230e718249c183609470fa387c9c61020a430a5a94f6410e60c730539852cc15661eb30459825cc141608f30e8587a042ae215890f1094542a7b308010b8e85b8c186209510ba787a0417fa08b30eae8564c29660aa306058242c2d7a1e9928a858766100215490b718320429621cb10bcb82d5c2b121625041187dcc11e614f30e7182acc3d6615b304938282c14e60b0b060d830c42b7609470f9382944a2a21e57184087a6417fa09793facc57942b255f598400830042a920ae3222c821cc18e60a730b39852cc15661eb30ad9822cc39e60bf304758732c2f9609eb0e85852acf2a21e8106108b1143d8216c1352c87ebc3f6e0a6f116282544cd526c890e8e82fb42fda091305d287b22d4b3161d0b128208c39c615270b0d879ec130e0c470e4288564129a086504f65116614620c3104489a1662a9241110ea88a8fcf2a16059840085524163a171d0b7187ffc3caa09550aaa8779c3dae0bef05af82b7c393a099d0b3b8d3c42c5a0a5f2c4c8754485320a31044887b2439e60af30a5982acc12160bcb05d5820ac12ea17bd1b82878742bb208d30ffa87a642b260c0304538529cc6c2161b048d94da2853315490439831cc29660ab30e7985f2c3d921d750494825d2b1330c310439831cc29660ab30fe585f2c101a1e1d04ba5bc6610021549058e9d46418221e110518831cc14e60ab30f598732c2f961d0b0eba85b543eba4d19848c87762ea3308010aa482c74b83215e9042b8303c131e084f054e856dcf2a2232f04858542c3a161d510a5982acc3d661cf30475857cc3996) (ReplayFast.packedGroup 6 0xae335a68244c3c3a0c52bd66c2ef429aa09193926827742a160ab30ed550b36163a171d057185b8c809a698d058a85854176e0bfd0eae8564c2bba09a3046996534183615a70419857b4d69a14b30555823acc49a085d04e18244ad69b0801058e82b8c1216172b0e8e85db412261ceb0f5985acc3d561e81042e82e64e499594d858e82b8c3b8e0927052185d8c3c6214c304bc87a64c49a14b3048587bace49a085d0f5587acc39d65db0b926c2ef4123209d8b126c2004163a0ae3045982aac11d61e81042e8244c3faa0bbd0a6a85db418a6173504f582acc1395404d8ea485c742dc609470aa38306c2c3615db0f438771c124e1d5b0e9d85e1c42b20a430ac9988143c6216a304e482aa412f217630544826346a7208d8b4c6c5c742dc6568d0ac98794c42b21d5d04c38268c2c3615270bb155a36163a171d05718234c2d46608d060d8249c2ec614c30eae85774961a770d11628244c3c3a1da5062987bac13d614b3055982aac2a1677b4b046c5c742b4e08330af69dc349e1b15dd0eae5dc3615c64b0d11628244c2eda1d1d19209a9d2961b0b1d04759fed439d5630d8b0e9c434112a09251b6787f842d361e9b060d8246c128e1f070be3874344101710d8b0e986d2a21b1d490b8e85b8c2c3a1e893d3a87c9c114e14a705538306c2c36091b0b8d82d6c2bb6167b0f7d85c1c3d0e084705638771c184e09270edd8786c18f60a870ea38276c45e2567520fa85ccc2a4a14e33b1a8794caf2a1d5d04018320c2b4609a30afc82234cbea1eed0f1187e9414aa09e50b1482dc4155217390582597d618021d4928ba825042d8209c105248bfe413923c5aa0fac7da4a5ea1e3f0bcf8743c187e0c1f040b82f5c3fbe153f0f19824b42ef26614a97ac30043a920b1d0b8e830b43a5a087f0bbf87adc2bbe1e4f0ecb8767c17fe16ff0bbc925d418660a950aca85e54110636cf04a0855043d8216c1052487c243a1215f90ef7858a4160a0ac50f14879bc8b0a1d5d0aee82174b8ea0bbd048c8cbbc3aa22f1ea4bacabac19062080a8bac30043a9217211b678292413ca2010a73ac300415c27860ab3ac300412c208e104a05e9d668021dd12bda5a9d6163a0aab047582174458a753510fb87472b8eb1549058e854fc2efe1eb70aef8793c3b2e1d9f05ff85bfc3cde1ec90e7985bccff6b14b30f598242c3d5677b5ba9a82172af6b1f692b1a830b43a5a1e2d29da85dfc3b2e43b4a9dac5494d26a55b4a1dada4d4b36a4db50a92956d29b6b1eb70ecf96ad2ab6b161d1aa88290cdd6a76b4acdac58742e1e1e4f044785494c36b365915398ad6414866eb58e938246cb5a976b58b0e99b54128e0c1b0b8387432b56b15df05ff85bfc2ef25535315ad3b94822208730639829cc29660ab30f5982aac11d617cb0ae588b14105e0b1d0b8e82b8c2dc60bfd0eae8564c2bba08d3042e8244c177a14d50bb685cd412ea15f50e8e54cd6163a09c53a9a82174595e1f99269ac56f42bb1753585de93462aa6b161d04a38306c2e0e1dc719755a4d62dc60b0318408564c128e1e5305fe8306c124e082f3b1ac549439c556358b7185e7c3a1e0c3f060f8205c17ae1fdf2e1a82c0c846b159305fe8733ab86b73d505218771c178e17c70fe38306c2c36091b0e8d8736c3f7609470f3d87d6c3a4e1dfb117899b542a7e1e330496828b42ef228ff05ef95b542fbd73d58b0e9eb5412361f5b063d825ec3a8e1d27336a854fc3c66092d051682f7c2fbe1d0d0b838221c18361d1b0e6d877ec45e21779147f95b56144a52d4b36ac5b8c2a4a39a0bd6ac5874b5ab1f070e865ab562e3a0a65383287572a5ab16e30a789eb843e2a0ae50af2857e42b261e530f8259356e72a0c0104e0872d4116a675504538529caf2a161b048d82a5411061dbb0f0d8db3c1281675586008d00486aa0941040d82c6c1836171b0ee390e5286ab0c010f9085c84164259551840909543a8e2d8d048d9a552b2ab5f9505215a5562dc6161d0e5d82eec3c8e7ca50e8182c0c610215930aa382ff42c360c390bc38789c18f20ae504f28318c143a17cca12ac5b8c160630810ac98251c2a8e1d470f2982ff41836161b048d8249c3b761cbb0e71830e4112a0c78afcac771c183608bb0add9f292af2b171d0f938529c1836091b0ee38751c7e017395bbb29f652a72b1e1b31cacfddc680143958ba388202fb2b08010aa492394e32a0c11050887844142e1fd10ab6831cc68820b74b8cad53942ef25694b0cac249c294e17472f4ac249474896e95851887c44112263c8ab4ad2a543fae092d0a9687adce82a1796a54ac20042a920ae327729e8542c3e1f3f0e5f85c3c10be41110439831cc14e616730a5982acc3d6615b30459873cc17e6160b047585ecc3c961ccb0be58742c165617ab0fa588b14cc2a16bf3a0a855dc178a162d1e2f984543eda176d0f648244c3aa214e5364485c543d024fb90bd25845610021d1d0bba82dd4f14a0bf5056a85304465d66158be291856145a37debd0ac55b4cbca0ae30496854b4105a7fe53a0a8e8bc3eee15b70e7b95f92e82b2b250a928206c3c360b1b1aa88306c1236171b04938529c2e8e7990bff2c2b8c2bbe16ff05ff8793cafcb41110439831cc29660ab30475857cc2f9622c50e8e8f17c17da59050bba8244c174a1c8d0a9459796125a152d1b218767cbdca0c76a4f2c251c3a8e0c1b048d8249c294e3d6eaf72cac942a4a22b8a772c20042a92172b0a55852cc2b6608b30e79859cc14620c310f88822443aa209510f648303c17de1e80aa72c5ccc680214a7048d8786c564a3b54a472c2cfcc1ca173313b7583964ede362f04168ac942a4a22b90f5f5dd962a920ae30a4695a143b8e17c7060d8246c10361cdb045d856ec128e1f270e938ac946e4a2d4518408d0043ed27ca516228550484ca1fad06368545c2c6e1e5f05bb85de4178a41b90618831cc14e60ab30f598732c2f961d0b3c52825d284cb786505f7831dcef8a17790b968767cde3267390e575e19690ca1de70f6b9629290cb)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b8a8fecd544799a25b932de5fbf6135a241aaf7ec200c18856efd8581829e29dfb1e3b0b3d87264390966fd8bb08ce128dfb1f65042c5ebf63bfa1f52ad7ec2c7410ba09190bd285c5411ca1765042c5f3f615c609130e728d36a99fb1e1935be82172a9fb16910a688250289fb1cdb1ddc85b6c13b6091b0b8d8751c154e7f7ca07ec55443d917f7d9d808db12befb08bb0add91a829efb081b058d8306c2e361dc70ba38ec042c856b7d8fcc87a0296fb0b1d0fff9c7e2a6fb55bd0b8e58df615c608eb05f582b4c12256d7d84a7826dc5649757d8fff99012aafb08b30ed9852cc1766090b04d59b9f292fb332f042e5c5f63dca1592a8bec5c742dc60b43046187c12bcfb17793ca85b9f62ef25cc8a73ec75743e7a16b4ab3ecb5145249667d8b8e872e45e020a38ad3ec5e4415516a7d8b7185e442dda647d0ac9589f6294e091b0f0d8ac9467723278a63ec74b48aba0a2504d7591f6ccc2607d0b0d852ec3d76773ca43ec2d441861707d853087a02a0fb16e50b14581f62dc609fb05e3829542fa61f82a7dec2cc4ef7b08270b8d8596acf7b150905a251ef649b21592bddec72ec14715bbd8ee385f1c1836091b040d8736c3eb64e751192576f629da3874b6dec52b454e54dbd8b8887b22eb7b1ea90f64556f63aba65bd84a38751c1836091b0ee38529c68020c42a8dec7eec3af61f45046287f1413f16ebd8b8e85b8c17fa1d5d04a38751c1836091b0f7d8529c680234890ac958af671961d5ca15ec752439b65aa1365ec3004103608bb0add992f612820c391a735e2f6117615bb061c879e2917b1d490a7482ba42c5160bd8e6d87b6c18361d1b0b5d82aecee7b0a390e5c55cf63d821f38b39ed7b741801473d8634820caf67b218f0e6356cf62fe21e80b59ec7eec3af609f90ea254cf63a920a650b148734418f209790b1c824e42d067ddcb29ec2ff42d4e1f52bc9ecda6c3a89593d8600875242dc60ac10b1887a442fc21dd50b1487bc42e4237590ac98599442b20a55045c8279414714a3d8f4c876642f321e2f0bb78768c15ca1d44b61ec56943eda14910a94550f618021d490b718208c3ec616a30ed18564c2bf20c650f82829542e0a16f10578872642fc2162905fe85c84164208a10f348c362e7bb16290ac985a8c103a0832beeec752416621cd10b148299414aa17b90f9c5177668020a54bceec7b04157159dd8a9d875ec3eb21f44b8eec52cc155551dd860082d142e8a0ae52f6ec7c843eb16edd85618244a9dbb0865057887212adbb1e491a218ca028dbb171d0b71873f415fa0842a56ec300429c220caa96ec206c3c360b1b060d8246c2e361dc70a5385d1c660164dd8fb685db491b978dd857187ffc29a60902a46ec552415c61cf304758a2e281bb15490518830c4112209a90f645dd76128e1d47060d8246c3df616db35aec8bc414a94b5d8f9382a9c1836171b05ad8276cbabb22f105245b576a21a595d22ae82cb43a5a16f6a2aec54fc2e5a0976acaec30043a92171d0b71858742cc6173328ce8206c14361e1b0a8d82c6c1836161b048d8746c2e36169b0aed87a1c108e1dc706138249c3ab61dbb0bc38591c3b4e16db0e5d8529c2d0e174718408e914bd2a0a433e5282e54112a16950b128309473fe17e10ff085b0413820ac10f18825e43cf20abd0e5e830e42ec60bfd1f668788c2b26706504e482aa4183a0a8904c682f32a33b516d0f1f85e7c3a1e0c3f060f8205c17ae1fdf04bb85da42a5a162d05ef85f7c18021cd905e2929b4a13a09af0b128a9cc56b20927060d822ec2b761f273e528250413824538a84ed6db4dbda1779238e5fc76184a521d15398ad6413f20927060d87eea8e3b0801060082b8c2dc672ed048c9b07429660873048582e2c8ada1e990e6782ff4ebda159304d18234c2bca51ad04a085504ac3a1da50489873ac3d6616b31a3787a02ac3b0801381482be4a43a176f05cc85a14476e1e80a90ec30943a8a2a7315ac97076a40a1d7ab60ec2c7415c616e30ac5823ac458a7bed05598542c16961dd90bae97fb4122608d3211a57fb62eda1da5062985c542bd66ea90f5987e2af7db0ae30b71827ac399e0bfd0ac98234c1226176d0ed292812dbdb15dd0e679d7b62e3a16e305fe875742b2609470aa38751c54e615e5060d8586c12360c250b4d8771c3a761dbb0e5d8290cf94a08d90ff0878c412f172ed858e8217415561eab0a5987acc10e6172b0f75873ac458a4111057185b8c2c2a1ccf05fe8564c11a615e50b518244c2eda1d1d06298f294298615a7290285d8ab6db1f2704538529c1836161b048d85a6c124e1dbb0ea38ad64112a36cf0ee887f828adb1fff048582eac2db215d9048c85ef2a2db0b2d0616878b43aee0c6705bb856dc18ee1cf70fbb859dc2f2e15772036929b616060c832bca909b2c4db64610600509b6180216e318408564c128e1d530f298306c3d0e706d04a087c8416424254b836c30042d8209c104a6501b61802171d0b719d2b42b761dbb0bdd8306c2c361d1b0f438249c2a8e08a705d38b564298a08950b12830943f6e08770eae8268c2ec61e5328d6825042a825a2d20d6546b6180208a132d8506b61802171d0b71855042d8209c110ac8564c11a616a3041985d8c2bda14c30eae85774ee1a0b150b0a9893429666b4cba56c30042dc6630d32968d96454e62b5905218ec34124e15270e93878c42a620c1b0b0d8246c117614870f938569c130e0c470afd9f294128216c104e0885642b2615e5052a879e4d5aa0c38b296c3004298a0b95044a85a54124a162506128db3c3f6e087704a0855042d8209c10560968b4859a54c13c16568b610020b1d0e8a882e439e616f30a5987acc121616b30f559d4d43d02085d05cc934d2f05b1549058e90b343e4e08a7060d8586c2bb61dc70493874ec14861e3104bc87a6411b215dd04d185d8c29867acd042e82aac3d5614b30f5985cac3dd616f30e7588b14a39a1d1d0bf682fb43d9215a53b66547362a921d4904b687db415521ec90b54858a2ed9b) (ReplayFast.packedGroup 6 0xbe4bce9c251c3a8e1747060d8246c2e36085b0b6d82c6c95ba6022b769c56ec3cf14ed3b26985b8aeda71d99042e55b4e3d821c84b369c2d643e8946d38400822cc39161e810acc856e2e5a70a390b1482aec3a361edabe69c5ff42b224fbd06215334e18ca5dbcba69c76c42a5154d38ffe976f2c9a71d3304998564af1a70a550f82825142bf148d38b8e87574f67a157cb069c752439b61fbb0ebd858a413f267bcbba9c7acc3d566892b3a9c5e44b4fa72610eb882f52d6a71d3b05bd99cf42a8953538eb2826642e2a26ab0aec8752ce3ba6892baa9c7594133226ab0aec5154e16da1528bca9c2d948df959538a72876a2d2a75afd04895254e298a17c520a987adac2a772050a715054e158a09c50fab82d5c9ca70c010ea4876b4104614f112c28738c124e15270b938306c2c36171b0e6d8521c3cf609870a6d88bc4149215090f8482c242c52088d04a08219456de1e4ca029ca9ccff272b59048d8749adf27228528de53e4e39c6164d0a938586c130d47938f1e82172f727759304488be02d727152531c952e4e2f8e091b0e9398e4e3d5a2b58a1c9c7594e3f97d938aa4828c41862171126115d64e11221f6d05ba5964e2a920ae3059285c943e4a08a504f38535c15ae0c0f05f78747c2e3e1f1f0b4f87a7c3e921de30ff185ed4ba256a938acc8794418623ef70f5c58a4ea3fa53c305219648c6d896c9385d69444a992715ad1592876d2a92743a104035924e16362a012be15e24e11f2174eac49cfecc16396893b49182c7291276b43058e5c24e163a1e330b9685c5418ee1d4b05a585d2c144a08250a5982acc3d661caf04b7822cc1556178b0e859c0a448ea7142ae89c7744efc614c5056285f14178a09c504b78767c18ee1caf0b999f04aa2272b2527615844e3a921da30f8487ab429c609270e9385c9c1836091b0b8d8736c2bf614db11788292414aa0b71283e5f04e3f9a5fe3060f830b43c5a091f0b0f8768c3e1214f10a718249c2e4e0c1b0b8d8736c29b65d5caff1d3f8cc446091ea7f1c768cc64577e3b6918247c3f9a65e30b9985e5468021d9f0a53824b42e5a1d2d048d8587c18ee0c1f0f0d8ac94741565e38b0e95b8c183e1e2d0e9682cb42e9e161f0ecf831dc11f2152515399548cdd6a2b58ab71c2004163a1fff3fd187c74dec60a01157f821cc18e60a730b39852cc15661eb30ad987f2c18d60a0b0bc58742c3e9670290b8a94544123a15210b1097d8e2b327f00b7b1c2004163a55630439831cc2ce614b30559856cc116617cb0fa587a042e2a1f113e9182b542a3a0b5d0bba5558e10020a31061885d3c3e2208f90f40822cc396614b305598302c12160b8b0ea5875cc3c160c4b0ab59c0a42e2a1caf28a8878cc3d321d9f04518589416a2171d061782164188a0c090a968587c54e61d5d15ac8268c146a1d03127f8249aff470801058e85c74f14641a3051887c443d0208b30ed9852cc17660c0b04858752c13561715042e878cc2bba332f0ecf82c64e686096f06128768c29c60927060d8251c3ab941a3840082c743ffe08730639829cc2ce614b3055987acc2b6608b3055585f2c10d61d0b0fa587a0410ba17150f888ccbc2a3a15fd0a6085dd2f1470b1d157f821cc14e616730a5987acc2b661fcb05558742c3e96085d0b8a87e64123a15d90bee8777412a2160cb991c587c4b0a5222b191c538cbdca22aebe91c54643e2232eeb691c5534e2460c2d060f5548ea78651fd05218cc04b2472a0f1e7b5a48e177a15bd042e5c48efc4616730ad987d2cb4457e238400828c418621f1104a887a04116614b30ea59688e2e2a0c330f199888c3b3d5223b611831dac4471fcd1b21858b4dc860c76b611cac945cf54c238ea887b22e84715990f405508e11720ab9051c82c443a060979052885f42e04716290ef28564ac0470c010ea4922f4758a1f310b98953f42c5157c3840d8786c1836091b0ee38529c6d894bc39b3c967f43fb153c3ab6185b8ac7874dbd0f4050f0e131e084f13559e542db87171d040d82c6c1836171b0ee38249c2e8e27a105215270e18021fc10fb882c12c3870c011b3c87f643e3209a104a053b0e2dc65cc32b61c251c3a8e0c1b048d8771c124e14a73961c290c2c861ce30a718794c6cc15cc38b8e9630c3a4e0b27048d8746c2f8e1607133c5630e29c637a128618b39c148550c38b8e9ed0c2b6940c38b8e85b8c39c65b430a7153d0e2e3a08070493856d429c67b438a5e87572b6871fc318ac5ad0e17ba1fdd04225cd0e163a08b30e59876cc29660ab305d98242c17160c4b04d59c0a410ba17990aec82f74108971438400857643bb20b993f21c78643d015e438a598722adc8715252721dee0c5cf57643860082cec100e17d90eda856d4134221c4a521c206c16360c1b0b8d85d1c71f17c43840d8251c6f423f2532c15d10e3b8e6e613ec15910e2dc6161d28fe8290c2c863cf704938549c1836161b04a387c9c130e0c471b628dbdc2c9a1d5304f65ee0e788a2b24adc1c771c1836081b1b929f60aa7070b0305fe90e0eaf2a1592bec1c771c2f8e0c1b048d9d60e128e0a0732c1ca714180145838ea485b8c148616431bd08249c2a4e1d2705938306c2c36091b0e8d8736c3f761d7b057d87fec290e0b8705238271c3e4e095b049d879ec130e16c7051d857ec2c0e650324818b5146e4a2b251ca28dbdc660230810b149bc0cbe07151304015bc0e1802171d0b71858742b260a1d0b818754c2e7a08bd0f9e9c1b412821c990b9093b742f9a09f9044685d14f3f965038b8e856d44ff23fc50f9e874d29207171d0f6a939f2a2071d490b8e85b8c788a51fd05218590c79ee09270a938749c164e0c1b0b0d8246c3a361cdb0fdd82bec290e0b8704a38271c3e4e095b049d879ec130e15fb0b03858a4660230811b7b8564c2e060b530ea985cf4117a1f3d1cfb85ad42b6a09d527148ac9439325dfd052a946f42f5275fcaefec75242dca1e693afec57e42f9a170504469e7f654ee164cacfec30042e3a1f1911a25c7f61332))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4deb052a917ac18ca31aea6f5c75243e2a6ed0aaf5cadbc2de2094ca2f5c75242dc60a55043283194e7b971eb8600852242f9a59dd05508dd62bdd7161d0ee8955aa9dd730810b8e85b8c3f061dfd0eae8564c134615e504199e2f469ce081d0b685f3ae2aca1fa5052a5b3ae10020b1d3a75c25542aaa1d5519ac513ae10467ae10a789394c3e2a296eb875c22cc3b6614b305d98242c135668930aec53dae3d5671b2bbb5c206c4b0a0c1b11c8874faf6d71e7d28b585874bcd6157726e58961454e62b590e938246c3e0e716b2ab5c5ed43a19656b8b8e8dffc2fb1796b84008552411661cf331e15c5aee0d6432aa8b5c74fc3aee2585273a8b9eabcd76a6b0ea385d1c1236171b0b6d82c6c45e24e7518e55a9ae761a22f131358ac341035626ba73a8e354c7257c6ba73a88bc474f56c6b84008552410220c110508878442d920be70b8b981ac102d706b84869e74cc065606b8f168285c3f9a171d379587ef43aba09470aa38751c2e8e0c1b0b0d8246c2e3617070ee385e1c294e0b1b0bda85de4d95665aaaad5d59d44d0965ab8b0e82cb4185a0c670f0b89a14acea1d0d0418821cc18e614b305598722c3f9617cb2a558310c15c616e30f7e82dd42eda091304698564c17fa1d66ae55c768c3ec56cab8475852cc10e61fd0aa55c2b8c2dc60c030606828342faa0bed04898764c2b260b0317bb87c245cdd6f2ba6e5896142f6a672aab95c5ff43f05672b85968319c5cf656750b0e87434185a1f0720298785a86574add27158e744799a54730fc15d4aefc560ae2aa95c552415c61d93048982fb43a3a096d0fb687d4c3d9209a5223c5f8ae3b26166526e05b8aef066176ea715c30042dc6682b21e58306c128e29eb0a9382c9c2c361d1b049d8261c2d8e173b0fec92f0c100616990be18754c17821fc104a65a0ae2dc6161d1dbb82ff429c629eb04a38751c1836091b059d87bec2e0e16db0a5387f642b260b390ee982954917a1d0ca1e5c249cf4e617c30e715b72e3d126c22a6e5db70c3ba21cd932e5c30043a9216e30fb485de4d6e66d0b312585eb414da1e6d0e8b878dc151e1d1f04af859fc16fe70cb041f82cb4185a177704df98fcc148653f3060d87a1c124e1ce3041185ebc138a56f304a0823c413820a4cb865c2cd4564a177705e291d2c1836774b31f999d2aee970a4329f999d2e2c5a09bea3a5c771c124e164305218738c29c61efd06018208c2f5e41110400821cc18e60a730a5982acc3d6608b30e798582c3e161c8b047585ecc2f961d0b059585eac107222c50b16826fc3b461cef21c99f5a478be0a0127dc5892eb8961cd72a918795ab8971d490b7190a2c166a5b8b0e5285a943d4a0bc92539830b461ea151f31f98590c148625470fa785ff48f1636e714a38ab9a8f170c01056095cf2b717552329e1947f42c860a430f7e8300c3d9e3081213987bdc3ace65930ae785f3cf317154f1b0d8f03c16a222c50439831cc7aca14b30559822cc17e61f0b0e4587f2c12d60beb14c585f2c10722d4b2369873542ee9428ba6458ac94143e55230e675322e8116552329e198a4ca3fa164305218de842a4e161b0b639cc2cc4e5408b8ea4820a4143e6b0b060d8251c8b061fc70e8d858ec3bf63944b585c30ec3df63944b985c75242dc6473304e497c0ca2055d0b8b1a82502da17700b2c85905ccdce61e892a9193b0c98e5590b859a9842c39ae5a732885c7a245cf5610bab0587b9ca3fa0a431e7b8e7b4ec170b2d06335582ecb260b2d3505829dcaa460bb6b505c75242dc62e7b0e5282a942d4a1ea5050787fbc163e089f04cf82f2410520b130a498fd2c61ea29b6b805c5b8c2f5a09930e8b878dc151e1d1f04af859fc16fe08933579820fc185a09bf31f99f7cc148553f3a6f985c72c7e71dc73cd985f1afbe7171d3cf98306c9be70b8704a3875742e7a1f3d1b7a5e7ce124e1ce3041185ebc138a411130f9c21cc14e614b30f59822cc15561d0b38d955bce184225cf1657829cc46367534b579c30042e3a744305219f10c18360807049393d0c3b6a15b50e718538c2a8e0b4704ea87cf41046161b0e8d8250416f615c70f13829ec13421ea10b1a85c0c14c609f9057285512d6e70c010ed0879842cc24173041f85ddce8860a433e218306c16b608070493876d42b6a1ce304ea8213412821ea12ed0505cedce64ec3173d825dadce71d490b7182a942d4a08290a499c1caf4e70ac70401569ce17ae0b2d0bcb529cec4e60a1f0596829dac4e755232639509ce10020b1d04aa8555446a14c7385db82cb4399d54738b8e8de843aba0b27045e8746c2e7617d8b839c30042e3a0a1f26d99160c148609470aa38306c2c360807049382dec3c4e1db50ada8538c13aa1f3d04a0858d413421ea12ad9536cea3fa7d83050f556ce2a8a0a62b2d9c216c14b679b3860d8246c128e1d2715ac5c6ce10020b1d34499d4d43bb24cfd0aec5bace3c7e0b2d0e7b5dace49f216e2ab59c75242dc60a6d0f3685ebc10464f92a559c75242dc61ca50b5282abc10463f74ae59c5c742dc60b430461859bca1661ce33b9987e942a4e1c990b0d824eaa167171d0b7182d0c2cde517d1bba8738a9e6737750b825dcce10461ce31bba822128e6753c31e669160ab667152536495acce10020bb10bd887a042b325150a199c2a242b997d338b8d87deaba6716e90ad6968cc3e6175338f0d98e54a5b96533926a9960a8a670c010ad6968cc3e6217310f489b8cc154214a10a68913042b696e3386008752412826233296e87ea42f2a33aead19c216c14b60c1b048d8206ceb05623386008bb243a917c338eec857642a327422a619c7e84e0f97433858e82b8c155608eb3ee95e0ce18021d4505a285a843eb170338bb882aa2a06772050ae6580ceaf864add33e98306c10b61dc73011953046d8967d38e6d87c9cc04677bd1b625af4e3d821c98a5e9c2b0c87a573d38efe9334aa7a70c650fe187c1287a716c33ee9c244c2a46085cb6e9c7f042d314dd3957b8a6baeba71d490b7187f4c3cd2) (ReplayFast.packedGroup 6 0x4aa78eb29389ae54f1da30f8493c9c124e15270e9385c9c455e0c1b0b0d8246c2e36081b0e6d87eec3af6148704c3857ec29b622f105a29481c13f14f278b8e8538c3f7a1d5d0aa389a142c361d3b05bd99cf43e8953278b8e85594392a4e270a7785b943b461f0934939ed1c29c614a70fde98af2d24f1d49049385c9c1836171b0e6d8536c2c52177105245389e133215d938758242c3a16170b0a5987acc176615730f858722c1096096b05398772c10020b1d0518830c43ca21e81060485d042c8a08390b9a8228c107a71fcbfe3c5c74f6d65f3b0f5e87ef43aba09470aa38751c168e1747060d8586c12361d1b0b8d8566c16b615db0f1d85aec2cf61efb0b8387a1c158e1dc706138249c2d4e1fdb0e9d876ec16f616fb0bc38769c2db61cbb0a53829ec2d0e0b1b203d9141c3aee15b70b3b85de4908e4047051c85edcb28e15653da3821dc133215d9048589aac2966158b042599d1c3f6e16f904118211412461f62b3a3c76942b4a5346bda3c5b8c3dca1da30ac985f0c3ec553478aa482b8c10ee54870485852cc39e608eb0f648244c2d5208d305f25651eb48e09f90fdb9851c828e0876b0a3c768cf06541478aa487594133254873afd8242c2b4a14b30e79903f452155a478ea485b8c10461f630b518768c2b2615f939e983194a7a61705052a874a42de248bd04288efcc39314847bfa882b1410465cab043b5011e18021d490b719e61c104653eb0fb1826542d461da30ac9857e4a7a617050e9498e1e2de216190b14825043bb232ef0b5483084121614b33cb55e61e15c616e304fc87edc176e701b0e4a82654ae0e08772a438242c3a1614b30f59823ac115622c53a4389aac3b4a15a504899237411a61d1d0ac9825b4481d748785b29421aa90f0b1d38a185764ea6a58878ed985e64176609ab042e5421e12161d0b0a5987acc14e60c31051882544f2d557078400830043b461d4505a287a6412b215f10aec9c3ac1282090b0aa0852cc3d021fb30fea825443a414507917889a14ab56797b051c9a7ec134a1f152903827e42ef25a0739038223c2bee43c32edd875943fed5a0784e29ddecbb761daeb903d801cc80d520786008208c29e27ae10524822342e421e4d04e082502c80f09f904678753c2a9e75fb0eb285b3cbb760b4eb003c75242dc61fa50b328299413f215930b1498fec14be152f0ed79d7ec3aca08ef0a849ad4ac7f716a3040e874243ec60a490bc687732ebf7080111db89aac3bb215d90f0c9d08ad3f70a5525bd90dec2ef2637b0f7b8233c3a9216e30b0e9d3ec2c5217710524902ec3e120aed0e7682f94100617d30e868310af9f70b4f1e078828c13323236ba7dc30043a9216e30ef2874243cd20a690ac9829243b2617c3047882504114230d90f7e99deaeef70ac504e2852bacef7154f05718d86cf3161e03048952dee104614f13c6987d8ac6f716cf21bdc30048f160941054c85c8411720a490bfe85dc455cd797b8ea485b8cdcf60a550af2827942b2616290576979ee2ee240bab73dc30043a9216e30f8a94984128216c104e082924a8f6088d0f268293416c60953157b8564c2c520b03239e551ee3a9216e3380d874243e120c390b14823643cca607bb77e8564a80f715770e9f87c3445e221af0bbc9b6ec134a1f15392d827e42b5e09c531dd99fac159d63bb8497976eceaa61f6eaeddc7c24d6a56dbb860085b8c14aa5abb275d825042d821ec10524874243e120be50afc8544c2d460b050f1187d8a9d770c010b84822842b9a0bcd0ed19d74ab5771d490b718579413ca0ae50ac9858a42bf2711b060087524159e6ebd325ddc2ec149240bb0b90852a4f3ba0940b85dc75243ae21f291567502ee18024e61055457cee2c3a513b04a38751c2e8e53c3060d8246c2e360b5b0b838249c2db614a7058d994ec2aee1d3f1178886bcacea556ab29dca9cc73a23cf70ebb956ac2d9e17fd2ada544eeeed65cdb0e9f8223c3aee0a5f26e589814799a2e7b2b3a85de4847622f10fc485e2439b64b5d1702508eeb3b609a5221d8b5643a4e091b0f8385874aad5443b8f938229c294e0aa7120d8306c2c36091b0b8d823bc3d0e08470493876ec3c4e0a8704ed82b1439c614e31bd088484111a08230fc18298c3b5e15dd258685b3c458a17fd29a9997d42a5d59db8b0e93b6c3e4e0c1b0b838249c6f421f830b6785ff43a194edb8b0e8b564124e15270e938306c2c36091b0e6d8776c3d4e15fb0f839f36ee3361d0cae6dcec34dc3622f125c99e26c89362b5904938549c3a4e17271c6a8306c2c36091b0b8d959d4d9d608bb0fdd8241c290e0b8704e38569c3b361ddb049d87aec3cf61cfb05838261c3d4e15fb0f838536c14720bb52a2d913ac2e1e1f0d049785de416a20c310439829cc29661eb305558742cd126725b308987dbc158a09990aec5c96e3a9216e30f8a8219418ca45eb0b148564c3a123938aa2dc75242e3a16e30b0e9f26c9b961d0d2d4d9c66c3e2a7d9b0fc18dbdc675615930b81853b43cca09a30f9e9c1b42c521f910e84827d4179a0b8d05245f66e2e3a16e33b5982d4c29ea1f750bb88564c3aba0a490526873345849719b8ea485b8c14aa469b0ac985f4c3bca1f830b14853d415ea7032a34dc53b42f867afcad4dc5ff4a53608b923c582a62a53716e30b328ceac2b257c9b8b87824bc2b5e177905a882714c3e60c30a24dcac343e4d789b8b8e9c26c3e4e0c1b1ec85c26e3a92161d15ac8249c2a4e1d271c6a8306c2c36091b2b3a85e6c117615bb04838569c3bb617fb058387a9c2bf61f07288d82b3c660267eb0e8687c5413ca17fd0b149a9f4cea5711b85b894f4aa237161d26e59c06c3a1a0c3927755b86e2aee4dcb15ac8749c12361f072f755e86e3a921de50f729d54294370c010ea485b8c3e2a781b0ac9877942c521e911ade826048f1615d10e985e06e17fa3bf3045c82a441531701b8ea485b8ccfd61f150af2827942b2616290be182ff478a967eb8ea485b8c14aa0a650b32858a4d3f21592a9f5c5b8c1046)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e30e67829942cca16290ac982074584a1d5cbda7c7684a2166b4f8b30825da969f794f245e85c742dc6161d0e6787574ca9e15930a819553eae561d0cb2a7c5874e7a61d0cbca7c29543f4a1cceb4a7c55243a921e2f3ec7875943eca15dd04d185dbcfe3a0b450f4c852248ada16290a59878a46aed4a4f8f5e879f43f7a46e705e28251c2a8e1d4705a38306c2c36091b0e8d8566c3c7616bb0b3d87bec124e16a70e9d82dec3b4e16db0e5d8529c14f6738f04d798e3c971e1d793dcb52e3eebf67b96b9c7d4fac14725a46b1c7c27e4b72e7d8f8f179851caaed6d8f8b7187a24ad6e17df041682f7c9a1e1ebd0f3e87ef48dce09470aa38751c168e17471342877442ef20c1b0b0d8246c3a36171b05ad8576c3c7616bb0b3d853ec3df61e87049385a9c3a761dbb05bd8769c2db61cbb0a53829ec2d0e0b1b117882234f2f61e2f051c99cf4fa1e775d290382694135e09f904e29d7ece6ee1d650b329e4f42edd7d0f8f8a92dec86f61ccea687c58745cf6258526e5970dcacea17793efb97fdc392a4a0f04938549c3a4e0c1b0b0d8246c39b61f270eed87a9c2bf61f070be39f36a941f16e30e718538c104617c30ee98564c3e4e1ca705538306c3a36171b05ad878ec2d761dc7055d8276c399e437b2aeb828e2bfef775d35fb8b5643e4e0aa7060d85c6c3df609db35ae5afde124e1d27060d8246c39b615fb35ae5f7de134a09950f8a971dc799a47770e6785b8c2c3a1fa50b32826bc138a6af704938749c1836091b0f9387c1c2b261d0d0bfe87e0c16066cf70f175abde5ab237a11f218229c3f06176f0b0d876ece36d6cf78b7185874124e1d27060d8246c2a761fbb0ebd87c9c3e0e09f90ac98743416a217fd061887e0c6f6e150304e99b8aa8eef161d28bb8749c12361f072ab55cdde18020c3932bb82504c4da1f210b90878bc2a8a55778eb285dbacaef0c010b60827043c9a0a4d0be18abdc12c951778b8e8b56429c637a11f218229c394e1f830bb78586c3a361d5d0f7e875943b760abb0e5e878bcdaba57a1053c571de180216e304a38551c3a8e0b471ce88306c2c36091b0e8d87bf419060b5305ad853ec3df61e870493876ec2db61cbb0a5385a1c2b2614e32903822343d4609af0bb79ddece36e1d650f179b574a4c217fd0a7a87dd4128276b30e7882932e36f26ab11db8dedc18621ccf052891b5c2a721e790f1755ade2dc6154d39cb97d5cd46e6d3704d2826543e2a64b704a39279418360c2704938738c2aa61e22b25bcec3456b209270e938306c12361fbb0ebd8521c170e1f270ad3857ecd7ce1f0d392d85dbc135e777b0bbc91e5c4d5623b71bdb830c4399e46d733f5878bada6f7537229b9a0daea6f1c9511789dd7476194537a49b9dd7414aa7f930afd524def86e49e51d868ad64124e1527060d8586c10361fbb057d8521c170e1e7b0f869995ad46f0b5b0a6d8306c2e3609470b938ad62f86f5837341b570de9cea081b0f0d82c6c1836091b0b8d8771cc32958378e6c980dad06f38d50f2485c244bb22b58b01bdab5c97263b0d3b6b8733c1802171d2aeb87574134614e304938306c103608bb057d8521c170e0a390f869e15adbaf0c010f6082b04157155d78ea485ae413ca162938eb87bf42ffa6d5cb8ebc30043a921f83175c87ee43972478b0f949d982edaf1ebb0b0d8549c56b146d78400826643ca26710b56bc251c2a8e1d4705a385d1c1836161b048d8746c2e3615db0f1d85aec124e16fb0bc385b6c39761687058d8538c3e1a09a33a2b57d5e3d7a1e7d0fde91b9c128e15470ea382d1c2e8e0c1b0b0d8246c3a36171b05ad8576c3c7616bb0b3d87bec16f616fb0bc38769c2db61cbb0a53829ec2d0e0b1b117887c34435e1779202b87c54e8ae6657860087524c4ae09410b9093aec149209e51a405895e180216c10f6082924160a1f090afc5d15e399e0c01342b828e4f0af4ebb23c582502d0af0c010ea482794dd7a64bb0b145015eeeba09a535f39c96ceef6176f04d79ae5c8f2f1d653dcbc78bcb72f67eb0e675ae5e4d5623b738a15ce5e291a50e70f96874ac165614b30f59829cc3ba217790518830c4face1e2f0f2885544f2d571978a78821948d2e46e704a38751c1836091b05ad87bec2db67ae0a34bc752454e626051d8688ce414917297bbae91b9c56b23b0d0e9388bc4df416c978600875243c5a0b2d061690b9c122215110e888259c2fce0b170ac087e042c2e0a67048b9c79c39b2461723738251c2a8e0b47060d8586c3a36169b05ad878ec2d76167b0f7d8249c3a761dbb05bd829ecec2e77e704ca85ba417c2206b0411853c43e0a4da10afc5b85e3b461f0905a25d85e3e2a1c9525bd881aa8c2f2a7315ac8b9ec4c0a09270a938749c164e0c1b0b0d8246c3a36153b0add87eec3af6093b0f5d857ec13360be10b749df9c3e2a206b0a788c3d414921e450afc5df9e14aa09a535f382b9c158a43e71fd55af9e3b461f0905a2829243a0a09f8a1f3c7594a6a60999135588b142bb277530e755979e10e616730a59856cc11d61f4b16555c79e3af21f6705b3988048dce2b5904939eb9c183615e505819bb4a8dcf2b850b8e5eb9e2dc609270a938306c2c361f270f5d89fca85cf154905719ff1c3f5a086d0e478797c119215e30bf182ddc167e1ebf0bbc97d9aa1cf1e7d153989614761a7c6aafb3c73643ba27d673fd382714158a0baf0a778208c3b461f09395387d8c392a16e534935f59e2e3a52670fde87574128e15470ea382d1c2e8e2685060d8586c12361d1b0b8d82d6c2bb61efb0f4385a9c3a761dbb0ed385b6c397614a70b4382c6c45e2797aa933ca9cc56b24b931d868249c2a4e1d2711788306c2c36091b0bcd822ec2b761f270ad387a9c2bf61f07288d5fe9e10021d2f3d5387af4177a689315398ad64155609ab13028ec34124e15270e93852cc176622f1060d8586c1236087305c585cac2cd61db30fdd879ec2bf60a310618874743b8644eb0f2887854175e1e810f0c875042a097aa7a9939ca9c29de) (ReplayFast.packedGroup 6 0xb1d0b10854842b321f99042e85b743ac678dd0b067c8062cc6152536c77480610021fff05a085464d381c2018f44915742cc6cc010bb7830942c5aac01b5af85f7b9803f4010b1685f7be80308010aa482b8c2dc6154d326f822542d2a162504d79a1fce6fe1e150ad287694399e51ff0a59822cc39e608eb05f5923743d92091305f88234c2b260bfd31ff822ac3d6608f30e85856243f62080513a387a02c7ff1d1d04b687f342a5a0bdf0be187d4c3d4e161b05e38549c3f06176306018248c15a551ff840082c742ee6090b05c585cac9dbe52ff0ac485fc417e225770f40878642db277393abe54bfe10020ae30b71821c43f62080505fc82f7c2db214ad05cc87a04396616b312bb82acc3d6609890625873ac188a091304918234c3fda15930e8e85f0c17fa096d38af85d8ae6ff080135cb89aac476e5e7f0a5985dcc17161d4b263f85c543f6222c50f40853ac17320ab30b6c915b4189617f92449579fe1002084b047588b142e2a0b4b0ba582acc3d66178b0479931fc3f6209890f4082e642db217f90fc2531fe100215890bf887a043c3216d904c282812d0ff15490bf2830542eca0b650eb2878bcf47e57bf0f6487f34c37d57bf840082c7439e60af30b79852cc15661eb30bb98242c17160c4b0b598762c9dbe6ea925be9d5f43fba0bdd0f0c87a042fe215890bfc82912c37f08010ea485b8c3c5217b10b14932fcee7e09470aa38306c2c3609270ed39a7e48fbe159304758764c296625773f9f532fe10020ae30b718771c183615a734fc8564c3b26091312bb823ac29667f3f8bb9827ccde7f1589361e96cf2ee7f0b1d0b8e82b8c2dc64e3f0a5982aac11d609130ec9823b42b2616a30581820743f0608330f7e8569c183609270bb18530c3aba0c530aee857ac10ba1eb3048c87e2c2a094e3f8b8e85dcc2b120b852786915b2f47f08010aa48736c15b616db060d8586c12361dc704938769c3a8e65df0f6485ec42a5a0bdf0a5691f7c11d61ceb0a5987acc2ee60b8b0ea585acc3b1615893f7c85fc4fc8547df857185b8c12261d9304768564c2d460b030bb187e0c794a14c30f7e874747c362424b2efc5c7439e616f30a5987acc12160b8b0ec593b7cdd524f0d25be57b7e2b4a1da53d6f53b7e163a1dd90aec9c50c12325886bd6fc2b8c2dc6090b0e85852cc3d6608eb246e822ac12261d1d0469825b4701e1592b26fc5b8cd6be091505e282714158a696f04bb826bc2ede1f150f568768c3dca61130ac991b9c3f860947290287d8ad6bf177934b7855943e2a1c95328f91b9ceabe3b0d0f569d9baeabf615f0afd8246c3a4e4e6f15ac5657e295a0aed15ac9c57e3ea67dc10a935857e2e3a1d5d0aee9f47cea3e0b1d0a9682f7c295a258532d99db5c56b209270a938749c1836161b048d85e6c11761fbb0fa38569c12761e7b04c387a9c3e0e749f3ccf92df411ba771f0f17828e4ef3e719f0b6c5de7e18021d490b7187a641332176f0f7285b942b2616290be182bb43ea60c8319c8824d4128215d13836872443a61799fbb8f878bc14724a9f38cfc242c3a1626ab0a5987acc3c2a08eb04558733c2dc64a1b04119e86c2b260bfd3a9552a7e2dc61dd90aec8586413321ccf0bb7822e43dca6240ba4fc2004163a771f0f17921f410e60a730a5987acc11660aab0e8582174f8660b1d046e95c7aee3f701b0e6755c7e2dc6161d243e829cc3d661d0b0b6c874341332469b38be85dbafa3f751f0a9682f7c295a4dcaba8fc25dc3d5a56b6b28fc251c2a8e1d4705a385d1c1836161b048d8746c2e36169b042d8796c16b615db0f1d85aec2cf61efb05fd87a1c124e16a70fed874ec3b7617870ed385b6c39760a7b0b4382c6c93de75ef0f5e87ef487de09773337852b4f68e176f0e679c06c3c5e09990aec8242c3a1614b30f598a42c14e61e510aa89e5ac146143ef8f569eebcbeae797b051c9f43aebdf6dbd05ef854b412ee1ead3dd792794d5ad49efb997825dc83de6dbd3337507be3d7a1ccf2c77999bc295a701b3da3878bc2ede09990aec8242c29661f0b0e458a42c107209b905288300c1662173132de9f34ca87a17392c9e563be3a9216e30ac1854b417be14ad380d9ed1c3c5e0a390bb782664397208b90aec87a441522090b0e8589aac2c520a990a5987acc3c2a1de50411873cc11d6174b0455954ac2b25596f95398ad62d2df466f0e6d85b6c1836091b04938751c8dce3b0d2737d8e4cecdf14ad04bb999be2a5a0bdea337d8cbc3d7a1fbd23738251c2a8e1d4705a385d1c1836161b048d8746c2e36159b05ad878ec2d76167b0f7d8249c2d4e1d3b05bd872ec14f60b1b0fb496ebc3b4247af11789ad3a8f5f6b4f3dd7c7ab4435d5bafa39782f7c295a79af04bb956ac45e2775d35f39c65cface09a50afc826bceef640aebcd7c2f14e35e0a5504d29293ae35f0c010ea485b8c132a52af2d238208c18721f630b518768c2b2615f905fe94f4c2e0a4dd331c354abe135e09f92f9790444163a08730639829cccbce14b3055987acc2b160aab0bc58742c2bb26ea92d97502be3c5e7d8f3afd57cbe3c2a1da52797cf17c65de091920a08b2ba8e5f148d259791f3ab65f4a3d042e5acbe3b461f44a597c7ab4bead732f8f56959d4435d632fbde782f7c3ed25e2f229787684d69e1ead11578f5ba8a5f7e2f0a96825dc3d5a22f131c99a8dcd7ee09a5325b5f8be3f9a49e4af17c7f342dc6722f04a38306c3df60c2704938738c3c4615532be75c8be56b209270e938306c12361ffb0a4382e1c2b4e15fb0f86875242dc657cf0e67829942cca16290ac985a8c103a1dcd04e68b09411121534abe7c2954ea6e47cf8a96825daf79f148d0a568d96454e62b5926e58249c2a4e1d27060d8586c1236153b045d87eec3af615a70f53857ec3e0e4b4f04d7827e4138a1f693da79833c14aa48bd2d678c204399e161d2aa756b3e2a921d490571878bc1472694f0e67921f410e665e70a59856943b4a1cf3047587b24122616a90469858a416527ae6b067c75242e3a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15a53bb0665867c4a0a310f889161392c315490eb289c04133217150ad29d6f465fda1618528879e382c31ced2f3d60586163a1dd90aec82464eda59e61860085c7584c21fd90bec8b01534c20c1b040d854eccad6341b04a0853643f820abd04da6698616b61e8704238252445e21ce9047485b6cc466091b05438fbd384c30b3b0b9d8306c3a361cdb046d88bc41291ac61af72a5f0398c315257910631863f9a3b551477883bc5ede4a495290852352342b1a17430855e410aaa1a0f430c5ed44aaa753378d0830cc152a15950bca8d0043e4e08a70a538306c2c36091b059d85aec100e1dbb0ea38f8a4acfa1da11b92925443ed217796890aae842e5a17970fbb873dc6fbdaba18f5b85bdc2dfe0bff27729044478be08730639829cc29660ab30f59822cc39e60bf30f858722c3f960aab04b5823ac17d615f3050585f2c3a1608394990822bdda426dd71622858d4479d89a1d25085b8be343177950d06c686173e172d053b646862eee172d0fbf6868692a217b5669082e7c3efe1eb70b7b85bfc17fe1d9f0bb4ab4842dc6166104179d4cc9dca41110439831cc14e614b3055987acc11661cf305f987c2c39161fcb0555825ac11d60beb0bd9857cc141617cb0e85820e4458a3c5f4990822bd894274430b2194e0c1485a4a1858190e0b8943ed210b218771c178e17c7060d8586c12361cdb0add87eec128e1f270f5d879ec140edb213068bbc84b2c1bf21b6449a0153e4317b10a947bc8610020c01058e85c7411aa09d50eae825042bba0c21042e87a042a321fb10e6076c86180216e30fd29b75c1282163511e7822542bcaffc0c990c552416a223a316a58be2c2fda17e50f649accc2a51ed218f7e993535a4308f912aa734863c66172d0bcb87ddc39ee0c770fb48df7b4a431f970b96826db0a43169b4f108266b724349e515ac8208de841e9218bdb87cb416a2a22105957c48614ce152d0b0b744862dce6592c890c7ddc2c5a15bed090c206c16363c45060d85c6c4972e620cf10c306c3a36094716aa73886105a16bec710c306d74420947130275886100e218f1bb2798870c4215770b16874fb0c43152d0416875db74430a370416820db344308f90ae77a8862b5a25e4d510c58843d01ca21a6498ac94a141f221ad9982eb4db85d22184a89ed8324431ed104b478886fb264550d110c7acc14e60c30c110c96149ce9fc218f56aaf03784316e30a5688f4338431db12b597b086d7a60c00d610c73442c51cc218ae285b14295df4218a9389dd43909d4218f938569c3d4e15fb380d7108615c6091305f698df370433bb90fc1760863cca3c54cc10c300415b616db0f6d8586c12361d1b0edd8786c157664bcd010c2e6c17b63854c010c246c18f5ffc18ac98308c9bd5dfc186118200b3f830c7b0bbd8dbfb5f830c5167e0c2bc415518fc18abb82cb417bdb7c18f1691f3baf83161d0e8665f06d46e683704ca9d4db8f831747134285c6c16364e74ede0c9a144ffe700114926af06d46e6836e5e0c21cc2ce614b30ad99237429561d1cf1e0c5244785da3c184fe87b0c18a583c18aa4821cc2ce665e70a59856cc39e614ab0f64856a43a39b5c1841e8240bab831cd952e0b970611f21cced2e0c2005840209776f60830543c2a22c513559979c476e16eb05d987bcd83820a31061882d048aa1c1c18b6c82005d8827d930f4077b063f9af2010a9f828b4125a17df05efb35041216150b0e8582c2c29660ab30f59856cc39e6158b056587f2c155608eb04b985e2c3c961dab04f5829cc2e9608ab0fb59624d168215490571a3304d8f2ad40c660c5524163a0ae36460874742fda1ec905f685694122622250561821743ac60b231add7230610021549058e82b8c3c3a1f6d0bb687b24122614e553a082805d6820b1d057187c742d860ad5061a8758c13ba14d3043a87fd34e831e714da085b0c3ac609050e9187be336830b1d75a0c2174e8660a0331be62d062a920ae376a0824655a821f6d0bb687b24122674330a728758c180a1714f6a0fe2055a8340dd0e8e73506100215490571ab105e48258932e64857643d32d5014b2087a0411661cb30b59852cc15661eb306058752c2e561eeb0aa585bcc39d61d1d0bf687b2417da091305d282c74444a085d058c85e643b327cfccb20c2c742e3a1f9905cc8566410ba176f0f178246439ba08250f8482b953f01f2418aa482aac3d5614b30f59821cc2e5616f30e8e85fb46a45dc4185cc8566439c9ec419437820035883080104b687875a202b5810500aae05f08215d92c4987db48b09f841840082c742e3a1e990b1082e643c4215210acc87e642ede1e2f041287c2415cadb81042e8246439ba9f818e67826bc3f4a14f10bda9dd743aba1d030431946f418360b5b0ee393684daba1f82edc0c552415c61fff7ec06ae0610021549057187ffc2db2332f2e64858843c4215210accbf6062d560ab30bf9820ac14d6160d04818734c3eda2fb6dac0c2004180215490ea485c7415c616e3544082aac2d561eab04d5852cc15661eb305d9821cc2c961d4b0f0585fac39d61db30f4085505b10216d90eec8ccbc3d3209630fb685db5f1021ec90489877e42d527953046985c5415a6159304d28300c399e0bfd0fc18771c178e17c7060d8586c1236081b0e6d822ec2b760947049d87aec3eb609411178858a42e121771052487574153208952a117e2062a926c790571762062a920ae30f0c9b1e351030801058e9624cb99215d90f4cb54043d0208b30e5985acc29660ab30f598592c3a96166b0eb58782c39d6c701042ea6c042f3208250bb771c06163a0ae30f8e87db42eda6952cd80c2c7415c616e3042e85e643b32163d0bb7878bc3ac61f0905728530c2f260bc30489877e411a63eff0e678564c18361665329e75406163a171d0a8c8786410ba09af263e8733c2bba17990ecc87e942ede1e2f05729dd743ab9d1018400873cc15e616f30a5982acc3d660bcb0b35875ac10560a6b0b5987aacb1265cc90aecb18043d020b4117ef718061002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176d04fe98453f963173967e06f2c6163a332f19778217416ba1f5d0bba85db43eda17a4ea58c5cb42dfd94b18b9682ffbc96316e70b30aecc3896316770adb8319c2f2e1f770e7b831dc16eec8d10b7b622c62a921cf326118c1dba1631c895be8642c62f06e0b185418260c10fa537cc058c5c749da608230f938529c1836091b0b3d8249c18f61d470f82857e43b4608e36398c31f43ab987318f5b85cb42f2dbb318bbc9964bb6630c010f938306c2cf61c850f8287b04128217210f90858743e4e08a70a538306c2c36091b0f4385e9c16f61787063daa0c5e06215f9359787ccbca631fff73e8b98c410361e1b0a8d8306c12361d1b05ad859ec3df609270a53829ec1492d7d10f84830cc68024ed30f77827fc392e1f370bc78727c29be1e7f047f877fc3d8aa8d0f318c30043a9216e3159289a14421a09491cf68bd2416b6175b0fad8306c2c36091b0fdd875ec170e1ddb0f3d8261c2bf6d7d1054aa40c5506215930f6985b4de06209cd0b84874243e1209410b14857e4160a1f050ae0826359f81a8318b718294c2ca6094cf818c5b8c3da616d30be6640c61802171d0b71827543aba09410b84adf442bf21f050611876342b261ed30ae66df4610c666d2ebe8fef4496f6c9d0f3e8c28d473fe2b2513428b8a3f7a3c3d14868a2344564a17610b708206c9efa3385060d9924cea660ac76fe093bf387a30c01436889a14e002094917f98bd2476020b5b0bad87d6c136a0c1b0b0d8246c13aa1fbb05c38291c3cf615fb04a0829542e12bed0e4e8c7ffc13fe1c970f9b85e3c393e14df0f3f823fc3bfe1e3374686fb463a9216e30b0eadb442b260c233c69884e42f99b6d18b7187f4c3ba617ccf368c2b8c10a61f9304ba61b462e3a16e3159285d842bc20ab50a5a8206c14361e1b0a8d82c6c1836161b048d8746c2e360b5b0b3d87bec3a7608c70b6d8529c14f6174705249eb843e1215f90f828308c2b261d5d0af285f4c3ba632f4f468c5f1551a31f696468c5de46fbd88d193429c0045fe63b011fe2643462bc25bbd63e0825f4e0022ff3236e9960bbea315690e4a85ba411d21ce911789dd7439b60adb0b6d87b6c13b60c1b0b0d8246c3a36171b0acd82d6c3c7616bb0b3d8201c2e0e1e8704238731c3b8e1d3b0edd82dec3b4e1e1b063d82aec154eb8510b2487684564a4e7569c885de43ffed95174a8877fc3a5a163eeca8c765c3a5a0816f4a8c20041802171d6a28831744fd286510e87830fc183e1fdf0a9f878fc2f8ad5c10f5e82cf42a7a1f450afc82c142c321ec12abe8cbbc12820c213db06194774a21d2d0b7f6e94734a21d2d0ecf669462dc6161d0e9682ffc2efe1e4f0bdabf1442b2615030e868310c3dfa62b4fe28c300418461c850f60bb0841282085105fe982f4ccfa36ceea28c5c743aba171d0b71873f415fa1d7d0fc16e1462e3a16e30fff85c243e1217893119857e493860b050f82822643e320c230bbcb2e4416fa1cfd057e85bf43e2e1d370ac787c7c2ebe0a7f0a7f82bfc18ba1eff0fc1823643c661d7d053c82cd45466172ee5c8c5c742dc61d5d71c88564ba7231eb70e9682f5bc723dd910e6787ffc146a09b51d8082f3bbb231fff0e96877fc584a17b50e668bfe3eb239c910524825242e121d090f84a264414aa1efb04fd8306c2c36081b0fdd879ed76218991860085b8c2acae691060d85a6c2d76167b05f09895c3d820c7b0e428246c18461cbb0a538564c2bca0a3923c5820bbcd230c010ea485b8c10361cdb045d87eec3e4e09410b14aec442a82097b048d82f6c137640bb05768564c2bca08af051c91e2cf9f59c918ea485b8c16b6175b0fad8306c2c36091b040d8736c3f760b8704a387c9c3b361ddb0f3d8261c3d4e15fb0f8385f1c14aabb11678887c14f43615f90ac985b942c52d821057682ff4abd6afc0e788c5c742dc6161d06118564c3aba1dd30fe985f4c2f9a1d3d19756ec46180217090f84825042bf20b05044c820bbe623171d0b71873f415fa16fd0f7f822fd5022a5e14308853c41046ce11428882d6c2eb614db060d8586c2e361fbb0f3d85c9d1bc185118600829241292170978888306c2d36167b2b6982f83e2230c01040d87eec128209c1312b879ec2af6161b0b8d8549c3b0e1f630b66879339c231c9511789afdc39b616db060d8246c2cf60c7b46f06184610de09c50ee7a10442c36175b05bd85bec13f617870a93a88442ddee211c6b09521b44231f090ed187d8d98221c9511789b85c2db6802104fc7304614aa36cb052485b9415ca1771047885e349d766232c208c300412761ebb0e5c822e42b820a98d408c2694132a1f1572f0821bc138a97e10b7787c243b46afe105ad8306c3f761d7b77f0c27e4dc2dafe1852485dc4c1a60c1b0b4d8249d67c197e1a1f3a35842e5e4edf0f5e9a24c3f060aab0ee3852cc183608730adda85841861b3e1860087c243b4636cb052487d8c11e2178d05f0822843e420bcd0fa29f4cc3f0d8de18a788208c3ec61f050ed1857e3cbc31fa50ee7697863d7a68930fc182aac178e14b30b0d821cc3d760a310588872e43b9db1e18a929b25ba3c3169b60f0a1483c3c30b5b351bb07861836094723737fb862dc61f271ae79834b3dc316e3052492d7416b61593060d87e8cc1a5d6e18600875242ee208f10b1485b9414aa1efb0afd8306c1236081b1f7f87d6c12821f21199274b8610020aab0f55826ac29661eb305d9821cc2de61db37670f88841861ace18a9a85f3399c30c010aca8315468023a0b0f938529c96ba0c1b048d85c2416b6167b0f0d831ecc4ae0940e470c2004163a0c150f0a88b144d5623b70475873ac29661eb3060587b2c3d5671b33449877642bb2e7610a60854648f261734f3b0c2004163a1e81058c854843dba1734edb0c20042982d200f5b0c58942a4a1fb6e5b0e35849dbd8b61a76f8242c3a1614b30f59873cc3e161c8b0425823ac2e96083964b067586184a16250bb79cdfc135d8d6184008552412161d0b3a43852cc3d6626ab0459873cc14e6) (ReplayFast.packedGroup 6 0x79615e106e0a6433616e2ec14c751530535c1d0a717a0a6165a0a3ed414c586c2f0dc8298ad29154b10530b2d57e47c0a63a9216e30b5d8771c3e720a430f4882c0c9be1ffc98b71856ec3e4e607acfe4c266411a2204ad7e4c58b5ab11cfc98f938569d5c91f7c984008552429d61ceb0b7582acc3d660bb30bf985acc3de61ec905f88562472161fb10ba887a0367930ae30b718244c11a6d5090ac98320c6dee752adee4c20042a92c0c971a48320429621cb1055887804160215890bb987dcc11e614f30a5982acc3d6615b30bbc8212c15960aab0635823ac17d60a0b0bc58732c2f961e6b0539822ac161678a50518830c43cae8ec9858e82b8c16a2aac90e8e82fb417ea091304ba82e4c3f2609fd0f02bab261632497cd564c2b8c2dc6096d0bb6831d43cea1e1d04898234d899215930f938306c124ea9892cb782d5c184a62e90fab85f95e3120c45061a9e3746e71c4c98be182ff42cca1f530f538586c178e15270fc1aa6242ec60c0305ab8248cc6fa17e53174703261002154905718304414221e110b00874043fa208730639829cc2ef214b3055987acc15961fcb04758732c2f961d0b3c52855d42eda091305f682834101a0a03061a78d2610020b1d7aa4857a4153a5e7d0bbc88cbc3a161eb305398f894d0b1f549f72485de52a91d5498f0eaa8232a934111697093b9410e60c730539852cc15661eb30459873cc11d6894985058792c399617cb0e85b852610020b1d1e2fa1ac5d6e2085d199787d041631ee498bbcb56235c9316e30ec985db42b261d1d0b5182c0c2bca15ed041971926781e154ec324c30043a9209110e888259c3b921fc90bbcb49255312d5890a73749262c3a1d27048d828ec2bf61ee96ac49044429ce08730639859cc2c4a14b30559856cc11661cf30475857cc3e960b6705719eb9c11a609130bb6a0bc4174a52690b8a9f3ac29cdd049c4c4a81242c5a0916d024c2b8c2c3a162d0f0b8223c2ef2f58904938549c3a4e0c1b0b0d8246c39b61fbb0a43879ec130e0c470afd82234619a41112772b56242a5e08730ed7badc4296608230b12876c413121cf305f9823ac9bd6164d5a788abdc12261d9304f67d62753121daf6ac4d0445c1e208730ad287694296648dd65e0a7fc41166c40955046a626104616250e71626262c5a0c36f8c4c2b8c3a3a176d04898280c2e4617650569606262e3a161d04938749c1836091b05238251c3e4e15a70be3828743aba1d031f6669a2615c61e1d05f68244c3b4a09c34d44c27f418a5ea89840082c743caa09550aaa87e743bce1ed70b8087274133a16610b168297c2ef208cf0aa487ffc9dcab9090a59821cc12161d4b05e582eaceafa0c3105188f8942f7a161905288754416a20b110aec87b242c5e1e99057982acc3c16082b053582165e6121ff50f0ea4bc412ea1d93736887bf42e2a156575848306c2d761dc7049382ae43f0616951e7b7ac262dc615bb0f938c6bc12f1f3098b7187ffc18060903046985d942e2a09a56a848225412f215bb0edd8306c2c3616bb0453989041571d5098b718d964db7a1f8315ac82ff48f7a0926dc84c552439e61fcb588487db4c9ba1ec90ea882033621315490e8e85fb481ba1ec904488dfdb02130b1d0fff82dd4424a1574cf04c200595e21d1d044885cac3e5614ab2772852cc156615b30b0a822cc2be616730a9487f4417624550d504c200415c61fff04898dc1411d614eb0e758754429660ab30f59821cc10560a6b0b59904443fa2e9f105bc87c4418ea09030f40820d41019c409840085524163a1cf305f982aac11d61ec90ea885394d91288b1621087a0495920a030f88821743fa20ad50e8c891db3fe315490571a4bc595e28ef10a59821cc2ee60b8b2088820542c2a93f10e5985acc15661eb3041585bcc39d61ec904898754429a6e9f0c9f8c20042a920b1d0571b27c46e0a1ec90a6982bcc2de60ab30f59875cc10561eab74f8825443d021fb10ac4878242e461d85042e874641409e9f18fe8831d41419c9f1840082b8c3aa21fd10f88831d43d021df11c8585fcc10160ab30ad9853ac145609130a69828331de31549058e82b8c39e60bf3056587f2c11d61ec904898754429a66c890b06828f41869caf18e8e85cac296608b30e79a0bc325e31549057185fb417da3304c178c20042a921ec90bf69d8143a3a1f11277287a04102a7404da78c552417da1d1d0fb687b243aa25952c278f52c4949287310b308e6342e5a17794a58aedc4134a25550fd2879bdc1e341111e2f821cc18e60a7332f3852cc15661eb30459873cc17e6158b047585ecc2be6178b0e859baa47d3ebf2116576edc7e2e2ec714db8c76c5d6e30b1d2088b4b8478be4ee57a38821cc18e60a730a5982acc3d6608b30ab9873cc3f9608eb05058792c399617cb04798742d0d621589042eae5c42bb21f9960d86e5c610020b1d0fee877742fba51510500b7ac3e2e3411169708f17c9dca08730639829cc2ce614b3055987acc2b6608b30e7982fcc2c161f0b0e458252c3f96096b047582fac2f6615f3050585f2c3a160b2b0bd587d2c7d3eeeb1041ca4c8504e262693644a7c8507818271840082c74595e1e8105ae93ee3d8e360d163d887f143bdef471840085524163a411169708f17c9dca08730639829cc29660ab30f59822cc39e6158b0425823ac2be60a0b0f258732c2f961d0b0b7ca1ac410ba332f0bcc8576491260b190bf282d942eca1f410f648dc142a51c7b1840085524163a171d057185b8c8222d2e11e2f93b9410e60c730539852cc15661eb30459873cc11d615f305058792c399617cb0e85a1ac410ba15dd19978586543621d5d04a38306c2cf61c8506118564c11a609130bb69d814c22a0b190f6487e4c3e821528d0d8d15842e39c1b1858e85e64187a1e3d6f58c78242fda36bef758c2b8c9dbe8161279787b8c2eda76053e7e65ac6163a4bd3057169ac6731a8c6116c661ac6100215490571b0ac412260bed0e8e87db43d921d510a729e814cbce1e810a8caf2c38563))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6598ea485b8c394a16a505578287c3c5a1fcd0f0f853c410463f4b0f8291b9c431e167ac92cc53c410461c84d12cc7f3580b1c2598ed187c24c2a61dccde2cf8f043d91dc59862a913f445e1ec599d8099bf59331cc598b0e955ac3a9216e30bdabd6443e2a0c6504328564cbdfa1629040e8274c2a060b0338f57216629e2cce0c42cc7ffc3f1e173304a77416696f61f15290378166104614f14288701673f321e2d0b9f7fe675312ef99062f77e663c1a6492cfccc53c4ad65ef998ab6b2f035f331da3674c73e6616b614db060d85c6c128e1f270b939030b4f33ac610fcaa62630f330bad41cc830043a920c55276987c9c294e0aa7060d8246c2e360b5b0f0d8276c564abe98c1ccf96659b32a9996eccc5d1d9332ed998b8d82c6c5649cd998fffa6264177e95990416852fb2b337b83171579666392a09950fca88bc4eeba6bf704edaa664ef4240c2d4ccf1cc42e39c999860087524128e1d470ba38306c1236171b05ad85b6c1636be998f248252416e21f71167c6ba662cfa0b0ee74ce60a4dc2d8e99d1f4974cbed3315a50f646da662dee09ad0abb65a662f2a0c55313e8d0038d3315494d4c82c73f5331549058ebf0a5353341112772a6c6410e60a730a5987acc39e60bf30b058722c3f96096b05f58742c1656ef190f96877b43a3a176d0fb6b55243d92b4f10ff88754410122caf16a587c741232b118cc4cd7b95f841e8998b718206c3c360c1b048d8771c294e5240c84cceb245649e0998eae8740cd541c0998b7187c258031ff199178886bde1d20a630a717bc66105aaf198ab6a3c639e331525563063c662a9241111e2f9d81410e60c730a5982acc39e615f30f64859c590519b198496a4463d63308010aa4bf0a482224ee50439829cc29661eb30459873cc17e6160b0e4587f2c12d60beb0e8582cac3e5a1ded0e8e85db5aa921f6d5a7887b241012174d0a7287fc43aa2637d0f408b52c14061e19588cc21642db1d1198b999b90b22330a2d5f0c9624c51fe3c0f198da05837c330aab0a59821cc781e28fed70cc2c7415c616e30fff8790c12861543055b82bfc293a1e9d0e7baa7a5e7d2150d208887f3410e60a730a5987acc3e161c8b0bd585ef42f9e08390516824b411f217bf147f872fc2d720b511380827bc104a1f096ff48ac9410360a1b0f0d8546c1836161b048d8746c16b61efb05bd85b6c294e0a7b11788d00580332c0b05248564c2ccad6e0eff4c5b8c5fe63a0b1342898346d962f4905ad85d6c3eb60c1b0b0d8246c11761fbb0ebd857ec14722c0b0ac98599417fa8410f9f4ee7a527d2092d0e5f64fa62b5ae9e961f468fa615224532e1f4c5f3cea66d6e9159285e54104a7d8304f78290c2c860bfd2088a268410e61f2f0a59826643aca0b5114856e7a617fe17336630ba7a611f217ced4f4e07a417fe17330a9282eb48222f52904f793f8c9c863242c0f4c20043ac61d6b0bb587dac29661eb30ad9822cc14e60b0b77b475ba6ea662b2513428bfcccb05c6e9dd7482bfdeed21efedd74c2c7415c63b0104a38751c2e8e0c1b048d85c6c16b60c270b5385b6c294e0b1b1a00ae3a4128615430e7b82ffc3ac622f11592bc3a43ad61f6b04f7852cc2b6608b305859c50b71d3b7690b11bdda42dee16bf11788ac95a1d1f0e98ea482094adb9d0e98417a7da4435e16950412877bc9dbe74872f6f89aab3ed3082d043f7bda63bb215d90618878655441f7698496918536ed3148d53b485bdc145ac4b0d3b4cac944d0a082561b47eda6163a0ae359b4821742d86a6890eb1874743a463504d9b4c2b8de3120b2305f69bb743ac5c369eeb4855346fbebd69e5b0877bbbad308010aa4b15a43bde4edf04858742c29661eb30459873cc14e69428e2b4c28b411de8b61147f6e5a610020b1d0fff859543caa09550aaa875542fce15d70a8787fbc12be175f0a6f82b7c2dbe15010e4e826742cee1fcd4bd4afea43d7ad06970548ec042bbe09470aa38751c2e8e0a2d060d8586c1236171b052f82d6c2d761dbb0b6d82c6c45e22b2510d787654112a16957634671a63c1ac868f634d3b95721214b304398242c18620a310eec85764119e0a5105a882c442c321e990b1782ae43e060978e434c30043daa7ba12e8587ad3a0d3179f0e96830b43c5a15df0a9288d6485cdbfa9d7d485e7c3a5aa0a90aef6bea7c15215df0516824b414bee7a9042f65ea62f2a2658f3d4c55242dc634d90eca82e54112a16957454ab2a43c1a4ee55c84852cc10e61e73048582e2c17963e250618828c43ce208cf052882d443aa20b110b1787b2415e61ef3055982ecc105616eb70d48206c3c360c1b048d85aec294eeaa90b0c82ae43dfa0bfd2262825d3c3530c010b8e8ac94a142cea904ea87cd41282170937a099e839d530c010b8e826d42c6a0a3504a0823c5f552161922b0baaa3f553424104108251c18361f1af554c2b8c2dc616d90eec87a642ac615050ed2a4bc412261ff504698300c2b2609791a78ae0842b75aca9860093b95721214b30439830c4119e0b513a99858bc564aca21285082754ba1615b4f454c27842a1a5b832d198590c14861efd06018e603c153167d5054c549469b1c0a9858e87ffd10521e43055b8293c133e1edf05bf82bfc293a1e9d04ffae4a42e5a0bff4c9487f35b652162d0bdf76ca6166aab297594c54b4397dab29a088820043ffe08730539bd4a429661eb304f7822cc3a1617ab0bde877642bb21e190f40856656c521f2efa94c7ffc10e60a730a5987acc11661d0b0bd585ef4e285b929cc94859f5296199298596878fbd25308a7541482f339253171d7f14a10a49da61f270a538306c123608070ea388323fc53171d049382c9c18361d1b04a3b38a62c0e20c8c714c23ac7d8af7c8db14c5c74184a1da30572a68a4124e0c1b04a39acf42ab21d5ccd14c5c7508524ed304538529c2c36091b05bd831ec3a8e09f90eae855643a89fc2984008552411d61ceb0b75852cc3d660bb3043985acc3de6942986188f894146247610f64610a656b2) (ReplayFast.packedGroup 6 0xaf058a96bf0a5160af959697093b94822208730639829cc29660ab30f59822cc39e68948f582c7745160a8649789062c1614661633060a87854162a65e7374a68c1618021d490b71bc7643f9a8539455cb68142d621eb10ad8830a4145216b70ec0821042b9217d7041b830b4165a0a370fcb85495c3c2dd791876829243ba2099568f082f843cfa596f31f99910c124e15270e938306c2c36091b05c38261c3d4e1f076be091a6c2b2639390fc187dd429ea0a4ced02e7fe4298a0c250a9285894dd66c0055002bd013a40b171d0b718268c2d466560e102c200411d61ceb4714852cc3d6617b10bb9827cc2d666f3efa02fa0142ef21d0f061f8307c3fbe097704d78598510520c150f0aa7583d00b0b2d05bb87ddc2b6e0c7775b0821dc2ef21e61407c68016ec160816e002c5e7c165a1676fffcc552448969fc97b4c67fe63a9216e34efc82c94154a16a50f738283c3fde0b1f044f8267c2b3e0a1f061682cb42a3e0a770f3085de5ccb209c55efc87af48dcee2110aa3855bc2c360b7b370b6f7e75f3280f90ab7677e62e3a16e3637c8790c1686174304618724c3d2e1597062787a7c2dbe1d7f0e7f82974127e0abf0fb1830b4165a09270a9387efc15ee0c1b0b0d88abc1036153b0ebd879ec3b424e750bbc87f3d11f2166f04e2a9be501f215eef37cf4b84d125a6f98f84947738df31d490b71b5de42f5a166d0f368745c151e1d1f04af859fc16fe083f0b9f830b4165a09bf0bbbac3e43d7a46e704a38551c168e0c1b0b0d8746c2cf61787053d879842ef209cf6b6c873bc158a0a850afcb88442f5e0823447cc7e9429e21f04d87cf096439de0ac50f3085de5ecb280f9c6b093b7cd126df798555852cc10e69960d7bcc300412921e49047885c241281d7798e6cb6de4102209e7044b8265c182e1e61364b76de7f2f28fc13759ad5e42f3e1d0f061f8307c3fbe081704bb858b4178a17df6ebc859855801dd798f938529c1836091b04938751c8dce8428dabcc30b4165a0c6705bb87ddc18ee1e613fe37e5e6163a0ae3663c82e742f3a15430ea185a5c3c7e1cbf061687745d3b2bfb90bdf87985c3c27d670bbc87cbc2f9ec27915398ec34b2de09270a938749c1836161b048d87eec3af61f270f3d857ec89d6c0993bbd829bc13de1d6504cc821141096dab90625709e63a9216e323738251c2a8e1d4705a3b6ee42e8dcc79fc3c85e7c17be1d0f061f8307c3fbe081774ec87685e401f8798616afee43ba21e614adcb878520f28fb90ba78573d61b2b1e0c83cc217c142e170f0f9f82cfc2c3ec358dfdcc7254132a775d23739d4dcbfee1d3ec7dcc75242dc6c5b93eb391b9c128e15470ea382d1c2e8e26856ddcc306c2c36091b0e8d85c6c3c7616bb0b3d87bec3d0e09270bc385b6c397614a7053d85a1c1636d059051c90ded1b7316650532ad6e62b2663fb0b14656e6123e1e170adfac7838b730b1d0571ac36576626c970ace876743efa14fd0adf85de5c3c27d6742148a9cc165e09270a938749c761a0c1b0b0d8246c3f761d7b0f93879ec2bf644eb604c87ebceef60aef21c98722c1516dab98a5982acc10e6090b0e59bd0e3157308010aa48587419020a81045885324399208670e6b878dc2a6e14b70e5b82f5c3fae0c2d0596830dc2f2e15252873b87854a721dd13eb3879842ef215570f2bbece44b0a842931f99254ccb962a7304938549c3a4e3b0d060d8586c12361fbb0ebd87c9c3bb61e7b0f53857ec3e0e44eb604c87d5c87ce09a53e6d7ece68dce09470ea382d1c2e8e2685060d8246c3a36171b0f1d85aec2cf61efb0f438249c2db61cbb0a53829ec2d0e0b1b54ecb41641472777b0fab90dec134a43e6d29cc7254132a7296c29cc55e43f2a14950f4a8765411f214f90fbc873e43cae17cf721c87b3dcb820c2d05968273d99b209570fe78759c3cc29a210fa782eddac721ef77d1c758e610020b1d04aa855543aaa17e71a6c7e8e6159e0b670aa785b3d0852e1e104938306c3f761d7b702c827e43a9eb43957cc82714d1260b4f055582664296670eb04398242de87346d706186d0e613f21d4f04e2b1763c8731ebd0fde8255dcb8215490571830b4165a09cf4dec8784c2a2e0b170e4782c7c3cbe0c7f0ebf823242fc60b3f05bb87afc3a5e1e612373b8784128e0b47060d8746c2d36167b0493829ed67c28de10a779ddec954d9bd98fe782d9c8dce09470aa382d1c1836161b0e8d878ec2cf60b7b053d8759c3e9e1e6105db9e24c159e35f97610a496413f25a070ae787bdda0d2c5d98aa785b3c3a9e4147370b82d3b33b30b791e077a76793b2510ad4ecded1ce54dc9d9934291b9b13b3152513427c767a3b21e2d049f7476739b21e7d23738251c3a8e1747060d8246c2e360b5b0b6d8529c1636b6d90f168307b6db3f0d9736c75b663b461f090ee679b670db21e2d041f71b66162ac8e0c36ce8365b5b21e2d040b76b67d5b21e2d061f7ab663c5a082d5be085e7c143e17d7060b8743c3fbe17df0a9288bc4f75e1da172e09937b39b38cd9047c878b4399dccd98f30b448319b31fcd546c7d366163a0ae3526c8780c2c06cb58d26cc20042a9209b90edc8588411a2bc590f407a367d9c20800d46ce23643c5a1fdec46cf8365e1b31e2d0f1f6c3662a920ac90f739b1abc1b3c0d9506cc78b417adc0d9ffac854956f81ff59cbac876853eb1df59a619820033eb31e2d0416adf04143e17d7060b820fd2f8217decbacc78b56f82179f050f85f5c182e083f0e87830fc183e0817672c72d661226a3c1042e7cd6610362eb91cffba26418360aa31e4270d662c2e1e1f672c7f5662dc616b504038281c2c0e0c1b048d8746c3e4e17c705939cb0b2ab30c010ada876d4c3866dd2c2ace6dc49565f9598efcb02a372b31e4d04ea972cb32b314b3055987acc2b6608b30e7982aac14161e4b0e6585f2c3a1614ab70a47f966165a0b0edf2ceb08418f1de59d7cc87c54292a6112d72cc53c4ee65ce598fe6ac785e401f6598bd7a8964107dd6598616bcc443b7d)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5e58b3bb446410bd85e58a46a679411f2082d0b67667967a1aa9e4f4f2c54551609a9e5dd10bc794105a17bef8f2cf10c2a920ae30fe6b9884105a15250b67bcd64564a156d7e1493b94822222c50439831cc3a3aaf191e2f852cc156617ed05f6876bc39e615f30489b3e65cb321ec905d29d34c1291b2e58f4487f342c5a152d4890b9884631a0a5f0bdf8547c178a17b5458285b3c11f2d048fa72dfbf57051b4e58ed082004163af0e504aa855543aaa17e70aeb87fbc16be0adf052f858b541521676f872efd94156e099f0bdf858b439ee152505d68b9ec4485bf658bbc8598472de08b30e5985acc29660ab30f59821cc3a56172b0bf9820ac2de61ceb0fe6bad942a4ac284f5b2c7525a6ca0c290fcb8c3b51c420b5ae9b2f1595faca0897044f87dddd3b21f3efeb2c552415c622c50f96877b43a3a176d0fb68244c3d92b4f10ea882d34cdf20830e2b2c20b42b7ecfc4fcb2c22cc396616b30a5982acc3d660bcb041585bcceb2674c4e8b2c2eb56d3191658ea485b8c2a9a0aad403282c94154a16a50f738735c141e1fef058f8227c133ebfc56c3287a242a4aaf990ab785de4158a1549058e82b8df8528b05277290445a5c23c5f0439831cc14e614b3055987acc39e615f30505827ac3a160b2b0f96bbc642ada1d1d3b0282fb43d92091305d2a8f05c782eac8ec32c29dc178a17794832830942c4a156f0557a5c9510519065c582854b5f2b285590f0f60197eb4a15790fca8765411f21f7905b38255d31329c2579d2b9e943ace8ba4f3d2c20042a9214b10e5885e5c2aae0bc50ac4823cc3d660a73243e62e963d9eb3a4f9d2c5984176db3a585db82f143dee9a210be78233c2a5afc296324a2c1410e60c730539859cdf2b29958fad2c2004163afea50b40857a42cce0967042b8295c181e1c8f04c78213c153acf190adb82f142ef216613abe854b4296608eb1162b8d23fd4b0b1d455285f9c2bae0bef0f2f82d7c15be1c9d678c859dc178a1fff1d17baa2414661633116285474ef9208eb0a5987eac2bf98aa5840085525d04a14c50612854942c4ab7250a58872c4156214c90e64854dc296e1e01058085e5c2cc21e570ac485dcc3ee608f30a79852cc15661eb30ad98212c15960aab0635823ac17d60a0b0bc58732c2f961e6b0539822ac161622c50bbc828c41862152d0feb9e2951d91b725e112a70954e499725860a87854e6fda725858e82b8de64a0c130b4b82adc293a1e9d0537b98942ef2ab28f992fd895ca4afd255e92bad843eee17794192e2c15f531fd258b8bb03237a4bed250fd7a2c15ea91ed25ea9282c7415c68d258bbe823f42ef29484ea92c5de5160a8828f292c552415c61fad0436831b42a2e0c7f0af185f8c175e14ef0bbca05143a3a0c15058e87ffd6a8a14b304398242c3f560a31061893b7c3e2241b905ae857f3ec4b148d1b17b88954c4ae625f594873db4c4bca250f9f855dc3ede15af7512a68962ef28828f512c3055840a22c4e512ec895a44a152d0fbb6c8962a5aeb60e912e2c15244b1779578c7889618ce152d050b70897784a166106337f096a92625e4de12fb095850a9c25f258831dbd84b166105bb6b0962a920ae30fb69faa3e84b15490b95872ac29660bb30ab9873cc521608cb7ffc87aa43ea20c08f412c30043a92e1e172e28204412221d1104338279c162e089704cbbdf157f8b17796fe2ce5bc2d661eb30e75b3f16458a8fc59e2f8897bef8b17797e1488b15ab8a1e890aa482b8c9dca41111e2f821cc14e616730a5987acc2b661cf3059587cb42adaef190e8e9d81429ce0b6705f687b2493ca1fa504899db5c174a1cb90f7e8f12bab8b0a6705e2bac13cb8b08010aa4afb14116214b10e5885324399215370a5bab1842f2e0bc50b30856242ee614b3047588b142a5abdc90feb6fb16163a0ae367a28204c18260a130b4b82adc293a1e9d04f182f8d58c21cf705e285de42cc215490ea487ffc9dca41110439831cc14e614b3055987acc11661cf3056587f2c18d61ccb0be5821ac3a1617ab0bde857643bb216190a969bb14397e842915398549c761a161b0f3da0315f2b20a6f041193b742c5216a90f64822443eda15fd308a6031610021fff0a8e82475b6c21e8104a897d8b9e8b15490571bd9143f5a086d06368784c2a2e0937063f8578c2fc6ac6105bb85de4178a166140a2874746c5e152d060a8d96454e6171d5aa2852cc10e60c31051882d443e221d2f20dc87bf4bb81b545840082c743ffe08b30f8587f2c18d6083950a2831cc156617cb0435a04243e221e8104a89aa4c141ab5c104066851610028e450618605161002172b0a558d8d4296615b30459859cd1c8bd22105187d917790ada45632287e9c166eb28575227191758c20c670fbbaca156f09da45856bab18418edea458600875256f0a16b10f58826c42b6215c90fcbbf214149217790e4abf0a55f3222c5046bb911482220a730f5982cac3e5a156d5fc279116a786644325c9820dc148616430ab68300c3dfa4ee520888f17cb20a1d1d04399ee4c2966208105fa8722c71021d56dfc2c52d49dcaaf190e8e85d5c2bda49e528198ad636f0b0ae3563082edc2ef2fc291162a16143fca0a153fa89279456b20927060db4b849dca41110439831cc14e614b3055987acc11661cf30f858722c2be609eb0595820e43e5a156d0e8ebd36417da17b767e48244b0b0ba1850abba10a5baf22a732a918249c2a4e0c1b0b0dba4842b4e1ea72772a9213430b08010aa482b8c2ada4ee52088a7a1678beaf193b028747410e60c7305f6852cc156609132843822cc39e6094b0af98282c3d920ba571e09979c3d02dc4128a86ca163b42fc8556308319c18eec2858bbc82e84659dfc85987687e5b790b0bc5058e82b8dc962c4850bbe823f42e2e17790b30a5216f72642c50aa4692175c92b3c8e242c5de42cc2b084fc42c5bc41132b920ec42c30543c2a22c511db9979c2dd633c5746c6c2161002154957828304414221fd10439852cc11d622c50a96af724142d) (ReplayFast.packedGroup 6 0x9e74df3aea665bceb1e2d0b1f679d6128e2e0d12ec6b9d61802171d0b99ae7542caa0b550baa87d5417ce1fe704eb8775c121e17ef040f8557c3abe1f5f046f87b7c13be178105208597504ea08f90a67609d72c6ac0750f5e859f43cfa15830fcfa10d43cee15250bda87f343ba21e610bbc830b43c5a165f062f8533d8faa09951178873a59c221cdb060d8566c3c7616bb04288ab3b80eb17b50fe6b76d42cbe1ded0616858b43ceef3b54f1a85de48222fc292772820b43a3a0c5f04b685db43edad5490469becd5ff321eaf04e2b1a63e76b1e891cb785de411661cb30b59852cc15661eb30416a0553bb6b154d76da676d694021d48f6dac75242dc61dd1525a87a242a4a92b5062f878b43f3e9ab50ed0826d4100e0c0705038581c1836161b048d8746c39b609c70f938256c3d760a270afd85f1c11b60b2711788538c39c63d6f04a485a8c3c4609f10f298554c3e521f83052a85c0c3f721cb90a6766ad73c6a92250f57bd554299e1fa5308982b1416dd92b58b0e85235b96a1d0d059a9c4043b42f4b4ee5ac5c1c3e0e0c1b048d87c9c3a4ebc20fa5ac5de5696b41116a5ac29cc3e5a1eb30595692d63cee152d062f859853c6ac8b50a6285895344a1eaee45ac75242c3ab3354f04825b42edaaa090469becd429c6a9895e108768c3e4e08a7060d8586c3cb61e870ead85e1c2c8e0a4d0f7882724143a4332fd9ac5b8c124e1527060d8586c3e4e09870ac985f0c1899b3358b71857b5326a09270a938749c1836161b048d8556c170e1f2704ad8261c3d4e15fb0ae6827342d461da30ac982a24ab2217c3180785d4c73ed99358a71aa6243b461eaf6610b9e53e26b0c1b0e8d87c9c164ebc20f09ac249c2a4e1d27060d8586c12361cdb6a10678d62a2a0b156c426b8d6392a099511789afdc13b677a15e10658d639b2f8354d1a853142a4a16250f3bb9e543d5d9a35d21a879dd286a1f9f721a8597c3d5aec350e4a8265445e26bf704ed878b42e360c5f0553af083d86b1dd10bbc879843c5a0c5f0a67b9be58fa9943585d6bf563c86b0c2d0fcf690d7086a1fcd7eac610d6165a1f9efc1ac7af42cfa1f9f0596879dc2a4a1dd10f3085de43c5a1fcd06168317c2cbe14cf63ea87254132a22f1670882b6c2db61eaf0b0d8246c138a0b7b063d827e5c422edd4e3eaf77543d5e09c5710882dbc3e121da305e682e1c1836169b05ad82f843c9193d58ea48316c13f60a55043c827946e020b30eeeac208c3f4aadd4f6eadb85c16ddadd58a78879343d0e09870ec38306c2c36171b0fdd827ec2a4e157b25bd6e7562e3a16e353aa8257416fa1cfd057e85bf42d261e930f8b8525c3a6e17370ac787c7c2ebe0a7f057f831743e26aad50eca85a54124a15250b12823ddd5aa0a3f0b3e87e0c178e161b42088773bd5ab0b3574146ab57d9aa167d0f3e828fdd05208f70ee8879842ef21fcd0f16830b43b7e1dcf047cbcc43d9ab1fcd546a823dc7f761f830be38246c3a4e14e30b16854b43b7e08bf0ed1aa6259842e79504376a3577eaa3fbb0fc18771c2f8e0c1b048d8206c39b616270fad8749dfe31bf558ed08feec3f061dc7060d8206c564a5675273a828fc2ef21e2d6b2c69d563a9216e3518282cd42cfad2550bd6859b43cda1d170f1b82a3c3a3e095f0b3f82dfd1caa17770a9282eb5b2aa148d04168d43584b21cef0562bd5562ef2b5558ab6b5556100215490571b7f15160a41117e1493b953d09d9558b9fb39543bf209c50bbca2557064a396f58aac22cc396616b30a5982acc3d6681558439874ac2e5617f3041585bcc39d6fd64e72ae7e642f5d8e55ed2a854b42e7e09ad0b1682f142ef216616c42b56253842eb70ed2ac5314184a16250e7785ebc2ef216614b92be563a4ab171d0b71a86543c860b430ba187d0c15261e970acb872dc2d6e0c4f0f4f85b7c3afe1cff052e8744c2e261fcd0bb18249c2a4e1d2705938306c2c36091b0e8d8206c170e0a4704e3824ec130e0c470be385cec2c0ef1950fdfb265415ee152d055fa9e54298a16250b37b9e562cc2d524d3cac75242c3a17b54ecab565429f22d450fecb8e54143a0c6904e482f3413da1f35062678e5618021dcd04e687a843e6a094105e0879333b2bd5950a7c8b5143fb20a434aacae6542e05d59585e285de42cc28b056ac4badc43b62b958dccac30045a8a1fd90bec831644dfdc9958a928ac94455df1958b16820b415ee0abf0a929b72b432b91657b4a822c410ce1cd7061b87f342c5a082d0bcbb44643fadf695ed4a820443f4e1ee70f0b858b418ce0bad688c820b4142dda95f14a82c5c126e0b1f0f5f858b416ee0bad688c820b4167de295e64a82c9413ce0ad7048fb92c418ee152505d6820b4e645cc95fc4a8259c14ae0a0f0447a92542c5a15b6d24ac7a24175ad1191d217e256163a0ae35a72acb95912a159d4692722563a9216e30bbca3c54394a16a50ff78267c2a3e0a770a9282eb4105a1e1f1e7a8c3d5064a3f4ac78ae1795a2cac71504cb82adc397ed1190e7b71c56180215490ea4a1455b42a09110e8885f9c122e0a670b0b8549416ce4ee52088877b5f85208f9043988b1429661d1d0e7982fcc3eda176d6aa487b2411a6b4f104049eb9de9ca0ae6c28ac55243a9215d70be487e5c146e083704ab85495f8524ee52088877b411f222c504398747429661f6d0bb6b552439e60bf30e4587f2c12d60beb0469ad3c43d921d5104048b52c11aee8150eab768562a92a5e54af2823e5102ad1190ebbbf0a49dca41110ef688b1410e61d1d0a5987db42edad5490e7982fcc39161fcb04b582fac11a6b4f10f6485aa43aa2080916a5821dc2f6e0c25740adfbf415ca81895c146205610021549058e880943a7efc29277290445a5c222c50439831cc14e61d1d0a5982acc3d661f6d0bb6b552411661cf305f98582c39161fcb04b582fac2f6609730e85ad3c43d92ac250ba687fc4169a1d51040498df43d022d4b04068280c3e2208590fda821742a321cc10b6c8271412e195e58567b4464176d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25cf6970829cc46365334e796c5ba4acea08e104b082924143617710b0d988cc16f616e50fa26ecb7465a1c950f2466cb7e65a268517f98ec052d323e8cf996c5d84564a33853a99820bbc65bae750bff68cb73f822a850f2460cb672de1d0b0f559624ce2859d2d8f5585dacb1261d62e696c253d10b2ce8d5a96f04b5025aae98ca96c2acc1895e52d8fffb84b42c7dc52d858e82b8d2d620b230e91821741226176d0ed2a6a23125b1fff50968725b625b0bcb0eba744b6395a210d4eda784b75cea153ed096eb9d43b2dc12d8b31a78b3025b0c2d0f168523d1f9a1f0ecf16c30042e3a1f69573a8790413d21fe9040c8306414321e670ab38315c2cae160f0a8785a3c3b1e0a4f05c0831043cbaec2d0edbbf0b4185a1e2d0a47b8f343e1dfc2dfa16855353f9aa02d0f877b0b62a5a162d0f87a7f34291df42d860085c743ed21779573a827a43fd20a190f338315c2c1e150f0b478763c149e148f041687c3d5cb217f704e2a2553405b17795aaa82714158a17f76f2c8203b3f9b148d0a56a3f359f9b1f69573a63f361802171d0f20827a43fd20819060c828643cce1567062b8595c2c1e150f0b478763c149e0b810620879743ed2e3cdd0a687af42cfa1e7d0587827ddfcb21db77da6be734132a16e91178873a439b60c1b0acd85aec6dae08510f9c7e7363a9216e36866826943f4a0a650b3285fdc138a177951668564c2d46aecd060d8736c3ff60b870b1487424103aace0d766c2d6c3df609270b53ae3343beeeacd056d8586c16f66e17040790f9c3aca23b76fac7ab373b6af3750ed087e1d8db253530b8d8203c3ef66e16d166c7c9c114e0aa717a48306c2c36171b0ed085a6c10b616bb0f7d876ec16f609db05f09b85ca67a080f21f3877db719b16e30ac99bbf43b7617bb0b0d8746c15b60ba7380d743363a9216e3052a9afdc3df609fb0afda25341836161b048d8736c170e1f270f5d87a6c3eb608b90f9c82f8417fa1e915adc7ed363e2a1c950bbcbf5342fee09c50f30b88445196080f0f8485b942e8a692705bd95584f68dfd4d8411853c524b2167b0f3d825ec1836161b048d8736c15f61f270ad385d6c13f6152704d382924e0361f633da3874242d460be4c4a6c7bec2bf60c1b048d8736c3eb69db4d0a6cd965231ad44d6f26af93611f209f6ef26c752417b209f778c685fdc138ae58d0587bf9643b6eae3550c68768417c2c6d97a26875e43beee1355e108738c3e4e08a7055385f0c1836161b0b8d85aec3b7609db762687c5414cabe58f626f66343e7209e50498bc0a3e89bf38d7226b6633a89b169b789a8266bc89b1d490b71b413418361cdb0f93af0842a4e161b0f5d87ce411721e9105fe9c08ba09b15490ea485aec124e1f395e108538c3d220931045382a9c51960a430b0d85c6c13b6162949ea85aa43bee43e704cc85694e1d61ec90e7985bcc29661eb3048593dabe71b1d4904d287c5414ca166564c694d4c3beee1357fe4af084183608a7055385a6c2c36171b05f0876ec13b6be58f2c6c2cd42ef2e7950edba86343b42b4b4ecc6dafdc14aabc21126c87beb931b28cb6c148203be31b082354c487e949e65918d859dbc4d42e75a18dd71a8bd25784209270b938306c2e361cdb0a6da76d39d1b14c50612854942c4a080f0edb85fddfcb20b355e4661a363ffeae750e4b87cdc2f1e14df0e6fb0fd4177eec8d0a62830942a4a16250f77853dc18de0b2d5e46ff3d42ef2166144147b2363ffe1dd15906896150852dcb5351bb5884124e15270e938306c2c36091b0e6d85f6c3f761d7b05c38251c3e4e1ddb0f3d87a9c2bf6fb0d6ebab0dd45c5622f10b1f876842ef20bcf63faadc343f4ae058db86c7ffc18de09f96386a03e43dddc70db70b852558131fb0d8fff853dc165a163f6986831bc138a17790b30a78d5ab11d30d8fff8208c179e0c010ea487e95f10a09410b1aaf835521ab90d0afc87c1415e21629044485f34179a166905c6b78343e42c928dc86c5c743912860d05ac87573521b1d490b8e87255821a16290e9487c142bf2d0b10eae704363a9208890bd485f337c1b35910b8e778363a9216e30b0ea18342bf21f05057882e342c5216b51bac8564ca9a60b0cc306c75242dc66f930b7287b942c52159305769657df9624edcd906c7ffc3d7a1cd90bbcbb7d43b420bcf4606853dc178aac0d0411ae7d3581b1fff7a7a831bb181b171d0fffb75d42c7ec7f54bfa831bdc4221eef0ed187c25201a0927060d854ec3f761d7b7bfa827e4167aa6f8c806c5c743ec648d30e9e82cf5efea0c1b05adb7dd41492afe10bc6ba4a4f68df7f58fdd875ec13f21744cbfac208c3f4a8bf542fa71fd63ffe09c50562831bc3dde08230fd28768c3ec68bf5849385c9c1836171b0e6d8536c45e2e058e1fac7ffc2c5a0c2d0a7b858fc2a4add74f6fac7ffd95ea0c6f0b128208c2ef2a5f50a7b82f1573e9a5f5eeba8e7b50beb1f6304d19234b73eb0c010ea487ffc29ee0b2d0b30858fc179ea99969ba87e94128e1d4705a38306c12361d1b0b3d8249c2db60a7b0fb18768da40a15f90b8294f4c2c32089905788cbbc12821629044887c44184216a9108072bd63ffe1df904e2ab3d4184a15250f77853dc165aab757e7ac30543c2a0b1511db8b82ce6fdacf58bbcbd3d4e002d8f4fa7ac20043ffe14f755ba85984182a1e1532f388edc4d56ef68ec7ac7ffdbaea39ed44ec858fc2e3a1fff0bbc8798591c2e2110f7787c243aba0b3d57bab7dd6392a22f1191ca7f035eeb2f493da387ffd56ea15256ebaabde42c7e0b5b0bbc879841836e2110fdd875eddfc21eeed5bac7ffc29ee166166ba7cdd63a928db90b7174dd61636a1210b8d85d1d5331c375e3e0af5d504422e2adebaf25d42e39dd75caccaa6642e8eed991342735d62ef2c0a8c6bac7ffc297e95750a96853db2aeb1fff0a92a25d5e2ea1c9504ca9afdceebaa97535c9b45d352eb1fff5f3a725d614fa1d5cc4bac7e55e2eb91750fffb45d6105a0bbec8bac7ffdbceaa79954cc85d1ddb32) (ReplayFast.packedGroup 6 0x8810608828442e2e169744968239c39ce1e330bbc820c410e60c730539859cc29660ab30f59856cc155608eb05f5827ac2ed614ab6d3667b766192171cf76ec20042a921d490b8e85de592bac4dd064082a0439620ab10a9b852dc3d6e1f5705ab878cd32ba1d0905c4858a42da21d5d44d68740c15520979744c825b43d322c250af6874742e561f2b0a5982acc10960aab0475827ad8a5a0a44e26efa3743c6616ff05ff8577c3c9ef0ecf46ec2004163a171d6dae8795412aa15550fce82d7c2d5eb9693fc08754417a2cf5d2ed0af2b47e9249c0e7aec55243a921d090b14878a43d920a9944d6873cc157214b30f7eac4b3b6bb1d490b8ea65743a120b892ce0858a4136a08d50eaea26b43a060aa9744c825b4584a15ed0e8e85cac3e5614ab0a5982acc2b6608b30e7985f2c2ce6326f5cae8e5bdd1b1b95d8427a35b417ed995daed0af2b4b38249c0e4aec535c181e0bef0ecfaecc43c66396f196a8baec1165815d860085c742dc60c2104c0858d42e12daed7176b29742d2a15950f8a85995383a2f4968968564c16b6081d060d875742b4e2c24e52ec552415c6b59d0a6285494104a945d782e85c943e4a14a50ecf830bc12de1e330fb482de416a2171513809790c3a95945d8aa482b8c3f5a086d0a8b858dc391e1e5f0bbf85de43a5e1e330fb4885bbe0bb1f69058e82b8dfb3aa79d0ace876743efa1537059782bbc16f20b511c408722c151614b30559821cc3966396f061869e76163a0ae37f4e82e742f3a15430ea1852dc17fe1f2f0537827bc3c661d7904cc875955c3208454e568e5bbfb3b08010aa483044142216110bb38739c4e020b7918b76d6762e3a894d17a4b44b47416a4ad052ab7fa416b6175b060d8586c3aba08bb057d82e1c3e8e093b0f5d828e4eba6d01d0e5e85f33fd3b14c50a9282095cd3a1e33060a87854162a15df0f2787adccbcecdacf34ec2004163af89d04aa855543f3a1ed70b57858bc3ade0b7905a8826643aca290b1216bd094296608730ea5820c4489608910ed2a4bc4101a082b0615858ac15661eb305d982bcc29d60b7304c58c053f13bd89d0aabbf7b3b13b08010aa4a427419021cb1055887d5c40160b51190564277413af5acf04ef14744aeda09d840082c7417d217e90ffb82d452e3a27010b5485a2c3d660b730525830244015971d840087524163a171d2260826d43aba851d060d8206c2936179b0e6d82e1c13a216290ad085dc4397a5da105e685d6c3d1a161b0eed82aa41622a51d05f487fdc2ef20b5104188fbdc4e01a51d8ebc8becb8a3b1da511db614763a920b5b2ed085dc4e5a62ae6f48ef77b5623af11d0f12b6f03e23bc21d470e6c4762dc616950f8a85995383a2f4968968564c3a120b5b040e8306c2f3617db4910638763a92171d510eb487413921d094d0e8275411e25da1046d8746d9c519a1d86008250410361e1b060d8246cf77a2ae6e90ec3005f83abfed04a06887713b2c3ece10ec2095bfd2a4acfe0edc0042a4a0825460e670763a9216950532884342c518c1d8600b0fb57fda0941040d8286c3c367533060d8586c12361e3b0b5d874ec118e1cbb0a5385d641472d01d8b8e85b8c3aba0a99051a822e417fa93ecdff6c75242e3a16e304eab8fb418361cdb0a9d822ec3e8e1f270b1485d64147234010ec887574146a3d4304da8cc04180e161b0f5da104477e693ed864194503c7db171d04038832387db09471107bbbb3fbdb15f77636822bbbbdb0c010ea4859f4760209470ea385d1d3cea0c1b048d85c6c2d2a0b5b0b5d8201c3d0e0c270b6d872ec16360a3904a08275411e25da10e84858a43b221cb91df98560c14461eb5056687933dddb0c0104a382d1c2e8e0c1b0e8d85c6c16b61e8704238309c2d0e0b1b2ad082503b5dbc2ed7176942842e3a15b504dab43b43aba09e5056891e83c5db9e750b4a9bd0385db1d490b718ec04128e15470ea3a79d41836161b048d85a542b360b5b0f1d85aec3fb616db0a5397684153217710428858a415720ad11bac98903e1dbd4b556d66c3b62b1e9c6ce876c75242e3a16e365b68306c2b360b5b0f1d85aecbb42d12d054c85dc42d2a162904289bd0415b609db055c875742c36171b064182ff43ab208c705539450396db1d490b8e8736c2b760b8705238251c3e8e1f270b148757468020a650e81875654d5ab6d12410635b72adad4b5573a8793d5b59956d8b31877150ada158f6468615b610020b1d61d68209534da0c1b05ad976842be2c26d0e7982bcc2de61ef30a5982acc3d660bb3048585cac3ad61eeb062585fac3d5616eb5d36857a43bd217e90ffb85de43db2096305226e9b71b5ada6dac49beda334db0c010ea48206c39b609470f938569c1282162904ea87645fb59c26d8af8ab1b304db1fff0eff854946856868cce36e51b5d8db1779147f6b1b63ffee46d7c368563c29fec8d14a36eb9d43dfde46d8fff8313c2bfec8d171967e1b6100215490ea482c743ffef5ad0af4877a42fd2178f0ffb873642ef2c3ad0a928793dd75a1ed90f5e94285f75a1ec90f14858a439b616db060d8246c16b61e8704238309d1d59fbad8ea882d943f0a33431c857aeb61216150b0a5982acc109608eb0bc58291465fe1e630b0270eb64d0a3b013d807f6b67602340121209ec04112a7440d6d6c5de59b5bdfc52088636b791a21deefad6f2345a96a17791e2f8897c8221a5ad8b9587cac115614b3055987acc155608eb04f5b14b53a5989ad860085c743b220941050d82c6c2c36171b0bc385d1c76021d5d2ce08740c83421d390fc163ab618021e1b05438751c12823b012ad069ab63a92171d0b718736c2b760b8705238251c3e8e1f270b14875746802159305328756417fa48210fc1822547fc1bcad8bb8823c4c4659cadca96872cbd95b3b0148589dd74132a9e74fa56c5ba42a1aa4ad043fa6cb59c41a4ad9837a79d476023e28fc56eb9d4172db8ad9d058d004180214a725ae8246c2d822d84f856c7f343c5abb2d052485afc3b4208f1679682f841842)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14feebc1c5c5c2a6e8182f3c1c5ed53b05a7838f33a24b38f072b2543c1c2c6d9b06171b44de76e0f5cea16becdc1eb9d4136deb838b8e85575c659cb838512a3af5bb32f20317f9994cb27071e0d3e10ba8834707154d485e70e0e3d128cbcc1c1c5cb4145a2f6f0fbbb5c0b3b0714c5048ab5a0b5b071e2577417360ea72adf98c6c1c22cc72ddf5838b56b960d4959d583c2c1a2345cb072b25337ea5a64c92585838bca85a5489faa9837e129924c5649a9839d8099bf4128e1747060d85c6c16b615db040382c6d38d181838fb485de42a9294857cb28e5bbdd07097d0af0908858f82d1bd13ffb6af3ad070bc50fff87f35c50609e90f338315c2c1e1e0f0a8785a3c3d1e0b8f0fc78293c2c9eb6bd4941ef9359a59e2838fffad20d31060b250f738735c141e1fef058f82a7c133eb6bd7a41eb9d4173db4838fff8204410ce096704f385f9c162e0a9704cbadaf5f15998838fffbbc0c13fe1c970f9b822dc2f1e1c9f0a6f879fc12fe14ff5101877fc138af87d0616a700bde0717c57d816bc0e17ce09d7048785fbc3dbee7fceb81c83bc51de4a494398831dc39eee7fcfd81edff5700684034496b8cb528dad7fd573a87adc2dee15df0eef826dc3efebd030616adbf5ba05bd038e6ca840bba07153f0e6c82b15d67a1def4901bc80d4206154d041685afc29e29b2d608187684dafa1cb50ef693b941036151b0e8e8306c3a36096d0f4385a1c6b09a103d3fe821fb820716bf0a7889a145fe6a803060d8206c39b61f271178bc3a46802175b0fad8586c123616c70be3b680c2a9af6fced01e280c15caf0030fd28319595798a039d81822bbe407ec591d80a42c59ff9920384f0bd2b3c407ae750f5b6880e3ffe09ff0e4b85e3c393e14df5b5e6700e3ffe15ff045b87e3c153e1cdf04bf853fc3bfe163f0a7ba1e6418dd84038fffa000bf007ae750aef6e00e3ffe09e90bc7ab9d43c9da80385ada698416125da0f801e3af416b61f5b060d8246c3e4e15fb22ee6000e2c1e1c9f573a8767bbffb0c010fff85905f15a0a96e7fec7254132a775cfbfec76b504d9b7fdd73a85dfbaffbae7505ff65ff75cea16fef3fec78cde379a7fd8f4487f342e3a1dd10fb485de5edfa0c550e4a826543f2a08e911789dd7439b60adb0b6d8306c2c36091b05ad82dec2f0e1e1b063d82a1d1dfadf797e14b27f43c5a68930b5fbaaf5d67a1e6f04fcaf5a43e120b4504318757393fb153f1592aaaf42d7e1f0d0ab6b55549dcab77d0562874743bde15ed0f84936842b9a16351b1c63bf63cc28fc4fb7ef5bf56dfb08f9041775bf618029cfd0b5fbc3b52efa1e61054a8d005627adf7904538529cd126161b048d82dec18f6c859759e879bc13f2bd690f84855143e42b8acce7ec55b43c5a8fc5040085524163a0ae36fbcbf0a59b5a3c5f2772b5554ec0a0873063987474142a0ac50a5982acc17da08b30fd9855cc39e615f30e6585f2c13d60913050487b254782e3c1042e87a046f1e4ff8dbbefacf58d321e6ecbbec5235e4faf0ed059a87985bef268930417b8df43e2a1fa50532859953cfa1e6f6896b4af57ad1e37de1be853c5eb21c37d8f37af5a43e12857d0e6d87b6c18361d1b05ad87bec15760a49052a85dc411e20ae5051c8ab9b0afb16e36b708292496ba0b5b0bad87d6c1836161b048d822ec3f761d7b0afd8b02c14aa1593057282ff414728410cf3ec30042dc61f150fd2829942cca1e6f5eb487c253dc2fee104788306c2d360b5b05f087c853f82f0ad048d87e8cb0c1f27d8562bacf43bde14f10f848292496ba0b5b0bad87d6c1836161b048d8736c2fb60b870b6387c1c2f8ef0ed059a8798539221fa5662c7e1f63ffe15ff054b8737c177eddbd0a7b87ab43ed2b07d860087ffd537a0a950aca831549da61f2704538529d257a0c1b0b0d8246c3b420b5b0b3d82fec16f61e1b063d8ac95ca5a17790f16852fdbef2689371de8208cc4ae14f10eea825041142db30f1dec7ffc18de09f904e29b85dc4221eeeeedec7ffc2ed20bc50fe6aa6f42b2a0b2d7296859842ef2152d7cac852fc18de9b7140586e6f79f9a1f7eecdec7a3c12fee9bdd73a87dfb537b868d46ba726f614a20830c4dec5d1c7601f1bd8e96824b5d1a1d1bdc0de831549486764310c78f493037b31cb1f148201c2c0e0c1b0e8d8206c11b6af78c75ec289429e20948db5ec5f143a5a0a2d635e79af62d8e17c7655e71af6125aa8d0c35ec53c4f5c21f15729876af6cb8208f14f307aaf629e2df50d55efb2b54479cabd8b8e875742dc63bab0ac974af64b02fee0c95ec7c9c5c1a2238d15ec30043a9215f12ed085dc411e2162904a085aa418420c08c65ec2cd5217a0b7d0f8b874dc2b1e1f1f0baf829fc15fef0bd0ebc87da416a23d651b1a88a2c4215f0bd8fb4ac3b43c66946cc85ed6885447ae43d589eb3c65d67a17790fb4a1cf43ba21d676e9ea51742c5e0b2f0f97830bc2bee08af0aabaf4f30e7b16b90ae7a51743acec95d659e7acf62f8a09c50f3772cf62f9ee33d38008795c3dee08cf12f978cf6298a1e570f7b8233c105ebd3d8f19b2343ba7b50a16a9e85314104a1f695dee8759d92baea3cea9ec30042e3a26854468b44b4f5420b5b04c0858d42e120c1b689e87c543aba1d03365e6c4f62f2a3a0ae89ec75242e3a50a104da875743a061d594b1e822548f4298212fbe82b441836162905ad85dc4bb41963de8969aa843eb60c1b048d9a184857a0aed0bb8a8083d47b1e570f7b85f3c119e1d4f0ae7bc3b4138a1e331bef688f62e3a0c5505ca85ba445e2268517f9a234439b6260d3d508306c2c6a1709704c826d3c87bc43d0a86a3a63887b0c0140aeba4742d72c3ad0a6285e54112a16950a9282095443a50a14f6e8250410360a1b0f0d8306c2c36091b05ad8576c3c7616bb0ee387e6c3b7617870ed385b6c3ed2bbdd66ee85b9dddb9bbdd8aa482b8c3f5a086d0a8b858dc391e1e5f063f855fc2efe177905d7853bc3c661d1d0b95822ac29661eb30459a0cb39bbb08010aa4bbb743e02) (ReplayFast.packedGroup 6 0xb9130f06a184c111e93130ed09589326278723655187af47602e4130f6c8251c3a8e174705128209412160c1b048d85c6c17ee1ff70a5982d6c2db60b1b6309baeb3722786130447a244ccdfa2b253a9987bdb1227d8c34391a2344144a082505fba8e0c3fee1ebd1d8087b64128e1d470ba38242dd75a0c1b048d85c6c29660b5b0b6d82c6d8c271573515e6184e145a8722fd09c20042a920c810540852c439620ab10a5bb604be42708010aa487ffdb18608b10a58872c415620867062b8735c13ae1e370e9b87cdc396e1fd76209823e43cad9413934288bd3c8273b01337e89a13882787230e9685cb417aed813c391878cc2f2e15ad73c1a1c8c145a0c3756c1b004c3c1adc596ac17004fb18683e315928206c14361e1b0a8d8306c2c36091b0e8d82d6c3df60b7b0b6d8529c14f622f11a00a6f8d3e460b56cdf1c77e5e7c61f570412b02643cadf3e3c391a378cb1260aab70f1852cc17168ee2c1f1f2a8c3d7a3b01134282894104a0b570faba378e163a87230f19b5b8d25c614b305c585cac3ad68ee370f1821742f320b2305228312c14960ab30f59853ac3fd6b368f0f1c2b8d0e4616ab0f5582acc3d660c4b0e758244c2eca1d23062263b8f0e461da5056187813adc787230f1985b0c1232a5ad048282e2c2f161f8b0a5982acc3d660aab047582fac16d615eb7db464b8e163a8723042582aac10ba1799059182913b9c70b1d0571ad38c2b3a177d047e8584d0305b4e3840082c7590c61e5504aa855543aaa1fef0f2f82b7c2a021c9d04ceb318c3ed2d0e31bb7a1c8ba1c71e890ad6b630d0e461e3373c1873642ef28f6305168d36414be0a25485e63d8f0e461e331d808251c2a8e1d470ba389a141836161b048d85c6c172a08950b4a8289416b616bb0fed85b6c163616af5cb4a1c8c145a0a5f057187ffdb18608cf5331852cc3ce60b8b05e587ead12c6157504ba82c4411221efd0afe82e4c3ce20ab90ed2858642a0989638aa487ffc3eda176d0f0e857f43aea0bd10406820ac18560a2b055987acc2b660af30a7582dcc1016ac250f64a8af43b51a6638ab9873cc3f9608eb515eaa98c3edaac2544586a98f0e461e334931820343a3a0bd11e9c6498e2a921d490af685fb43d921e290448858a46fee1d0964de825a398c71da10fb4a1c8c3c66e78343918598c3c661cd917b785cb42ef266fd1a6c8289572d216aee431c552415c6872356d187eb410da0b1f0fb485cb500c787230b3182ddc2b5aa7a30f06b1e0db8b2cb8349c182ebc76021dc576d189a134f4787230f19a760da7461da10bbc874742e5614ab0a59856cc1166167350a274e8f07468723051687afd5b06caa2c1d1e1c8c2cc63b01134282895db4708255dee6b68e163a0ae373918250c2a86099f665187da50e4616630f19b9e0c39b217796391873dc2b5abea30f5e8ec04cdfa1d631342875ac144a14b30537a360d75d1bea3ec61a1c8c145a17bf655187684564a081b0f0d8306c12360b5b0f7d85b6c294e22f11a00a7c8d354787230f19ab86414ddcaa3ec61b0e0d447ab13d0a78828951d7ae5311342a4af42eb61f5b0fd2831942c36091b735e7328f0e4616630f1987b543c1a87830fb4a028c3d7ae0b1227e85f142ef21d630eb5852cc1166396f6391873dc2b5a22f163c1b2e0d8dd20a6ec051e1c8c2cc67c212649a9ac33e470a25435e7bc8e2f5a1d170f1b82a3c3a3e095f0b3f82dfdce4787230f19adaf38e47172d4391c7ffd44461e890bb4a100dbffab80353c1b66f43ffed8c305e2bf88c13fe15ff0f9b822dc3f1e0a9f0a6f8737c3cfe08ff0a7f852fc3bfe812304d6aa6f4186617952769874cc3e4e14a7060d8246c124e1d4754cc859842ef2f95906378208c11c6162d690282efb02470b2d72967f88fb186eb8363118315c3c1e150f0b478763c171e0a4f04a787c3dfcb209ad49417188fb186f7837101adff5affaf4837c01a5ff5b706ae750eef85984165ad8c34582a13c344479f430ea487ffdb186f3c304ff857fc152e1f37045b85e3c3f1e1c9f054f8537c39be1e7f04bf823fc29fe14bf0eff853dc2a4a1dad0fb4aa6f5effa0a950aca831549da61da10f938229c294e0aa7060d8586c1236171b05ad8576c16f61e1b063d8276c564a163f0bbc830b4177eb07d60b0858a43a120a490a78b9be5c779f3c3f761a270c3b3e17ff0fbf85dfc17fe1eb70b7f87bfc2bbe0b9f0eef826dc129e0b970f2785bdc39b21f690f3085de4185a17b574f2b7de54206e7833449820957ad234cac4e1f630c2e669ec367e68783c171e164f0f87876dc2a4a1dad5f26ad4b33d871e8f5cde7bb0f1986cfcd0ecf85dfc17fe1eb70b7f8577c3c9e1f690bbcaeb0c2a2ae782dd61f630d9986396f458290445f8524ee5758c821cc18e6d4b50a5982acc3bda1cf30f25874743eda176d561285e94cbcdccc3ec61ac5531987d8c30f0787a3c171e164f04a787c3d10b20b0f0edb856b55f05d8c38a4687f34125a082d0f16854b53e86ff437061a810d9f99e0c38fff85e3c393e08ff57a17fd0e3b3e16ff0f27abd0b3e871e670fb4a24b35e870801058e87ffda686165504aa855543aaa17e70aeb8543c3fde1e5f04af85d7c29be0adf0b6f8577c2ceee0a90bcf74d0e3ffec5430aff82a5c116e1f8f054f8737c12fe14ff0eff858fc29ee0bbf0a92a55d418aa4ed30a53a42652579c543d021ae50c3ed2e202dca1c7da5bffaeb835bfeba6f53706d7fd4a36bd20d5ceae52d1daa8777c10feb6fd0e6cad90c182a1e150a8a82c54458a23b71cb7bf0a36c8796430a62ae10b2c871cd95c2182094144a34cb0ef785de5d486396f7d4c7a90e2a920ae3045985acc136614b30f59856cc13e61d4b049585cac3dd616f30e75878ac704af8430bb282d9412261ec912928570c484a16716414859d42d19f843f42185c537087a7fd0f06b7165eb05e84385718209469961def0ed2b827412261fed0ab68747340871e0f0f4782e3c2c9e094f442c82c3c3b6eaf838b3e854957c9ac12cfbc1c7ffd28da))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb3f792987f7b82a7093773916054e3ffed8c343918598db4a61d2d04f48259c14ae0a0f05478563c2f1e0c4f0b878a3bde0a61d0efd29f694de4a60c1eed29c59542abe1f5f4391828b55e068722f929c552415c6a8530b9287c94114a16e70a6b8303c17de171f0b4fb314c3ed28c52e629c5f150e458c53c39187f342e5a0c7743918598c3c661779196ab25743a96e4130a59a360ce125a853f829a1c8c2cc68382f829c7a242b5ae9930abc87e5410aa14950f4a8765429f208f90fbcb904d4b261ef76bc9a1c8c2cc6945cebc9c759c163a0ae34391bd64c173a1d430a5b87cbc3ed217c54a09a1c8c3b422b254d51a6764103614f104398306c29660b5b0425829242be20a2d100585efc3e1209eefac9c2004163a74eb739187da5e425a593858e82b8c2b3a1d9d0bbe823f42c26d782f4c9c2c7563261d9d0b8b854ddb9c5b1938fb48552415c69e930fd6821b42a2e16370e478797d00c59e938400855250e46fa135b8987c0411020c110508878442d2e1601678985f142ef2b29363c1878352706dc597209a160dee25b293c391828b410621e170439831cc14e616730a5982acc3d6615b30555823ac17d61ccb0be5827ac3a16176b0a559624c163ad8c34391bfc4dc826caa30ed08f67c2bb24ea53c52873742aea085d0bb6878f4187a3738ff89e1c8c3c660a2504128239df6d21ce6e789e1c8d5b06f71385168785b6e270801058ead38c2d0215e90ef485fa4109e87230e6c85f142ef2) (ReplayFast.packedGroup 3 0xbb52e569e0b4d39a61e67062b8543c149ef952f169c790c396e16df65a960b4e3e2e1d370baf82bfdf2a59cd3ec61a1c8c2cc6da530e96bbc8da1a6f8d365a98575c10be2f6f782985e7bf1a7d8c34391b694c3a5a172d779182adc397e1cf77829878fba1a7d8c343918598db4a61d2d7791822c43fae8731782982f5bdea7d8c34391b694c3a5aef2305be8225c166e1d8f044f873fc3e7ef253061f6ed4f0e461e3365a982044162eb6bce5a9f630d0e46da530e96bbc8ddaa61ee70b6b8783c293e159f0f0f8287c768eb4e2f6a9f630d0e46da530e96bbc8df2a61fa70f3387c5c3d2e0a1779298205bf2a7d9530b47b9c8bb2a7c15354a9875fdce45a953f391b630d0e46da530e96bbc8c14fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x160f0f8f8727c3d3efa530b0f67b4e3ffe81537369827fc392e1f370a6f879fc11fee722f369fbd4d35a6dad3043385f9c132ebb52ed69f8b4d95a59ad38e6b87fbc133e) (ReplayFast.packedGroup 0 0x3ffed8c34391874b5de469ed305928279c15ae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| pos 114) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 24 (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| pos 114)) (b8 : f 8 = true) (b20 : f 20 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b40 : f 40 = false) (b44 : f 44 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b114 : f 114 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 44, 65, 77, 79, 80, 89, 97, 193, 206, 228] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| pos 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 80 ||| 2 ^ 89 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 228).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h80 : (2 ^ 80 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h89 : (2 ^ 89 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h228 : (2 ^ 228 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h44, h65, h77, h79, h80, h89, h97, h193, h206, h228]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 80/2=40 by decide, show 80%2=0 by decide] at ek; simp [b40] at ek
  · rw [show 89/2=44 by decide, show 89%2=1 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b40 : CertH5.Sinz.extAssign p w 40 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (40 : Nat) = CertH5.slot 39 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, true, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b44 : CertH5.Sinz.extAssign p w 44 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b32 b38 b39 b40 b44 b48 b96 b103 b114
