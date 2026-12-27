import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 118480929112868742923075716)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 1187857)) (.fork (leaf 18143082831885) (.fork (leaf 44531361898509) (leaf 44532435656719)))) (.fork (.fork (leaf 44532435656717) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832446984199) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118209782161559))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 101715094446217))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 132504104607919) (leaf 132504104607917)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 1499191))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 56630151012359)) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 137221566992414602499211398))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (leaf 128106595147913)) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132727140421))) (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 100344827939109294114947140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131406606491847)) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 1712209))) (.fork (leaf 44535523155985) (.fork (leaf 44535388905489) (leaf 123709085573321)))))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 132506252353743)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400518164) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426915254343) (leaf 65426915254295)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890896033) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930162520101) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 70926621122649)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905641238713)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023824991) (.fork (leaf 69827243728959) (leaf 69827243663455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4309255) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4358455)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4211071)) (.fork (leaf 4227457) (.fork (leaf 4325761) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4473317))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 113263120072776)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff313818950c4f0e25903a501da41e3e07d003f5625f87ff189c0c4a8074e076d83c9c0faa0fdbc4d30ffe07ff81f010f8ae256712ca13970de43ff81ffe625f07fb83fb80fe8d77f452d82978139f7b021ffe6256712c813941fcc0feab5dd6256466f81397115d891cc4a689cfc3790fff077d03bd81dce077603aa01cd41dfc077c47778337c139f76f61ffe047004e7988b173628cdf07f303f9c1fd40feb03a503a580ed2076a078f81e400f8007c103e801f440fd40fd62d9403eed0b2c5d3e42b75d42aea53887cc38e8b36074701d201d9e078e07bf83f7c1dec89572269dfb582002297c09d26204710518840c42c8816078d61f1adee22b6c0ae205722a439883ea4c41ee70ea54e78c3b28fd707ef12f607e34100111ee880f020401214090d879e0800e1fa2dee22b6c0ae205722a439524908100e97b6dd04ac073701ce01d5e0786078d81e541dced8d2bf6b61d430f3a12b01cdc0738075781e181e36079530de8ee78200223ddb7b88adb02b8815c8a90e61d9421a03a5c1d3e0e87633634fc439d5526196285d426d9eb4ed47e7c14181cf60e7e03af01e141e1c0f7e03e103e381f1e077643ccb6932fdad81cd0a0c0e7b073f01d781e1c0f7e07c781dd912ae0595bf6b047004a783ff81ffe61ae03a703b6c1e4e07c507ed81fd1ba5c6073452dd77f8200223dd1ffe619644078102010ce04340242812180e948e97074f8226919be5fb2467ba33e909d20671033a01ce90d620d1bc22d05b9463fa3ffcc2ea85be05bf02f5c0c8c0c8e074d03b580ed8079207c383e9c1fb407f807f32337cc0e68a5f027483cfd08786177456d815b815bc07e543ef22c9dcf34907cb88811421ffe616e07f501da41e3e07c003e843f38200223dd0b728cdf30739855112b604ae04af01d580f0a0b7a3039a13a40f02df750264a10f00d188d1a4338833981a0e5f73469301106fc2c10010b72e12845330299c0a68053503a103afc0ec2078903dc83dd80f9c0fa607d703ebcc0e68a5f027483cd90878613203ed384e40f988571c271056ea8dd0564309a03e5915bd21ae153c0b2f6e6f612b2fe7964fcb2485c3543e622c5adf6c2b6c0ae2593f0f990400447bb845508a408a6048383b78c0e684e903aca10f008e28cff4341219c40cea06b103470f7a44cbce584c0e684e9308318424af68610b2a2c83d180f05840e183c0796c1e75dd6460f01e5b076c1fe40f40ddd6a8b360ed2bda183cca8b258cd43ad01e780f340f372ac401e710ae40b2f240b36b640adc3cea0ee007c803ec01fc0bfe285941ff75dd643a881dc00f9007d803f85feb847ba31fd166c0b3702ce02ce81676074803b303b3c1e34078e07bf83e6c1f3c07ec07ef03f7c11fe04823063a297c09d258c0479db24ec08785a4c16bc011418b200ade7ec960bc458b1830c164e1f7215bc60c002ca07f1b05f1829044fd13006e3726c2c13660a603ee215c8b5b20fc642b7182a011cead78467ba19f10ce20ce6033801aa40d5043d602b0221d9b5e433fd6d6a1a0615bc609e467ba33e90ce20674033803519cb241141113e88766ef505b9704422b780b2007f16c6c03f1982be36b71b592227d0ce2044003460353c6e20414b45bb07b1426641f710ae45ad9058d81fc58d2cb67b02f4979b45f7a58c3452b01410bce486c4070f01c806dae05b8569b1796ef39c16e518fe8ffe3006a2dec0b7c0b7e05eb817b017b40bdb074b83a681dac076c03c903e1c1f4e0fda07f721fe00b78601242380253cc06c8b16302a81f790ae5814615bc059029f2180ac3fd410010fbcdad903f2a15b871ba5c7c1e462e27c19ee867c467d219c419cc0674033801aa00d02551403fd217a4b1868a0604cba13310f6a84c177e1601803fd38078c0622f98c05b057102b901f95a7c81f7ac054d3e42c6c07e583ef36b640bd207e56c61af231140c0504067d21ed51eac8674b5630adb02b702b785f3043866d6c87e5adfba2b6c0adc0ade03f2b7dd03ef43be93ea25fb542cc16f903ef416e51ffc5fe445bf81700183c0e9f03a883b780ee0079603e401f600fe007f907fbb7fe5162c5ff12fdb0efeaffa83bf912ae5a53bf6b047004a797fc5bfd6be62b9608adb02b702b781f9edad90fc155e91e4603f3d0ae25fe5456f3ab9afba07e08200216e51ffc5fb245330299c0a6805c103a001d081d7e076103c483dd80f9c0fa603eaa3ebcbf925fcb456d815b815bc07cc6fba0f96ac671774c7cb42c58bf6e847004a797ef40fb4d9615b3d82b6c0adc0ade1cf307cc82c803e59b2c2857202b716b643e643bbd12ae5c0b654982b6ea77410010b728ffe2fb7212b012b604ae04af039b80e700756075781e180f100f1b03c883c9d0f2a5f9d456d815c6a3fd7e1d162c5f884264a346919cc0d262fba83c5d512028842fc617dfc6d10878142f9010f02695098021300f2f42c8078aae058ee7afc217008773ce280487c253cbef0078a456f17df8264d6ac8307423dd0d1c9f7b56b8a19d409389996153c5f74078ba15baa3f42c9ed6cc3ff81a4e0d6e026e3692c4ddc100111ee8ffe2f87a219810ce0434021b0399c1cde073e03a083a3c0e98074e43a8011f8be585f400743b7d5d0adc0b27872f0b272d6c8e2fd19ee8cfa4338819d00d620d1b2fa081cd5129e5f420753217a46cf64ac44503014100e78c9791cef0b1bbe5b09579d010ade2f9703a99be768b16be3338bf433e233980d505f3103a2b7c440e6a89570282ce1194480a21084c0b3c60b185ad8717f0adb2336215c81d0eb8bf467ba33e90ce20674035481ac41a360d4602dca265d150c0ace42a8a2ed8cb54e2fd19ee8cfa4338819d00d620d1b06a35eef84a78e879d174100111ee8ffe2f602114408a408a6039a03ab81d760760076703b5c1db68edf2f6697ba115b6057102b903b19bdd4894f0238a33fd0d048671033a81ac40d1c0d47058d016e50aa48aa65df30e78c2e141d5112af53babd9c847004a797b781d8cc0544238a1a050ce80cfa5af10471467fa1a090ce20675035881a38bd9e07725b3d93845140c050403ae325e475b41642d4c5702c3aa42c58bd8a0b27076322b78b7d084702d4c427d856d815c81d8cc48a6d4a2f2982dd219011ffc5dbd42380253cbd2c86120613019400ca2075203b881ff1bd5a8adb02b9172c1bd541f86bd50deaa2eeb2f97856f17212bc0572c10adc0ade03f421f85bd4285e9bd3f5e9e031e177583ff411f11c9e872943620363c1b6c071016bb49c987ff17754b9608adb02b702b78b5005dd62f2183f390e8c078c07cd01d94744887e943df03f1c0bd240572c61a29580a085459079d2bef4bcda5aca2f2d979c90d880e1e0390016e15a6c05a6bccd0e26072b8be991c8c86c9b1b90dff4380a1b101b1e0e26072b81c897d34369c1c3c5de0446382dbd0b70dab02c65a13391cb686c90dd1040142dd2103014fc0aae42aca20dcbc9a86c4070f01c80b5600c1b42f028a582dd237ec1c4c0e5702a72be990bc00e464805a1b26cb2410051ffc5e35420a81ce40eb00f0f078f01e511e2c879854480a2100bd2dc7a1ffc5e2d07dfa3ee81ef40f971f76afac83f1411f10c80d8bf5f83178690b3c07f25c232b4c50bd2052e0388a402d0d920bfb07231516423f4ad360f3d0401423e211247e1085e92f08a24781034081f6027047c4320377750a140a16028603af80914064c2a2c8d9ec0f34bf034282177e4647a5def42dd237fd0e0286c406c7838980e44e7ee080285ba42a602a684c6486c406c383898082cb20c17370401455b81561155c8a7e029f177810d880d87070301c141c4c0416455b010a11ea41b381b8c06e9440d040142248dcdd50b6284f040d8104142842c6eee942c58bba4be620ae570d672ec5dcb43382339d0ce20674035d5ab3aee1a19c41a0e0d7a1cb6aac341a0cd963933d0cff035d0e5b51a1c8cee06bfda99aea8b6fa00802847c6ea122b6c0adc0ade2eb6a2098104e086e0437810e00872091e048f83a6c0ea4081a039b21d110e8c89571061176841d4e85e97e1f4a05249d975c8bb1c5d9145ff02fecbb260e766dd116e5d0b9c285848fd169a9db5adb61d1f4306d201685a548db05b9443b021dc08985a6e6d3f0b0a00ce22b0d03461267956b6aa4c44cba13310ce48ce744bf82e7c19cc06740836818d90d14069406b781a400b02bd56179e109842f2847e82d349476bac65d6103aa83bfc1df60778077b83bb80ef2b7370ef507582e0587748200a11f112ae5c0b420a0246c091c0eda03b883b1d0ecaa1634723291b50d9207112d350ffe074f01db80efc85952ea122b6ee1643ffc1fcc0fea03a501da41e3e07c003e85af087ff97304ba2e5d35ba090fff052f014c47362be836d9403969b50a20541f770ffe2e9681db80efc8fce44ab9548514bd5dfe08f88cdf2e932246c1db407712337dd1eae8d1748912ae57f3ba3b0efb077701de90ae25bdcb49509572e05b5fb2d42c3bfd0fd08571b8170ffe07ff81590ba128c1e03b881ff11fd68eff466f8e27cb816857226bf07e187ff9740514bc577f466f83fa8713e5cb5b1850ffe2e71973a0b9a6d8c26e7c21f201ddc8957b9915cf544ab83bf8e91d73ccb6d0747e0ae45cea6e7721dc00fe153bab9d654ee66c70fbaa6c70ec7877f136383bcc3ffc0eb0079043ba33cbae05c3ffc094a2ee94683a1a150ce20674034603598b9a8dcd043ac01e410ee8cf2eb64f0ffe07fb81df99c9f5dfe1ffe5c0d43b801f200fe00fea477f353badb4411f11ffe0490075f01f051ddccd8eaf39047c47ff03ffc123c0e96474d83a790ea20752066f8e27cb968c9415dd31d1f03a3215c4b7b968b208e0094f2e2ba18d0b9548751ab0f58c26e532297819bf5dfe0c80dc9d460f019400ca25c8403f0ae6d8abd41fa20c80dc944329032980ff25c8407df2e6d8abd41f9a1ffc5c8b43f721fc0b9080fba42b90a254abd43f1e1ffc5c7e07fb81db80f2807c603eb5c8382c85beb87ff15c41ac9e25891e460fceae3ca1f22ac3c341d0ce20cf779195c691c4f921a8b8e8564cb8df05b9463fa307c0c205c6e2af55c37820021640b49e8c6f6cf30552852f8296c09d25c5d1c25157a8b50a5c60653b0f9aad428fbb5512aa54a0b20486a02a922a9914ee1de58fc70ffe07ff8e6c4902c8c1e03a881dc00f9007d803f801fe41fee8fea6e20a13a40f44843c15162907c19ee8671033829439c4f970e9b876857107e7ae831e46566bed1641f81b86e8572b35f5a852cd85a2c87ff170a81fee07d52bb403ff8b7d60fbf65ef297087ff1702c3bf5701cb824894f2e0d970700fd00fcf03df01f98b83c5a4a4274a95085938e6507dbd6b45e46410010b728a67029a014d40808080e03e6365396bc57029b7e85be82e0583bfa5ef4747d9c12ad6e12af6c9e0f1859db42ca877a82b217004b7b85c020777dbf184abdb508200216e5129e5bf54533814d00f9c486a02a816fd87cb557a5d5cc2c9d43a56b45d5cc3bbd12ae5be8b64f0eff077d83bb8b7d1692a50fa0f16b7d3389f24355646a53b4861adf296f8db7c9698a892a8adeb4c15be1454f4493adef21f7915bd6966b4a88595b65b0fff02728297c14b604e92de596ee91d1e074903b403f591fb407f0077bb6c9d162c5b43b6cd040042dca3ffc14ce053403a001d081d7e076103dc83e6c0fa08eef6d93b6989162c0adeb19d5b88443301cd01cfc0748074d01d441cec843c2bda324ecb7445b97425b013310d188d1a4338833981a0e0d2617748fa41143eac320d628d665614219c40ce8094e050f81a480d3806be2462889a952621a311a348d1b4338833980ce80d0706bd034981a762ee915868ac3191ca226a1ffe5b7b2db8a30780ea00edf03b883e3c1fbe07f807f5a3bfdb6e56c9e1ffe0e6f075703c380f1c079043c901e585aeadb3db6cd5b562dae16db11d3e54590e750fff2db303fa8a8b23cfa0ee05b271dfd5b626daf216641ff72f72b6bcdb2743b8151643ad43bf8a8b21dd61ffe0e9703b603f991df4d8d0b64f0fff2da7a3a5c0ed80fe6477d21656d93c100111eedb1f2d9316ce9b66e8b162da22219c1d0ec5980e755a532d9e16cfcb67adb3e0f330f3b421e458aad94449383aca10f2247c3ffc1fd4074ab5e50400447bb6cb910ce0e9f0743a1ce915bc058c8b755b27077f03bd80eec075403bca2b7a4d8d2a4e790c11441cce075e076781dc01d8e8ade902d0401423e23ffc153c5ae32d7ca105008a2091b03af03b3c0ed48eda03b80e1880eaabf9543ad236b91b5e86d8436ca10f00d8806c606c781b241c4c071c038801c880e04109802dc36be9205820b358695aef0ecb0fff2d7aa3f9db5b63bee1ffe5aed07f501da40f8007eab5dd056e7e594944b1855a8a2d6d83bd80eec077807771124cb5b2580242b74e8d87ff8399c0e7c074103a521d300e6ac4959bfb095702cc57dc82b23737867ba33e90ce206740358835e81aed6a6619ee8cfa4338819d00ce00d070340b96d82dd21901b57286c403900db5d0c1c8c1b5a9422fb80bec06dc46dda363c1b2c071403974acd86db0395c5aec36e64388a1b26cc5c1afad4cca22c60dc1a06cb5c16e9156e0b2705b7a16e1b19685a5072ba39690d880d8f0385038dc0e400708038a02b9c21303a390307217e10a7c05d415f52b0d933d0ade2d4a1696cb5181d520b72894f023936a1d19fe86824683229d9ccfc255c952736860ea8da4e04abd7dc84a78bc3047343ff81ffe296016afae90c3fa43ff8b4c63fbe080088f746bda1af91afc8d7f4673019d00cea0cee034501a501ade0ce703488343ad334100111ee8670068381a241a3e0d2706b70205d121e84695eab0cdf5dcd0eef42cc0f96ad2f21654777d124db4b685950e6b5a5942ca8ee7a2451694089a65a532d290e6a9778c165477f4165472c3360a0b2a3bea139f271e1d8c85980ea9043c8b370a360bf90fff2d1621294094c094f0293014904582389f2d1f83faa40a560f5b478d7f30ee95a32023e368d5091c077003b2b2b55cf3d676d95260efe90290401423e2209c123e0751256ada178200a11f1b3c4d9e16d06a2098104e086e021c0247c0ea207466d0ea273c713f66de0e6c895704e7921a8b42cc9b02cefbeedabda23a9d84c08e26528ea1b100a2a0bee037489af8200b680d082a0f1e03cb168140ee88957afe709cf1c4fd9bcacffa1f601f34b18794ed59f543f80b4c51c3c86c4071310980213007f269d48fba82dca31fd139e389f2cf1b679c51204260084c12098b36e55882430a255c3bcc1dc2cee477940d748a77405b0fcfb37b59d8b3c109cfb18509cfb37b073644ab813651d455621cf3c1de912ae4da1afb90fff03a881dc00f2c07d803f803fa91f9eb68854420a2400be40c1b5359013987572c7e205fd82ff876d60cf7553721e890ce205a1021e01a94cd055621329d66c4b36e878c56872c616cb14b4394cb631852b4c0fbed0bd30e1a631c43880f7d047c43202e37479188cf7467d219c40ce80670033c8341c0d02598e428502858142e050c078781f200914064c20af83de9aa2807ca42f481f296cf63eb94282028180f4ad98c1ebd59702cc41d1fabe2b9d987230306db2f8183a0f2c04006a8a03fed6cf64ac444cba13310a080a0607ad2e54c7b7c190117dc05f6032a22fe80b748b9b48fd01c5116de8d8f05ad10a49e5bae8140fc085e92a8a0ffb82002239d08e888ce0232822d870d6205e0e23636a19dc1af2512a3c5a080085b945330299c0a68053503a101d840f120f7603e701f481f4c0fae07d781010101c58f944e7d943847ba33dd19f4d9234338819d0088406a90340815991274239eb2480f965cdb164643e6423dd18fe843c0228233dd0cf88cfb4338833980cea0d070354835e80d1006a8034f0e1f00ac085615c090e1d80c90b6c944938287c82e6866074750590b19d08f7467ba19f119f486710673019d0200c86a80340ba10847ba31fd110c530e444fa33dd0cf88cfa467da19c419cc0674033a81aa41af40cfe035401a040d3c0ace558682fdc0c90b812443b84019a89e093a05272239d08e28a1eaa2507da44e796314b1b20f965cdb015c80bd207cc65622e374a8aa0a06028203d7d0f4cbee6079b2bef4b1c20c1b42fc822180a30a29a0e408e46436201b241cae071102dc3632c5b7c2c6ac67415c4866ea884144802ff884c0306e1e5e85991dcf07fa42cc8efaa4350550a5ee227387a3c11f10c8085a502d30195116bc124612ae367b1ddf405795890fff07f53e8e87ef469687ff03fdc0ff80e9e03b701e500f8c07d603f703fb81fde0ffa6c1f01df9139e58ad2c27962b07e7414babbfc100511ee8ffe2c29a2b6c15bc1056084a89f8c1f7ea5ae12da35dfd140c050407b721eb108d058822c442108409825870420b21ac50d648d66441d019c419cc06740557233fc0cf4068502a158568859219c10cec867106770359ec3b41005105c087604b7022d8082c8471454d01a01155c8ce6029cba2082dca1a30718005c244b7825f8264c100511ee85b942dd2108409820416441d02ab90a84054c05cda17380b848c56028c027dd0d308699469b219c419cc0675067f81a1019ec04714427a116531e4100173c2840224b7b9b982b70e7850880577f47ff028180a080f6e43d622338139e04c11c6e8f23109928cf744b7ba408282d77f87ff01294094c094f0290814905dd28d07434221a150d0c86710673019d00cea0cf7034601a840d280d66034896090aefe8ffa4282877e8200a11f1afae57fc456d82b78b004d7db2bf996040afb88454022a8246c091c0eda03b883b1d1dcc85e983130401423e2209c123c091f074d81d480e888ea743a335ed10bd205050274be93877f83bb81df60778077b81dd1f8ed5fe41dfc0efa902957db2bf995fc10ea40771254987e8839c81d6095261e32afced7e82bf621d4640a52a4c9b428fc703df54ee83b84b7d823e2a580afc057dc448d8123873ce1d960e88d7b44274813650ab52a4e78943a680ed80fa7251487e582dca31fd0ac8056e2be4217b017b40bdb074d01db00f240fda03fc03be9a7c95e72af1257c1077f57a28220011a809820548109f57991c2515ee90ea4077103f0a15ca78dd5ec8af5284e92bda13c6d0ae552620ea254591ced047c448d812381db40ec747732fe550ae405e97df306406bd2a19481d375e72708c579c43a895164133408861c5fa137112fee8be9e36d4ee42b90f7a852d814a014ac05050503814080f300ee6075381f280ffc07f207fb03ed81ff654ee9bd74d7d460f01d440ee0079603e401fc01dfcd4ee9af705940ffd0ffe07ff83fdc0ff80e9e03b701e500f8a07c603ea81f581fb607ee07f703fbc0fe8d764458b0273c1ffc5769456f576587ff0e27c90d4564605938fbf855b957890c685710452d014c00a62066c066d953c91cae872c472d2396d0d8806c606c781b240d9c0dae0374837fc1c6e0706038f036380e2806e8038202ad809cc0ffe2b8e83f39ae3e8adb056f03efdae56077e44a78efdc080285ba47ff02adc09b204ce2b0801e857a668bef6b96817544c74a00a0b748ab74ad1040142dd24164aa3e08f652da21188082c8a9a1c95015b10bbc301e713e4672796f056e1c6e8e27cae2e894f249dbc8c87ff01df99b040fbf4874241649c4153fa1ffc567e2b7f21294129c094f02920bba50efcd5210342b3c851f9c8674056d8e3745ad20d6656b70ffe04e795a15ade48a5f02949591c1f7ed5eb07ff03f3952b958e61ffc0ab72b59a14b012ac2d7646db236dd0db88dba436201b181b1e06c9036701ba41bfe070606c701c500dd00704055b1561d15b6056e056f03f391f7ea5b4458d8e5d8ac20040142dd23ff8156e044903d0b5a60ac1c55f7421f013646e8c2b0c55508133811ce847447b7298d408c80459043d010590f5884d5454d010a812ec056c57ec373c87ff159211ffc0a9e2b5501e850878568642b2560f87ff02678ad108adb02b703f3992763746058d8e5d811ce84746b4c0233c5618889a422c041b6b4bc2c6eb28c23dd112c2b0c458d958e1aa2884744517819c119ce89260338819d00d3806be74750ffe1cdc957a87e743ff80efc8957254993c851f9c8adb3a3f0ffe055b95929094a052c052f8255c0952095616bb21df91b6c8db746dd21b100d8c06c9036701ba40e340706037401c10156c09cf07ff1592c1f9cd64f456d82b781f7ed61142dd21364099c340942e8817a90a9805de1207a15b10842043eabef08762b0638609c4f921a873728590ac8d056eab0f0ffe2b2183efd15bd4ed2aa480aa6453bc7e387ff02a78139e55eb07e72a580aa42894f2b15214a46e8c047c458d8e5d811ce846404678e180abeeaa855586210f81c3c8492036229a1823e23ff86e8c5612458d8e5d811ce847455508233c1edcb8601542aac311c3c87124249011640d880d9603d6236d81bee05125e850ffe03d0a10f0163715c20800840202dca2c6c119e08e7467fa1a010d048d065559819c419cc06750677035e81a2e068e035e0ac345ae684cc45cf8639858d957cd70c0441c1a0f0b1b1c300226919ee8cfa4338819d00ce1578e0add384a79188cf7467d219c40ce80670068381a06a8a43ff873620ffa6a94a2678ab4a077e44ab92a4c1f9c856e1cf0b36380880040042dca31fd1ffe55a6429301484148c05241774b5154713e0d07434221a150d0c8d0e4338833980ce806750677033dc1abc06c006ad81ae41aae069106bf8e2fd13344792426e2fa08130e0bf70212010980b848c57032422f9870280ae602c885848273558787ff0253c09b204e62ac22297cab1a558807dfb56683a463f3a15be559446c781ca418fcd5500c7d0710072d02dbd0b708b5b02d71111df4bc3ff83a460fce6ac303efd15bc389f796f25ae54ae109587ff154b5153c557c52d72748c1f9ca95c51210400463fa19011ffc553f2aac2363c0df40e5a270822b6c52b8b9cd5d5ca1100a8aa0402067bab5640ce20d1f06bd02668aab68a2f026e21379130e0bf707b721921147406550ca90ffe0299354464cfc3ff80e520c7e431f3553d15b6056e07e731b9dcda43ff8739abab95cdc821fc19ee8fce4338819e41ffc08cf02a40213d130e0f6e462f38c282dd21901156e052c04ab0b5d91b6c8dba436201b240d9c06e9071b8393c0dd00c7e426715499a04c3ff81f7e8ade2a92b9cd87ff12689139c1e860ba953be119f548a0b72c9980aa50b1a741b0ffe2549877e8200a16e952b8105912da223d908c404165df422a68aa26a23e1636e5b6174c2abe163e22fa11ee847c432021b700dc406fa072d014c9143454f8028a0145409228654449b832ec16bc090f67b2b69982662265d0f58ce0b24db223687b7411f11ffc0877021e0403d70761e860c80866c066d8654832c0bef8200223dd18fe85722a4ea1414140e05022624952fd0814045204530229c120e0484076b03b780ee48eb643ae2273c72ba4d5e4358a1ac91acc86710673019d01a5c069c034c81af8561a54c42a63214800a323a3013bf0c7f5e4584fa863fa1484148c04fa5d1889df84e795290a96c296047cb01f700fc007de27258f4f847ba31fda73c54a66a55a16701fae0fde047f81208a4081ea618fed4a6662d2321ca76a3fee0fca53b30fd307b903e103e380f7887c943d2331b03d75518d09ca04e92a439522aa494a5811f2c07dc03de01f800fbd5192a910548447cd83f5c1fbc0fc643ee32f6234b41e141e3552120f732ca20800840902054b3b8200216e5a8fa895b025703c5d71ba13260b72d4792a3ba16fa58a416e516ff2c72080085b96a34a299c0a68053503e623cd908780886298734c190b5205a89ecb54672a32d09aaa3294ecc7dbd3638713f380ea8b08bd7076b81e441f0c0fa603f601fe40fcccd8e1f7d099e8d2b040042dcb35daa25c349d0d2886710673033dc0d094eda11ee8521028d080d844fc23dd18fed3f04507014201d7407b903e103e3811fc0481032101ef11ef6bee542930149082be540d25db12b01133c54264338819f81a2c068c069701a841a9e06b5035c02a180998855152c9014eaa00c19e40d5206b105431505d0d4486a44673033b80d5006b6068f013314b242c30a81905b942a8ae61114ee0a762a062170908800566457faf89844353fd8803219c40cfc0d160346034b80d4206b802a8a133194ea0a76025d222ec186e277e717e887602ae14fdd0ce206a16f91100642a2015450d488cee068f2c30821e393a82dca31fda78085be02f602f6817b60646076b01f950fbc89cf020034f1ca7a0867103380341c5dd23c8c433e233980d5053d4056721510102e8876a793040042200e2c4a792205e19ee0d4f1c1f22538a790b8b11779a29dc2b0c2a1856741aa50d5486710673033dc0d082ee9707d539c4200223dda75053b114b023e580fb807e004e7cbde9774b6aea9d149b1827349b187e303f3e9d4d4e78a7588fde07e32273e5ec536311f9e89cfa74509cf935f040a024203b781d8c876444e7cd54863fa191090d4058c72cb0400698a05b98200223dd08f8d317420501148114c08a703b003b780ee4d36d43040182884c08e264713a1c510e2a8716436201b181b1e06c906cb036b80df2070a070f039780da406e1039901b701cb40709036514d6d726253720248b48da957c19010a280532683422d9a87e411f10c80d359424414d84a1bcd0d343248331c0c7cb686428a535b852794d6da6ba8a3a991150a145b3502e83aca273a6a354c15a6ac851c9911532f28a4014c9143409cf26a3214480a2a0eb6699ab42f91b1e0da6037114cfd1c9e8e564362036581b0e06da1c9894cc0252418f918fc8624062d818540eb889df428c013e9461634ba0c808654472ba1b1071fc88d79085047c432022d9809420b5e27b80273c9a8ccf730b03a19510a240e574396239690d8806c606c781b300de80ddf1c9c8275c13f7210a080085b96981a299c0a680f9b02020203872763e5a0acc86a94355219c419cc0cf703420bba444fc7e8022754684a2914aa6080288f7423e231fd0c80844928f92167016740b3b07cf03f7811fe048207e321f710fe2d2542964a1220a59a50de67f60293c9f6c851e0332018f909cc0e4f439421ca50e548e56436201b181b1e06c906cb037380dd4071006cd81b68099c0b6e634b21264093004d5447b211e50838042908654260471321b101c3d41a208f8d2ab4304109811c4c8e27438a21c550e2c86c403630363c0d920d9604e7836b80e1406d2037081cc80db80709036511a597262049167cfa293c14760a3ea50f5148294f811f10c808491689e81b711b76853246c78365871a3464a08f8844904e791a59a4fe8a4f051d8147009400a3e07b32221882be38bf443b14a1d1b1e0d9a036c0e3fc08f484324210949a4803419011b3e0dcf06eb03968099c065445f734098200a11240a6485152934343e0a17c8d8f0443036980dc4526e0252211210850392a5ce24f87846b83d99150c05664354a19c5ca5419019f12865446c78395d0e5206c4031f2e3f90c480464046b83d99150c0586428c025f80d5c89f746770d37823e22d98a44e523628d0a128416bc094727b80e3fc08f48a86020021901089209cf234b33dcc0ca88e57436201b300864c15f021082218717e8566443b0e100355411f184c08bce071321c510e2a86c406c781b240df206fc038501b701cb40709a20d047c432021220a400860a2130238991c4e8714438aa1b100d8c0d8f03648273c0d980dae037c839780de80e1b072d01bc08d2c85140299233380ca885b1465d218e80c3c07a944eb9417c82be0f6665eb9264e4bcc1901a3f050d343248331c0c7cb686428a51f483202293c199c502e079da273e34ac100508f885b9463fa2adc089250f9460f818400c2207d803f023f3d1ff6d12d28cfa2d98a376848828e41434da07e8a4f28170363c0f448d9f06df81c381cb409cf02d8b469ca08851cc047b224d9106c21ee115e08bf07ad212d0278419010c920cc7031f2da1914340514051301e891eb489cf025a1469c4ef411f1a3428937025082d78128e4f70023ca22bc11ee89cf046303d69a34e04f044efa25b8148c050e16ac890f8697234bd0ce20ce60683819f279c411f1a19a124608f88640689c14518a290053268c80124571a206dc46dda363c1b2c50be03970654849b8273c0c80888628ba13e251b1e0708070b81ca418fc865a032a33ded1cae86c4070f0e3f916dc846c046b82b9c1ede8620057782a1812fc4f5e1eb5040142dd21901a17c8d8f06d301b880e200722073302db90b425150460702fe8198c063e4727a1ca11cac86c40363036581b0e0e26071701b681736b931061f0129111ac041664d5a20e8083817660c188ccf42f90316c9e6e8f6f42a2025fe7a0c1be595ee1bea145e513d428e03dbd139e097e027ca1a619e781a6608f8d0b34248a1b711b1f42fa08f886404244143799fd84fb64332018f90e528d8f0388506883040182884c08bce07132389d0e288715438b21b100d8c0d8f036483658139e0dae037c81bf00e140e1e072f01b480dc20732036e039680e1206ca1c9894424a0d0047c4248a24dc9f3e851c3b69047c45b3144149f261246092450fe029921450144c07a255140f5a83202293c199c0654461d8cba84e7d0f183202192417fe50be46c78e7a173fee49e08f8cbde07cd01fa5713e5099285b942fca1ba50de0248a36d90db88dbb43620363c1b2c0e4f039740eba7ed50a1823e21901a19a049142491434d0c920cc7031f34185b4353dc0a098063e463f34154a0bb3e8a1b6c8db7436e236ed0d8806c606c7836581c9e0e1b038a01cb80c7cb8749f45093796f905ba438a01ca40c7c8c7e4316030f85cdc293ca14050a427d0011f10c80849146db21b711b7686c406c7836581c3c0e4f281f81cb816dcb85118fd047c4244142789fd93eda147448200f65064045b303338a05c46951e75047c4320218200c14426045e7038991c4e8714438aa1c590d8806c606c781b241b2c06cc06d701be40df8070a070f039780da406e1037a037bc1c360732036e039680de0070903650e4c4a0ce8a4f27d001245a0d08b660667019510b628cba431d0187813ae505fa05f05a616dd047c4299341880922cf939f3f0492028a02899ca8c236c727227fe0c808e1a470da1b100d8c06f9039613c88299411f1161e04794497814c90df286c407130395dc3a419011c9e872943620363c1cae06fa1c5e865486d721b690d880d96071339e982dd219010e280729031f231f9a06e8658a01f0640432a21cb10d8c0def070d816c518be04d9749105ba43203405c0ca8b686072ba1cb11cb4863e463f21b100d8c0d8f037481c801bde0e1b02d8ae14118be05f605d78e169d24416e917dc500946c781c500e52063e463f230e870a00b9b42d8a2efc744a386a0df0070e071f01c880e6005b14306232e90c3c0c3a27fa018f91c9eb82603620e9219e600dde06f38236c13ae27fe08f8862e05878181109c039f71c18224b823cc16e90c808b4e05b7238790e20871143620363c0d920e260394839180c7c8c7e432c030e85fb0183208f8cfc605b7238790e20871243620363c1b2c06d407130395c0db0072906fb818f970e80532462d824bdc6cc11f10930049a029921be50df486c406c781b501c4c0e57036c01ca40c7cb874062db8d9823e219010ca88e57439621b100d8c0dae037c838781c9e0def05b7218f90930049a023ca14c913f404d9147f0640466385b1849bcb7d8200b3e2509488ccf446b011b00c74041645738118811ec883a15f5047c432022d9816b40b5e04a382b9c0ca88532432d35df8388048585b7416e90c7c8c7e4316030f817368e264362036b81c3c08f642bc8b6e8320219519ee00e57447b21b101c3c0e4f71f50c3b028a82fb9b3fc19011b5c86d8436d21b101b1e0d96072b81be81cac38c60ca908f7463fb3954717e8648467ba2d1cedc423dd08c80475057ba16849e9c383e467ba19c40cf20d070487a21dc0a1c4f4b4220084f82908bba570a627de080088f743380341c102eaee90487ae0f911741dbb0cf94f3742350213d0cf2867a43388339819ee06841774bc8c82002bd3c715838bf440ba19f114eee0ea0b7485e10c090ffe025603ab81e1c078903c701e480f28879603c6215c89b1c3c5a0cb419529b424f1b479303cb80f18856e52250ffe278921e180f100f1b03c883c9d0f2a4e800f1505ba432023ff89d828b97060f01848184e06140328019441dbe0f8f07d783f7c0ff005c405c781ff10fd087e142b70273c713e4ec327762416571ba0d87436201bc49c4004cc5c6d83d6d12ce0f46428904f4a76402dbd0b70cee4427483d19110c043c714b04016765a363c0db806fa271003d6d9d9e1dc242992e4d10a240daf446301b181b8e06f2070b013d915f4842012f5047c45278251c202881f208f890e84250917d83882363c0db008f644634ec28503938807adc3ff89d70856e1d1221f981f340fc703df13a007e7411f10c808ffe2745212400a0c050a050b03aec1eec0f7707bf83e1c0f8807c643e401230193c07be47bd2273c713e4e94274ba296c0a0412f205b7a16e140ba8d8f038702bf82d8c7acd1b1e06fa9d1f105946c3a1b100df24e8c0299213a45274a54a140e4e200f4b4e622733338fc9cd64e7126fc13a001f2c07bc03ef4e1fa6feb39bd14b610594979036390d948b6f42dc2363c1b2c21a4072d1368d0e2c426217ae0f869c954dfd452d814a00a0539a60f740fa79cb712f205b7b398c2dc43ff80f8a0fee9cb74dea0c81064047ff01d801d9c0ed7076db390c76343ff89c940ff703ea83f6c9c423f3a1af48d7f4338833b819ee0d0e714d0ffe050381eb1139e389f9c410640671f9389114cc07ce07d303e599bfa8a5b02940140a6e7c19010fb007f003fc81f819bfa8a5b02940140825e40b6f42dc2869043608d8f036e0373c1bac0ddb0387038e81c7c0e5a26d1a76d90bca0bcf9b7b4e1f47cf03e69139f384a71bb38229bee09cf270b21fb00fccaee65c4f813a471ba521a9bf04dfd1f98a1f70713f383a996f2b1208f8cacb0c8138dd0266338104cbcf2c9797a894e5ad312cf496b0b5a5129ce0fa09812fce09d2079c421e02218715838dd56b71eb346c7937e509d2505270eafaee91c03eea14b60528052b0281c0a042ee604e7937b940463eea0c80cdeb66e787dca6ea265390d2086c11b1e06dc06e7837581bb6070e071d038f81cb44da342f282f3c21308e264713a1b100d8c0dae06e301b566d94e37426fe389f07a7b25e43d8c4bc816de85b850d2086c11b1e06dc06e7837581bb6070e071d038f81cb44da342f282f3c21308e264713a1c590d8806c606cb036b81b8c06d50365041649b6004ce439d0401423e2190171344da40248a16c509300665023c2237d10b64c02281219020c80b6a021490ade26cb1362d166c0ece078d83df80f9c0fda03f8136387e3c14181d76078607bb03dfc1f0e07c803df2273c713f35fa139f26c69af68c1e076f81e541f1e0faf07ef81fe09b001fa29362852595ab09cf2335921a87308cd40736f040042dcb32a89938cd6f44ad812b80eac0785078d03c5d139f30d6080088f747ff13515081408a604538241c09080eae03b003b581db68ede03b2335590a0532220b72c97942e121a3109840628033881a604fb4273c9a928a8602c60db3c0aa488860350a351d113e8671033a8149a56841dc9996e84e9234a87598200216e59a548a67029a4c9584a70bba55ad20d074342219c419cc0cf7033d01aa8150c040042dca154514ec0a7702e12205d5de6044e5cc2a1571bf3c23dd18fe8ffe04e7934510b380b3b03c703e781fae0fdb47ef023fc09040fc6668b81fc50a0a4697996f415f25eb92ee65e3416e518fe8ffe26742307c0c20064503cb01f601fee8fcf668283fed715e4be67919047c428290981996e8e26438a213a40d880d8f03d1236b81c3c06dc021e0a8b1110c0b6f42dc233dd0cf885a10338833981a0e068903440bba49566149271890ffe266e03dec0f180f9a07e721f94713e49ae03f4b32ac0a0b32de1ffc4cd0478701ee80f8407c55f72a1498976c07c965602141665c4e27c71ba04cc640a210010b728c7f45ed02f6c0b784bff1c1f225385dd2ad690683a1a110ce20ce606a781aa83d78081756a84bf48274811f10c808bce02f21098123f4071445b7a16e11b1e06dc072d4ac68274caf387ff02f5c1dae079107c303e980fd80fef43fc81f995dcc84e602748e36c3d0410010b72cc924533814d00b820ebf03dc83e6c0808e4f29880850505038140898920400447bb3219114c08a703ae2273e420c273c080085b9463fb31c5183e06100322019141f9e8ffb47b7a3d69715e38dd1c1f21331132e8cf744b701305016d31a91fae07f143d4a3d9993264ba692f34c6407bd81f940fd287a8496b494aa62d21f080f9287ae43d23264c92f28d1e467701a91d1a416e518feb89f1c6e81331132ec81445ed02f6c0b7807b547ab32ffc0982096e1c1f241b5774c10010b7284ae03ab01e141e340f1744e78e3744cbc10010b72ad7504e7930d112b604ae03ab01e141e340f175c6e899682dca3ff895e04c2207fb83b6c0f8a0fdb07f703f3990d4389f1c6e8e7850a880551453b080502e1410010b728c7f659e8faed95880d8f06c701b601bbe0dea25bd92fc097c48bda05ed81918191c05bc03f2a1fe990d4389f1c6e8133197fe383e44a70bba55ad20d0743388353c3d784827102f0400467ba19f10ce20ce6033801aa40d501ebc040ba11000a882b3a8fc4097f0f5e47e382dca31fd183e06100322019141f9e8ffb5c578e0f919f4867406bb01630637d2f6c0fd287c903f88e374713f20528d2a3d1e97b00f7b07e349afa0afcba38346234691a3c86710673033b80ce006a91b5921aa00d48398460e6221d80894100642a2398584cba1331977e86711b59214980b192ebe0b7286a106a787b1516ec0986829706b1433881a864d852e98132e84cc42c60e611975ea5610d4305b95cc22351d0cea0d77031ca18e1173e05dc0b850d1e467701a924d8423dd18fe888625028747d466038bf44a7014980a42087625c712e3d0a1246f402dca133154988b9f02c60639a5c34b7d820021ac51ace8671067701a300cec1f55132f47144346234790ce20cee03380347c1a4e06a45951389f1160c8148200223dd08f888a604538241c09080ed6076f01d910ee4cb370443121040eb8b7ca1c5fa227d96a4867103508df350d648d664673019d00d28069004cd11e490bf20c1b4805a1c810b4a05a6036205ed80922b68e046bada3863fa19011a3e0d2706bd026688f2485f905fb8306d201686484390239190caa06c403648395c0e2206545f770b6f827492cb91dac0ede03b221d65110c043c0227233dd19f48671033a01ac41a36520a96504b2147eb83f781f8ccb241e7707c207c703ded0f32c93b0443010f1c5fce27c90d44b14258ab26c11f9e87a25c6e8265d0998897f025ac7e3a5844af383f2a3cfd71ba043c1489a221819ee867c4338833981a4e0d2652b30fcf47fda1e8971ba3ef9021e0a44d19ee867c4338833981a0e0688177492af91c3c871043620363c1cae072981d74695079d2e37640a43ff80ec007ba07cf03e9c0fac87d82572a13a41e6e843c833b3ebb46c781b600e524adf24d88fb6823e218f918fcca98255082dbd0b70a3b04250815e423cd26c10d428d474338819d40d620d7a06bbc9a0832a22fe85cdc1b700e200e5a05b7a16e16eb689476f053ebb46c781c500e532ab21f1c46950f33047c432022dbd0b7085a1255988ec1198e063e4727a1b11137423dd08f8893702508243d08f28a1f55bf05ba463f218f995304aa105b7a16e17d2e8e57436201c817edc19011c3c8711436201b241cae0e46032a2196030741901198e0cc605b7a402060dc10050b748ffe02b2128a514cc05360537029bc0a700b9a03b001e200f740f7707cf03e7c1f4e07d403eb21f600fb2081e0209017140b900571253a0fc1a4dbca2547cbc14e9cdd418d0139e4a2d2537a2b7a4d7c3e5d5354ca65427401824483685ae05b7a2b598862387a454c2a85423e219011c3c8e1f438921b100d8c0d960368836d81b9c0dde06f381c140e180725072b8371c0dd40e1606fb8195194620631252003d39144e0532652181245554608bf15ef047c42d70128856bc276813ae097b250481ec1947088d7028e09fe823e2124555461b87428b028dc099c5e820892386d1c46022391d54281c0a040f4e650487b082dd219011ffc49c642e6030780c240c2606138327c0ca00651076f81e541f1e0faf07ef81fe00b88064a03fe215c493ae07e144e79281d0a0a0a07028101ff91eb687b843149264e4c5527f19406600a0d74b7441aef0e1e438821b101b1e0d87036c04165204411f1156e49e042d702dbd1c3c8e1f4388243f50d8806c606c78361c1b6c0dce070301c141c2c10e8482c82ad8127e2bb7456ba18000c12237d42672369823e212451b6c86dc43620363c1bfe0d8e082ca407856f0273c713e49d224d707fe823e2141418f68e4f4394a1b101b1e0db6038802dbd291016e290d42a9a1ffc492b07fb83b6c1e4e079403e281f180faa0fdb03f703fb81fde4996456d8273e40b410051b1c06d8020b2118447b521a80b18b9f2713e4673443b0b4b64a541005187c0c7e4727a39590d880d9606c381b6a33443ff88d2a1e860b19267a0a241eb20c70863942dca31fd0c4c0c4f74670aa64547196a93f18425420ad25ae080086b146b3a19c419dc068c033b0265d72a613320b728c7f64bca1a311a36868e4338819d00cea0d07034b01a601af40d3b06bb8bba4561b25d60b7289974266213088de418d90c320c2f02e1219210984f34a5a5a0400444fa2119e66413981ffc496107fd325881f7e8ade120f8b0c1cf0c96ba224c3ff89276494a07dfb25190a040f6e44bf0265d0d188d1b4347219c40ce80675068381a580d300d7a069d835dc5dd22b0d92690ade120f8e27c8dfaeae6889290594fbb094e1774ab0a01a0e86854338819d00d180ce756b70cf7467d219c40ce8067003588346d5adc31fd1ffc0a07028101eb11edc851804bf0f349e45415c4921c84ac075703c380f1c079203cb0b5d50a0a0a0702810273c0f308f0643c22146012fc099743462346d0ce206740683835e81a763f7c15868f1856264273c90e88ade026c9239117ae0ed703c883e181f4c07ec03fc8bb991f7c84e903d0210f088ea8400647a05219132e84cc46b3a25fc096a8eca0d188d1a468da19c419cc0674068381ac41af40d26069d8fdd4561a14a455862f909e604fcc5918848dc1cf32b4c540468710452da054823e219010920050a050b0285c0a18078607bb03e1c0f90048a024601930193c48c603e5214140bd23f03427491a5548b418d245dcac3629fc1c810e4486c406c78361c1c4c0701082c842612da41005156e4880452d813a43d66a91646c7810f01c0e0e0e0388038e8156c0b6f42dc22d5c91428e26438b21b101b2c0dae06ff81b2820b28fca0b749098161a22e1847d6853e082ca217c1b0e86c5436201b181b5c0dff036a81b980de8072605572263c0c620569027f0305d71b28f5e42f90231812fc07a544cba12d014366f6225e4205745b7a16e1140e050205ab81e951ebc8629028c025f9127410010b72c861642fa299c0a680ebf03dc83e6c0aa288f74350a35190ce206740683833e85dd223303b57289507df472d8200223dd0b72c80a452d81414140e0502177311cb5908c483d44ad812b812be0785078d0e5011e0e84c956b8a12701276068c518584f88200223dd114c08a703ae2146012fc04f84ba38997847ba31fd90488b3b07eb83f7811fe048203f8a1ea51eccb94a6378219c410ec0670035884019259e8d1e467701a900b18bc76183e06109033481f463fa32380f6aa41f4acd05b9463fb205d183e0610032282ddc8e783fee9022389f120f8265d560e097f8fc708f7447f01f250f48c6f0496b021da386d20051dae079107c301fb05dccb89f120f813a4a43410010b72c72d63fba256c095c075603c283c68483e265a8cf805b9463fb1f6d0bd80bda05ed817b80c8c0c8e076b119d48fc40561453b91f8d12fe087f0227290884ddd1a442004353d0d50867106730341c0cf82ee975730400447ba16e50b748c7f432031d2908a408a70483812101d9c0ede0403023ec212a228523c8210e8087807594274813648eb80b9b42e7017d85a6c3688460d21dc9174e05f905ff11ea80b84aa4c426001a310ce20d1f0693835e8133409ba451b01921550a86554a4106b14359235990ce20ce6033a033dc0d18069c034a01a400d7c099744cd0ac348f24089f44db82939143404d8437521b181c3eaa160a42044a09bd473d03b931a7c0eb284e902dd23ff81ffe04d923ae02e6d0b9c05f6060d217e48ed486b146b3219c40ce80cf7068b01a301a5c0d4f06af81ad40d4c0450426621568148c04ba44efa1868185e05a405f5056282dca1709549884c003462346d0ce20674068f8349c19f4099a0228214844dd416e9156e0bfb060d2306d40b40bee05df099894b768b5b02d701b1055bc0dae055b015b17254906e0b728c7f63962307c0c200644032281fc016ee1095114291cf01ff6c26059e504005c5791cc008a08cf7520f819c4132e84cc4338025fc4026205e10ec08771f402c8b944abf31847ba31fd8d3cc6f0443b021dc5a5a470d4647812088e1c47144346234790ce20cee03380347c1a4e10064352021fc59508521113f099742662ad6d09801ec55c1f8670a3858400820031c050d628d674338833b80d1806a1033b0265d102e8426593d2330237e08b04630a85268dad08f7463fa283c0a123ee54293011288dac868c43388349c5570401a18fec6bb168721298129c05262349219088d9d1b961cae9160550b0fff236b21a311a348d1e43388339819dc06a5035801a900ab446b242d22163968cc265d0998ab5b4260019c10ce206a1035d2d20820021ac51acc8d674338819d019dc0cf703460353c0d6a06a6033b0e2fd132e84cc42ad021184b24205e11ee8c7f459b82cec11fe0482235921ac539c5054e8d5c2d2d2355a1498228429dc560eb94b0ac105b956968e2fd10fe39a70803219c40d1806ba15262133116ecb4820b19199e8d288b3603f8a4254450a4260189d213a41e76843c88eb468623480e27e339ce70840bc23dd18fe8a0e07bf01f257dcac1aa1ba9305ac09d21e660878468047bf01f250f3284e96ea53a2f58c2a12984582b0c20a0c0ebb07bf83e1c0f90389f2339ae8bd483eb0c25a1ca41f1774ab0c20bf43ff80edc85710ecb0ffe8b3b0edf07c783f7dc4fc8d3847b423dd18fe8ffe22d1116e88c9046104283028380a120e7e075d01d781e1c07ba07bf03e180f8a8f8f1cb0a3ded12ae10561ca6ae53c096a07a456968281c717e843e8c4308f7463fa3ff8166c0b37059d81d200ecc0ecf03c703dfc1f3c07ec07eda3f7c11fe048207e33134808a0b8bf42528253c0a4c043e082b03bd98c5004cc425a01ea5140f18860d1c8d1e433a833b81aee06a422609de0855b82bf8550a8e1e470fa1c410d8806c606c7838180e0a0e0f0398838580db00ab60573c5e18200223dd1ffc0ab722cd2114408a408a7039a03ab81d760760076703b5c1db68edf03b22a24089ce04505c5fa1294129e0a46021f041580ea8c5d01542a38791c3e8710436201b181b1e0e0603828383c0e620e16036c02ad815ce45e2075b2281e2f0c12d0ed6c1005118c0479447b210a4082c883a057d22bdd0c440c4614db216986d1c285805ad8a5f0667c16e9156e0b571035a2dbd17f60e1e45cda1b100b9c0e06038282ad815ae854202a921a850d488671067701ac41a3ca932080088f742dca10d0086a0436024281218089c8cf7433e233e90ce20ce6033a035e81a4c06a806a3035d8561a43c202a92e655cad43ff88b1a459022c9916690e9c85710e8b0b168b1544ff44a72cda8200223dd08680435021b458087ff01f150ae23dee1ffc0fdb42b88fc687ff03b6d0ae21d92080088f76247912f48aea8434021a810d88b000b271d0f0ade0227219f119f48ce6033a034980d500d4621e110a942a95137c89f43ee5227f9124d72ec450522b1aac351af486be46bfa19c40ce80cee067f8339c1a1ce5b611eec53e22a6a19c419ee0cff034901a70113484744473a233c8aaa452a121f0400450f81160149c88174673a19d00d7cf90a11ee86700683835e8121e8a1f1f582e5b50d0086814673019d01a4c0d3b1f210a4e847ba119811ce8cff4340a34190ce206740677034fc1aac0d5a067d01af015cc089a443f01278160ec4c1152d0400463fa341d0d0a86864687219c40ce806750677033bc19ee0cff034901a701a9e0d5f035c01ae819ce0d4e06bf8226908e888e742ad0233c7c840817452721060116c05100324310840c4c061c18dd2f870473a33fd1a0c867106774477856f01141713e42a4450facda84a70253c0a4c0a46227a22b7a249d13848924389f1774a341d0d0c8671033a81a481a9e06ba06a711305f5ac33dd19f48671033a01ac41a8cdc5659b4859572c308f7463fa2cdc167608ff024102c9c0fb88ade226901141129e05951ded05b9467ba19f119f486710673019d00d6206a806a3105ed0ac0855245f3829dc0b848a8e200d0c4f0c71040044678211dd11415b8892e0450467ba19f119f4b6cf0338833980ce80670068381aa40d620d7a069301aa00d0244a6224902c9c0fb8396d70b70400447ba16e518fe8434021a810d8090a04861c3f10f080c9085c242fd016a0567c253c8921124e1d0e85980e6b0b2770b707bc42cc39619b67bf22847ba241c0908448944a7816543aa416e588f08ade0228233dd19f48671033a01ac41af40d4606bb02a99561a0a76031c2a8982a942c9c763435e80d78ba7211ee8c7f47ff0e6c485908a0e05230291c0a400a1f050d8144087ecc410456d815b815bc4454222ba11440e680eae075d81d801d9c0ed7076da3b7c1d8cc45680a9441a88a30ec6459787728743a3a99165f0e5e11eec43d43382339d0ce20674067b81a154ccc255c20aca5ca1c9e87284394a1b100d8c0d8f06db0aa8c0e202d760b7108f7463fb10b48860089a467ba19c41a0e068906bd0243d4f2a19220d881c1611ee84411614442c9614442b8edc948282dcb109011348cfa433a0346c7d40fba211ee849c0edcc0c087ff82f9c09720ac64d76041a8338833dc44d43ff8166c0748076781e381efe0f9e03f603f6d1fbefd4e08a08cf7433e233e90ce20ce6033a019c00cf20d07034481a940d5206b106bd01b040cf00d26035401ac00d020d1b06a310df0874caf3f87e50fff03a501da40fd4fa3a11ee85b9463fa3ff8877643cf42ce02cec0f1c0f9e03f603f6d1fbe07dc43f8a1ea582f6857202f4814100be40be702e121768151e056542fc8bfcc60bc100108e888e7420c0205d0844042582ef0400447ba16e518fe864861e0a10d0086a043621e1017090bf43be6159d38780b7308f74487a2d580884093e45fbbcd48200223dd1ffc04510229022980e680eae075d81d801d9c0ed7076da3b7c1d8c87724238815c80bd20754602bc04f87ff90e1487388734075d83b380ed28ec643b930df43b243ffc8730af3f03a53e8e932da3ff81ffe08660733839bc0e7c0741074781d290e98074e43a803a1d0e8aa9606e6f0e7f143e8f7a9f983f3187ff82cd80e900f7f03f521f710fe28fc64597b9b687ff03ffc85de4362459b01d201d9e078e07bf83e780fd487ec07eda3f7c0fe28fc643d4b05ed858005710282017c85120288421301015e12fc31fd1ffc0fff0324232ec86a08451039a03ab81d760760076701da51dae0edb476f81dc986701d92080085b9619b10d18154c8a77053b0205d0b848a8e0aa50ffe07ff821981cce0e6f039f01d041d1e074a43a601d390ea00ea643a2a15c40b290c7e0b728ffe07ff82c58862a8a77053b02a7c0b84c31d44330399c1cde073e03a083a3c0e94874c03a721d401d4c874542b88a240536d0bc6080088f74487abcec102eaceb42dca2ed9e6bc10010b728fff2183090a10ab405a442ba8158517ce04d002e121068102e8a8e0aa30400447ba3ff81ffe0866021b0399c1cde073e03a083a3c0e94874c03a721d401d4c874542b0215c4512005a11442109815104100111ee85b9463fb0b9085a88434021b012180c90c1da740908f742dca31fd09080648616ca29d80b8485fa02d4018a9f75c16e5132e84cc42a8a2ee949f50b498398e61211ee8c7f4487a192116ac0442049f21001150c046982d9410e456f109e9162c42ae615790afc857ac2800fe30fff1d15074aa15a90adc08a08cfa433a03519cc24253c73541e021ffe059403e00fa39129e39aa0ef942920ee542a703b901fc41d4c07c91c4f90a9151650a0085250a4e0a8ae56a08008cf7433e233e90ce20ce6033a019c00d4a0d260354035187d6a8aa642a9229dc151c205e85110a1a080088f747ff81148114c076942cc81d51129e276808e50fff02ca074a87ff909f90b3207c01f472e27e0eac3ffc0b281faa4e9a996e11ee89060483af2e87ff03ffc84828451039a03ab81d760760076701da51dae0edb476f81dc984b2076442b88a2405108426015103015c59e48a5b14dd8169962a4b3a42dd419015440aaaf460ba1964187ea162849c0450467ba19f119f486710673019d00d620d26068dbf0e82909092d7e481ac60b7288861c5fa33dd0cf8867106730349c1a4c3eb47d2305ba432023ff81ffe4219430903098193e0650032881d400ea4077107c783f7c0c940c9a03fe23fad0ffcbf2c03f4215c44cb6847c42528253c1dfe8505063da393d0e5286c406c7836d81cae071005b7a16e12186521e842a874c07c301fb20c243ff884128e6f03ca21e61841aa65b60de3f7c932da1294129e3f2b70690400447ba16e50b748c7f47ff03ffc83b08866021a010d4086c048502430399c0e7c0741074781d290e9c8ea65c5fa33dd0cf8867106730349c0d5206b106bd034980d50387e04d3219210be40be702e12176883b4074542b88c69c51080b9b45e709ab5b44417e8150e2b3a83a287ba07cf419d825308b044f02ab075a5b41ce459b03dfa0ced06818384996e080088f7463fa2cdc16760560453b82a7c102e844082ef04a50253106f40fe207c9833941b8836f0d074443019c419eee2fe82befc8a0b748ffe07ff906a883388748076783dfc0fd48fdb47e322f380bc8e0da1ffc0fff073f01d780f8087c547bda2f380bc8057120c7419a473f01d207e54996e5dd2a2c17e3f0401423e23ff81ffe4187422a011541236075e076781da90edc8ee65f9601d950ae2265b42528253df8a505f40fe207c91c4f8907c796eaee9609b221fc560e41b68234c16b4cb708f7463fa2cdc1676158a11ee8c7f42ce02cec2b3423dd18fe86484487a12551574406f0acb37eb102f0fff025282538129e4159428301f0172c28505209b2221882723dee19ee8cfa4338819d00d620d466fb50fff2095a3dfc0fd48ef64282c13c820021ac51ace867106770353c0cec37dd0ac1040042dca1709150e0551453b8205d200c86724338833980d1806aa04cba2ed82b2d04d9110c0fc642b888a145120b3ca0b72b8bf467ba19f119f486710673019d00d620d26068dbea287ff8bba51a0e86864338819d419ee06a106a78357c1a9c044e44430985d0ab40a771ce38560820023ff80f8a0fdb1cf0a10084cb6894e1774a341d0ce20cf759d50ffe07ff902900ff8074e074f03b6c0edc079403e281f180fac0fdb03f703fbc0fe88fbf47fd2bce481f08adb2073a95ca074a14b85aec8db6436e236ed0d880d8f06cb0393c0e28072e12d7018f9736831fa81ca856e1cf0a1101c52c3ff81f9ca89314480e6d920ac25ae12da241640efc894f1f5821001818e087f20670205d096a04d1426d102c5099297461a0f06704673a19c40ce8068c03428fa7e05c41a491a4c86710673019c00d620d1a0200216e510fe3ee7040ba1709096a04c0099305b95f48102a80b8485da1542a4581815c10017f9c8817433c212d419cc0d1a099306b146b3a19c419dc0cef033b3fce8200223dd0b728c7f47ff901b4809c8866021a010d4086c048502430399c1cde073e03a083a3c0e94874c03a803a1d1d4c85720597817a480ae404f039aa253c11348cf7433e233ed0ce20ce6033a81aa40d620d7a069301a7870fc09a6432422f9c0b84c0731b9b8745863fa15b80bf40acf4330819785274100111ee8fff022881148114c0734075703aec0ec00ece03b4a3b5c1dbe0ec643b9215c8165e05e920291015180ac852e7dc5404f202987549b9b876482b7254c82528253c0ea8850528290fff201783f9c1fd60e9603b501e400f8007c103e881fa81fac0fbb43fb2fa390bd204a504a78bba50ef8a96a0683a19c419ee4032456d815c07e44b57e1ffe3e141fbc87e49fc8a1a311a348d1b4338833980ce80670068381ac40cf006880693033e8801a873903ac03c381e1e078e078f03c981e5c0f1643cc2fc2c7ef8057202f4811411134bee342828ff383ba4bcfc0b7486405fc98ffcd0b940bde05ef83a6c1db40f8603f603ef91fecbf7502b9017a408a0889a57732305d14be0a5b03912363c7f9cfd3a7fce84a504a78ffac7fd28adb02b90fde14b041ee81f3cbba67ef23f6e7e633ee502282226915b6056e1f83010f87fa6852a0296014b814be0957025482558708c3f085b3d8c1417dfefbfa7e62bf431fb20fc217f888400447ba110410fe090f440ba12d408b009a742af041a8200223dd0bd23fad473f83af80f7c8eee54bc8141418fc9eb346c78110410fe07100487a205d0b7085a1024aa188011741e96080085b943202fc750a0a3ef91fca8fc350e8c887f1f480205d0b8484b502ed0269d5fe638c242f90363c182e8710072d02ff9053410057e9811f20fc285727e1314824358a35991ace8671033a033b819ee0d0f034901a140cec3f6142528253c52d43f751fbe0fde91f1e0fdf5dd30f0e03c72ee99fbb215b9f9141f700f78fc9a52c0fdce1f0c07ec5dd33f6f07bd03ee81f2efbb67ed83f6a5f8e07f283dd0fc19f90cfd905dd28506073f01d7873cc3dee0e900ecf07bfbebc9f728114111348adb02b70fd407e948b3603a403b3c0f1c0f7f07cf01fb00fb88fc6579fb73783f0abe5df70c3bed28fa43a208a8045508f30400443f8abbd102ebe47425a813684cb410010802847c432022cf80b40074903b40b4c51f8e8e1e43620361c0e0a0ad7454d0105910fe473a1ef4fc1e094a0a5f04ab8d9ec3bccfc9932dc14143ba4bba51a0e8671067baa2c9774a341d0ce20cf70443044e87cf0bba51a0eaa254f0307557e23047c43202329c0e920768048d03bdd0a0a4ff20eaa85051f7c8479839b0e7983bd4fa4c3a34faf42dcce79828281dea1e2c8b2f0f313ee10fc307ca7df70fba7ddb076207bb8da787db414c91bec86c90723303c852fb9fa82f481d540e6cca6a0fc48ee67d4d0dae436c21b690d880d8f06cb0395c0e200e5602dc2fa5c5b7c28e8ed1c1d101d8efa9218fe8d7a0360b83782e1212d8266412d0266423dd121ce03e3b348a5f6535047c42dd21901156e061206130327c0ca0065103a901dc40b880b8f0325032680ffc85e9031e2393d0e508729436201b181b1e0db6071d81c700e20072216bb017e00b708b6f43072305d09d052267d20908273cc3f1a08f887106eaf10c7583aa37d92daec1ee7c2016e6110c04c07d03052e052fb050844d233dd0cf88cfa4338833980ce806b106930346df51c1fa51d4edcde73cc3ede0b72be9002e12fa6500e43ff8140c050407b721eb112fc9086098004b5132d0640431f231f9198ee1466274b0a5627705c245f3812d84d3c3ff81ffe0fe703fa23fac1d2c076a03c801f040fa20fd67cfd3cc20c8104c405fb09be867ba19c5673c10011ffe3e464358a35991aceb89f4338819d019dc056e056f033dc1a1e068c034e0353c0d6a06a6035f019d80ab40fbb5f2703cf909d22c28443b8226910fe10475f290aeb07cb00a4e424aa26dc105e13260a2204cc420023ff80970041955c10fff03340ac347b70f2fe0878089a42002265d09988846025a90479f098400826c8f6dd133c043c7c833e0e18ff08f7463fa3ffc7c168a5f02980f2dd3a463de904cba2b6c15bc07e44346234691a368fbb4338833980ce806700683835e81a4c0cfa069d8226910fe04410823a243d096a0a1f04d3a1345533005f404db01df10c908a4e42cb019a40fec85e914bca98d84d321345157ce87e0b849f4e527b0a3604db0e1f8324423dd1ffe1d23132da1f9115b60ade07ddaf7a4132e868c468d2346d0ce20ce6033a019c01a0e0d26067d034ec1134887f02208411d121e84b5050f81345136c0a4e43340a16c5f00f76e0b7284c002e1212d817ce04cc468d2346d19cc06740693033e809a484da11350401447ba3ffc132e868c468d2346d0ce20ce6033a019c01a0e0d7a0693033e81a76089a443f81104208e890f4417012d4143e04164268aa660153409b603be2293920b205961586815610bd21fda1ffe0ab7079f213a4796e9d23056d82b780fc88fbb5ebf8f2fd5f003ce0084c22f3c099c0e264713a1c510d8806c606c781b380dd20706036e0381c156c3d911ec8221d87a2aab0c542c2181409240515681304be7abd08f744cba1a311a368671033a019c01a0e0d1f0693833e8208e899a043f813711134851a3b55047c42dd21901156e0a5a066b833680ca88e574396239691cb686c403630363c0d9206ce037481c181c360714037401c10099c0ab61e99a18180bec0b9b42a60c00115ac894679c305b947ff82adc7a143cbf5e5ba748c12fe04c004bf0f13815b60ade03f2217090f688fbb42e7042610bd22f801e70038991c4e871443fb213380d8806c606c781b380dd206f9039001c180db80e07072d02ad87a5ea858430281454135eb409421d01249586416e50c808fff060d22fb80ca88a3a1e8a8411d0ce08ce74338819d00d1806ba035f01331561a0b9f04b7818e50f548512058d814c974941df20802847c4417021d8082cab0c454d0124815ac856c44a30491832022adc19ae0cda032a21cb11cb48e5b43630363c0d920706070d81c640e280704055b011f10b7285ba47ff8748c0980097e1e5ba1f910b8487b4456d82b780b9c0fbb45cdaa1602130300042a602f1d15ac863004a305b0857f05b086e72373d0dd086c406c781b240e400714072da7fa82dca17700b54198a0cc485820ad10c4e028c813e50c6c8a4e44ed84ea847ba265d0d18a2c15c6e8b5c50ce208fa1687221d979dc335c19b41952143e293a1ffe3cb01e7d383e5c6e833dd0998867103383cb2920f8ac1c75729d1f1696a65382002494c2dcc3ffc77c48a561e4483eed15bc389f1e4f21298129e2ee9516081df10d0a8a07033a01ea919ce4b3e1ffe3c9a03da225f9e4bc3ffc0a0236a80f5504d9028c0eae57484241f067baec350ce205f9068f8349de04c15b9c1f43138403a293a08008fff1e040f1650d6286b246b32359d5850b89f4338833980ce80cee04a7021dc0adc0cf7068781a300d380694034801af80cec089a43f22266810fe2f80040baf18112fc09b703da228180a0207f643d52ac340a1c293a080084c95e0c220bc0a40052215d604959e270265d1ffe068c520fa19c40adc0d0703f22bba45f00f0d208008fff04bf8130012fc385843da228180a04050103fb21df10f54861904b7813310d188d1a4338833980ce0069606978205d13ac08b609e108f7463fa3ffc132e868c468d219c419cc067006838347c1a4e0d7a0344026687830851a051b01460121e864843da221dc77c88502028081df108b21eaa08008401455b813711374843e043f817e4102e8c1b441701c81082c86c4054d2eee84cd09ba820023ffc15b605701c4f81f9171ba3bef1c1f233dd0cf886710673019c00d500997496b3bf6858db976826621ea90a0207b44260813083d78205e1ffe094e04a78b5a40ef88a07096787aa854d011142b6416e51774265e168e0511092b0fff026c8ef340fc8856e04430747d094c05211774a341d0d0886864338833980cea0cf7034a01a44089c899a762f0401423e216e90c808fff055b81590766e8a4f028a014480a2a07aa5dc7a2b6c15bc3b6b07dda306d50b62f80039021c850d8806c606db01b941b9c0dde06f3838180e0a0e2603928395c0e6206ea071701245099c09d7055b0195116be0ada4667a2b5950000444049f82a5c1736841642fb025dc14fe09ae42eca20d84b68898f063b246e8200a11f10b7285ba432023ffc156e241f1c4f8ed941f76857017c00edac183687204362036d81c0c070507130395c09228ab6032a22d7c15b4a800022202e6d082c85ce041701709755c84c4132f064045ff0a1610ca885f61d1d8e579da98eae519ee867106838eb610be43b5a436201c80749c183211ee847c46db01245126e090f443bb6a7820021298129c05211774a341d0d0886864338833980cea0cef067b81a841a9e0d5f035a81a500d220d4e04cd0156875bc3b1642250bd3d09b884260aa30fff1d548907c713e3aad1d7003eed761a84a604a7014845dd28d07434221a190ce20ce6033a833bc19ee06a106a78357c0d6a06940348835381334055a1d6f0ec5908942ab85e9f040047ff8e04859d4856042d2210085f2a381d154d3ab9467ba19f119f486710673019d00d4a0678035401ac01a8c055a1d7ea29dc5860eaba08028fff1d5c217c80c1887204390a1b100d8c0d8706e7036780dd404ce026b226bd68128967020f010e8092404165c0901581084205a45d57210690aea2a9a0ae02f80751905b9453b829d8755c85c2443fb7c9847ba16e575728cf7433e233ed757086710673019d414ee0a7606838347c1a4e06a506bd01aa00d3c3aae42e1226680ab4087f0262013710a44051a0487a21dc5758158a3b62b22e19ee867c4338833980d4a06a802ad0158510ec087759cf39c2208f0bfb1d2d216e50b9c908208f885ba432023ffc15b60ade07ddabe0075188bfe1d1f217d80c1c87204390a1b100d8c0dce072b836780dd40e5f02670195109acb40944d7a2ebc093232ea080285ba432022adc183687204390a39190d8806c60364837381c0c0705070d038980e300e570375037d8099c0ab61d3522fb80bec065445cdaa001198e054c180022f1d16be042c48190401423e219016a2484d644d7a1220083c0496020b214c91534262e456b23338164c16c20b748b9b542c238990e288bee03620363c0dd20dcf02670910c26b4145450b085ce1004b858823e212a1d22411f10c80894706670a3f8255049182b80fbb84430e8fdc1f419c5d14c599c67bc16e917f6373f50b11a5d0c1d2b0d149d05ba460da18390bec05fe1737058c73090648430b05c28627030bc324421d9d014100111ee8867021a089b82ca0ea682dca19e40d622d72109f1a5d0c19056e056f0fb78473a98ec583c19e020d420bc24ac19f119f48ce6033a01aa01a8c3a141cad22a1c1634154a14ec38121b64a2c78553421dc08e889270ac1054666a70cf7467d219c40ce80670068381a041634e5b60b848a7650d70400440ba273dce1419011cb40e661cfc065498950b9b84ab8d8ec777431696aec19011b5c86d8436d21b101b1e0d9607130395c0e2007221c778395870e8e3ae1cace1d271dee222736c3b1e51081e9413f1b73082dca174026643ff81fee074e076d81f140faa0fdb07f739cd937b0100108a08cf7467d219c40ce8067003408205d116c046808e3040042730907c713e39c2158388179c0901691162ebe361cac8d960db506704673a19c40ce80cf7034288cc05dd2e152162e2a9a1ffc39b61f7f37da707d056414b028698320230ec655ae30a1ffc0fff14b781fd11ffe0cdf033707f687ff82cb80b2a1fda0d4286a2433883398200c86a8043b029dc2b0419c40cea0cee0358835e81a8e06bc02e12ac340aa48bb70c7139761b82010010b72b989453b029dc0b84881742a2876bc3384bc30154c88e7423339829b6105519b60ae12c2a94100111ee86a146a3a19c40cea0670068381a08102e890f422c04748358a35991ace8671033a033b819fe0685033b0239d08e88400447ba1198119e090f422c081785430552820022a996e12df7611ee890e03bb2253dc07c25bc0c32169909e10400447ba16e510ce0434074f8a5c5c5fc130412dc205e1e74aa280f51043c025a0134537ae13322d2e1aa20800868c06a781ad4132e84cc52c901304098423b33d8b0400440b039b8139e79da101c38bc0f9937ca717f04014224811e971fe042a0865047c45b7a1284946c100508f884491c950223d082c893f71ff040142140215c23d411f10892093f04a30221c71f0391b436201b301b5c047a5c7f84328200a16e91b0e0e0f071301cc4082c8ae70667ae3fd1b5e86d843630363c1c2c071c037d01c880a64860c42310c3000b748ab705cda17e1178c04d439d5389c08030dae070f0393c08f28b6e42bc8c7e8200a1bb11bb486c40363036b80d8a047a5a92847986e78376c0df4072271970654463f216e90c808c3a032c8196016dc860c42d8a17f81c368b9b43630e279160a11096b8c996d129ce35608028479447b210a446fc10f0714a844213762d50823e219010cb8051605b724584248c2ffc0a3c38b3430627690299431f90cb414ca0922849808f305ba438a2fed8261099782272149044dc14582994273c0aa286a146a3219c40ce80d07067d0bba5b56c2ffc0a3c271e088004425e9f05261774aba6c31b419c119ce8671033a033dc0d0a2ee9113d265b5774a341d0ce20cf7089d0a1f09a32d18443b021dd6a6c11e9106e11e608f8864042b90426125e436bb05b7a16e10e2885ac05ad0363c09228e5a44f90b570300015c440b4e0e608f88640436e01c401cb40b6e432a22d38242c8a3b0923051002fa09a6847bae1d80ac08b46121f0be70fa504d2822110ab82b9378f82dd219010c7c8c7e4317031686a522e6e08d80b5a0b1108f743382339d0ce20674067f81a1408e88459121f0ec742cc07558200221d85e9e8817423336a982ca8779826b226fc306416e51ffe0fe607f505c297a7845083422339834cc196432a416e90e28072905cda18b831f41511bf243ffc0f208f1642b91d9a87ff83e7c1fac8fba43f9215c97f54e09c40bc19c46a7cdab908a088765ab309376d871f9e158f060002b88ad68331064885cda15c544843ffc0f209d9a42b8878c86eb01be80e4410bb45f701454135e860c44df85328673067282dd2393d0e5286c406c7838980e440b9b42ff060c8200223dd1ffe090f42d221a150aea0674020d261982d1030d8657c31fd0ac286560ac108f7463fa3ff81ffe050605070283c0a100e7e03af01e141e1c07b903dd03df80f8087c207c301f151f1c0f8f047f012040c840c86066f8dd380eec89571be3a2b6c0ae2057207bda1ef1139edf7210ec0a77044da42f42a8c2b3915fe0bb6109f04004358a359d0ce20cee0350819d97c6429dc40bcdadc6f9edb8a0cf88cfa5696a33980ce80a7703540346c0aa284cc45439ebc9be60dc400b18db060880089f42c636cf826204dc854305519be02296c6dd2856e056f03ded3c2e1ef26ec485951bd0214a014ac0502050381eb90f4889cf096b0decc6f5a1ef2407a137f47bda1a310adc06716d650400456f0daf508a088761bbd216386ed08671034c040190844084609f109cf023e2de446f3407bc5bac9eb3856f0996c0f32b76d07bdaa2405108368853592c4d9bc78de043de411f10c809eb3497904261280e8d8f02dc22dbd094206dc072d07709199c412615bc376d1687221d85a5a089f42c60ddc86e20371b080322a990ce20a7603462a4c820027794108c05524ed989979b5b816306d82b6c542a23710833f034b80d3808bb0527218d44efc1f250a0a05991ba903ded0adc09cf6dc5121645af1dc289790363c0b708b6f48522251c16bc485a5108312a189d22f38831c11c064300f7b42b88dcbd15bc07bc4593b737867fa1a090ce20675033801ac40d1cad6e17dc0b9b4f59060e82950b5d90a008db7436306f494480a24c51083730452f8b5d947589fea20acb2266dd2370203e4ad9ec6e482f9814420c4a820c6ad36190b0799858b0a2405108312a0831a2f3854408c1b45ff29b68350a35190ce206740803233e8ef5c16e50aa48aa6453b015142e1410010d628d674338833b819ee06763bd9040043408351811ce84250aa505460467b35384e78dbf00f78a87d458b0aa85009410010b7285901687221d85a5a089f443f8205d200c86764338833b80d1806a106b381331549885d0154d04e502748996c3ccc2dbd0b708b5a02d623b087ff03ffc5e6686711b59233ed0cea069e06c303358527482c8b4d419011c3c072005b7a16e11836866505ad23b0867ba33e90ce20674035883519b60c3ffc0d5006b002d2056084e78dadc2a941450248c15702b3416e50aa48aa64543996a84e7a02e84679006836e2bf211b1e0714213106a146a3219c40ce80cfa02282227d10ec0440200d2faa11ef0450444fa21dc0884401a5e7a19c2630a0450568c033dd19f48671033a019c09684183916bc80fe15b6056e056f03e5d0bd2a6aa10ee0459024aa1a2119cc067c03400226d08e2843e023204a4823e219011b6c0e570248a28f832a415c45108183a0c808e4f4394a1b101b1e0e57037d129a863f232e90e5086c61cbf040142dd214a80a58052e0254825586c768a66029b029b814de053803a083a180ec0076203c403ddc1f3e0fa703ec020785aec8db646dba36e91b7686c4036301b241b2c06ce06d381ba40e140e4f038301ba00e5c05941b280b5b17ebc190115bc363f44e78996c1e6eb64545f70d90d0ca88b5b6c813409426c84ce83028182815ac1d231f35329a463f216d00c40d59611ee8c7f5b05a2cd8166e0b3b03a403b3c1e340f7f07cd83f5c1fbc2d76436e2363c0e2805941b1203ced6c3a8adb056f2fd79b102179065348b6767db05ba45cda2f39ae1c16e50b7489ce021e0114119ee867c4338833980d6206a802b1217c817ce05c242ed02e6d179cd5620802847c42dd2cd3d15b6057102da82d9c0ae405b41ae8a1828179c05e405cda38990e2886c406c781b380dd206fc038501b706bd288660437010e00e68073803a103a680ea209af65cf35db1a942d5785aec8e8f076703c6c0f9c0fda03f832188200a2adc0af8ab2c15ed047c4320214300e7c0ebb03c303dd81f0e07c81a04b2179a580d3156a20b5bc1adf8d7086b8c35c3439f03aec0f0cd49210cc0734039c35b19adb85ba874783b381e36d6c608a20e670757b5b182dd21d080ec20f7603e70b5d90db88d8f038a02e6d0becd4d60802847c42dd219016a4809cf1ac4a21b80870091f073f01d1965b6359305cda38990e2886c406c781ba41c9e0e5a04d7a18f917dc0654462d839e9163404685f69064042fb01831135e86e9437521b100d8c0e570394352c823e216e90c80b55905cda38991c4e8714438aa1b100d8c0d8f03648369c0df8070a072781b540de80726036e01bc018fc863e5aad8d5785aec8b3f032701005156e062004eb8d5910818054104638af7857f02c684cd2046e0633aa1704fdc100508f88ab76795075e07bf2d7682fb35579a9aad76823e219016a8a8b3f061f016e9156e0449063f21ca10d8c0d9e03750385815ec85d802a0021e826c41901187c0c7e4727a1ca10e5286c403630363c1b9c0e57072f8d4490e440cba1a9384ce8320236d91b7686c406cb01c801c9e072e0306231f90c7c8cc6061d065487e3afc9830622ffc32a420dc20b414180f7c89cf1a8f219c13efcb5a6163435171a2a221d810ee2efb1779889f8200229dc102eaf250220089f86cf01ba9a04cd4250e7c0ebb03c303dd81f0e07c8642f3503474783b381e3607ce1a7b879e9a79018f91c9e86c406db0d3385aec8451073383abc0ec2075a44e7010f008a08b1a18abb45482dd2190169c60b9b5973038990e2886c406c781c801c9e0e5a0306231f9198ca5f60802847c42dd2d3190d880db6072b830f818fc87284394a1b181b1e0e16072f81c88699085d51a670b5d908a8b4f210cc0734039c01d081d34075165cf0640465d34b18727afeb82dd219011ef40fba19f7a36d90db88dbb43620363c1b2c0720072781c500e5c0c7e431f22e6d0ba80c3a196e060c82dd219010bb40b861a298d18c69360fba19f7a36d91b7686c406cb01c801c9e072e063f218f9177e062c1a3b860c82dcad240690e8866039a01ce01cfc0742074d01d4468b239da0b728e8f076703c6c1efc07ce07ed01fc068b21e7a0b7486405a36a2efc0c58347616bb236d91b7686c406cb01c801c9e072e0306231f90cb019520b728451073383abc0ebc076103b601dc068b21d6a0802847c431f2393d0d880db616bb21150115c081b676705b9428301cf81d76078607bb03de91f0e07c803cd2273808782d1802e1229d81634bbae133c33a71a01a14180e7c0e7f075d83af80f0c0f7607bd23e1c0f9007be5a212317866ac3d7a0800840142dca2adc0892063e4727a1ca10d8806c606c3836780dd40dfa070b0d06410f4041642a08b4f9084209670273022184dec089f568c033dd0cf885c243388339814ec0670033c0205d083488af045b01e950c4015fa080085b9441701398110c089f467ba33e90ce20674033801ac41a8c081742e121510eea41005156e044904d7a1359083c21ea0802847c59f68cfbd67be886e021c01d1967e2063e4727a1ca10d8806c6072b81cc40dd433ac135f0c5e19ab0e7a876381d116bb416e91b6c8db746dda1b100d8c0d9603900393c0e64072e031f2ceb0177e18320802847c42dd21901156e33c7436201bf00e1407200727818f9177e062c030622fb80ca8872e46cb036ec5aec845404570206d9d6c100508f885ba4320236d81cae073116bb21150115c081b19d60cecd177e062c0306219510e4286c6070b2859855b818f90e5086c606fd038580a822bde0c808c0e05f7019510c58333e08008401423e216e50c808ab7022482cfc194e0e8f03a483b380ed00f1b07bf01f381fb407f007dd23f1d66b0063e4727a1ca10d8806c606c381b441b9c06ec038c036780dd40dfa070b0cd90099c04e604430227d19ee867c467d219c419cc0674033801ac40cf00d4602e1229d866d00416443d01504084204d5440ba9bd812ce041a44578af78200220b8102e85440aa3044902ff0cd70111e1e8007b3a2c6808d0bece080284c60272221685e3c31781ece8b1a0543011a011ce8682433a8351c2a94100508f885ba588a22b780b283205190f8cbbd087033241927a1768170c32a3599bab4c51c3c8711436201b241b9c0e4617cc84ce8200a16e90892329a5956210400e40872243620363c0da20dce037601ca4111e04ce431f217f8178c13920802847c42dd21901156e044905e701790173691fa07132389d0e28ad31036201b181b1e06ce06e301ba40de20720036901b981bb406f4036e0373c1cb42d7644cda133908a80455022b0206c0820087a04478cbd8183484d845ff825ed0ca8861e09eb0640430282fb809c8865442642316d331ccb4510cc0734039c01d081d340751190c0746990b0e7682dd21901156e0b9b471321b101c6e0e4f02fc2196063f4331832a416e90e408721436201b181c4c06ea05cda13550bac26be0b74b26142ed02e180bc832a35961ab4c50e20871146c781b240e520e46640f0401432022adc0892329a440d8cab10e408721439121b100d8c0d8f072b836780dd40729043d031f90c7c89af432c018b032a416e90c808c1b430722fe8177e0bee031f2bfd432a4ca7c09cc329b4733b29a832022adc192e17bd5a63329516bb236d90d8807200727afce8200a11f10b728451022a822b81d5e075e03b081db00ee0075a421e011415a30067c42e12339814ec0be7035402b1d0b42326f060da1c810e448e4643620363c0d920e1a039481c440c7c85b64316018b82d8c16e917f405e005df818f91c9e872943620363c0e180e1a0388016240b6216da0b74b23f1927a2f38173691fa038a2b4c41b1e06dc16bb211441cce0eaf03b081db00ee032160eb5323c59260b4c5922c16e90e20871146c781b240e520e4662590401423e2c4a05aec8454045730d399178c8f16418c8560802847c42dd22e6d23f40e26569881b106250072016bb21150115cc34a0b748bce05cda47e80e28ad3106c781b705aec8451073383abc0ec2076c03b80c8603b2c1cf81d76078607bb03e1c0f9007be44e79d2383cd2273932dc2adc08922d3642fb01c850d8c0d9e0375021e84d7cb4d90bec09770390a7b1826b4306d177e18fa0b748ab702b20c4e45a6231c745c30179017f6312a439021c850e4486c403630363c1b6c0dce070301c141cae0d9e06e381ba80e520c7e431f218b0178c05e2062f0c72c156c056c421f0c7691ebc8b1a02340239d09cc06814a81089f8200a1901156e0449032a2b5d90cb0061e040d8104010f4240c544d225ec09b0266e0802847c4437810e42b64100508f885ba43202c609179c0b9b47132389d0e2886c403630363c0dd20706072d0c638139e31a718caac69510dc0438039a01ce00e840e9a03a882d6c4cb6065457a58e7684330399d4484100508f8b1954437021bc08700439039a01ce00e840e9a03a882b694cb6060504d78e769448211441d5e075e03b081db00ee0c61a0a0c073e075d81e181eec0f8703e40273c5a1c8876043b8b4b5645c11f10b748640589da1418142e073e075d83af80f0c0f7607c3832785fe60c1b4307218000be404e6120f8c5550d880e4f063f218f90ba80b9b4713a1b180daa06e6037a01c9862bc8c5f12b30f5e8633a2c6862ac8421137b011415dd68a775e4b046e622b05ba4707838981736ad3602ea817500f348c7e421e01ca108a086c6067ba19f11c2c0671067301a940d50055a02b1216840b6c8af645ab8ae797f98c018320416e91c3c87104388a1b101b1e06c9071301ca41c8c312a05cda2f3818fc85d40c1d05e405fd8c1b82dd219011b6c8db7436e2bf200d8806c606c781c801c9e071e038a0306d0c1c860445cda1750198c31ea131e27ee621a8866073381cf81d1e0e874597afd78200a11f15e7e2fea1828217a461bc891e040d0207c62028564609b05ba42248c3d9614a0c1b45df8c18d0c7c872a43648366c218c16e961ca8e4f4394a1ca90d880d8f0364837ec1c4c0722038102e6d0c1c85d5055722bf82a7416e90c808c7e431f2bfcc1836b0cb0c1d0401423e2c1350ac8056e184da115008aa08ae048d8c2f85fe605ba43202306d0c1cb0c8063f218f90ba806580663285482dd2393d0e5086c40363038981c2c0b9b42ea0175457d416e9170c30a5060da183917f405e005df818f91c9e87284394a1b100d8c0d8f0386038681c4c0e57038e01c400b122fa602d88a2c82db419010e40872243620363c1cae0729063f218f90c58a5f608f885ba43202bf5d142e050c075d81e181eec0f8703e401930193c3075583da1c810e448e4643620363c0d920e1a038081ca40e220c7e431f217880c5c0aae42d882bbc2db416e9183685f905df8c1955fe818fa0b748ab717f98306d0c1c85f91832a1b100d9c0dc60374837fc1c6e0e4f063f217518174379c1c4cc1720b7485e005df815610c7c87024364872a82dd2273c60a885e105df813f81ebc8886398505ba45cdab4d84cb61e6a1ef40ec703a22fd798088c1210bd20f7a0763afd7823e219016034850c075f03de90c9807be581e2bfcd17f6054c4c5d0ab7060da183917f6302b436201b381b8c06e906ff838dc1c9e0c7e461f018800bf0a63a440d040142dd2361c1c1e0e2605cda14f8187c0c7e439421ca90d8c06c9070b01c080ab2aa73155d040142248bf5d103604100763a1d9550b6284f50a10401423e21124123c081a040f81d110e8ca85b1427817a5428418395ffca6b2432c038995fe831fa17f6054c0ad905ba43202306d0c1c8bfe142c217500ca88c7e472ba1b10727c16e90e40872243620363c1c4c072905cda30f863f416e91f74ad3142f4838790e20871143620363c0d920e2603948391818fc863e460da18390ba80bbf17372d7646db21b710d880d8f03900393c0e282ab003202306d18fc863e46632a1083b2ad7686db21b711b7686c406c7836580e40071403970306d5f3c183a1b6c86dc46dda1b101b1e0d96039001c500e5cbe9a0adc08f744e78239d19fe86814338819d01a0e0cfa02282227d10ee0442121f05ba43202b4d817369dbf060da183917f4b1ea0b74864045ff817f84d5c19520bfc306e139ebe2a0fc28b2f0ffd05b9463fa3ff80ac0856142d1017b0173c2faa15bcb466102e8a77154d2f365e7f054a04c3084f847ba1198119e2f4f17c08bdc0487cbddc2004361d1b1c86ca43620363c1b2c0720072d01c593fd4341d0d0a8671033a033fc19ce2e9f08e9040042dca3ff8168c045a17a1aaa6808e886710340219c00d4a0ce6040babba00cf00688035401ab00d6c053c175621069158c8aee428882e7c5f5423dd10ee043c044b0243d1334bd2a080088f7443b021dc809c2fb84d7c16e51ffc051a026f224f909b885aa5e810cff08e90491428e053285db05fc82ca02c9c3f1419c419fe239e0800a63f11ef0ffe07dfa2cbc7fd42b785e5c85940f930ffe07ff81a700d840cd63e932ef144a78bc6514ee2f2842ca077282ca03cbc5e388400467ba33e90ce20674033803518102e85460aa50450444fa21dd30bc10010b72af1244ad812b80eac266909930400447babc2508a408a6023921a090cea0d47154d04005775a21d810ee2efb044fabc00102eaef00ce108f742a3021f80aa0aa27121f0400467ba33e90ce206740338035185dd8205e0800ad695aa305940f01067103508aa6870301c15775415182a84a8ac22842ad82b64b44047bc16e5553031fe0b74864042e502e5817ae0bde05ef817c00be20652065301d301d360ed7076d01e441f0c0fa603f601fe4170e0b8e064b0326c230291fa039021c850e448e46436201b181b1e06c906c381b440da80db6037281bb01bbc0de706f701c141c1e072506cf0371c0dd406f6070b01b600e520df616bb0b8f5162c2e5d5d53087705a30116824ac273c5d3c8a4f1724816541df6894f059383ef915bcba02116e205e0a64ae9a5cb32b0d562b232f1a0f047004a7823dd0b280592059382b9c0c620fbe456f0b9980f6cae6e449b8b9e85d008876043b8243d1a0ead59033881f990d420ad642a105528228233e90ce80d4602a921514ef0416c80b5c2d7d43f32275d09e40a8604f30221815f6889f429c90be8200a11f109228a2604eb827f909fc885b08dd047c5723011a0092288e74249014505c1a843c0f410a5617248273c5cb005951df7094f172781ed90a020f57496b0114115bc0b271f7d047c57230124509242e0d023408e7821d010f0135e1e8211ee8937059383ef908d00ade0473a33fd3ef01a060b708b6f42d082d3c5b9c07b657032295808f8ae25077da281c1eae89cf1714812450924049904d78a8d03d0416b80fcc856e04432035847ba253c5b1e893702d701f990adc0886023401398113e8cf7467d219c40ce80d0703408243d11ce8471422c82c6c1eae85041fed08f7467fa1a050ce206740683833e94ccc11f15bd00efb44a78521d11ee893702d702d680fcc8c6702b70221808d004e6044fa33dd19f48671033a0341c0d02090f4473a11c51636045907fb23d5d0c4031ee08f8addc42440251c09420532423ca231808c40a2e5455825ec4d74100508f884490248a772909300a3f447b211e5085208df45ab81320111e271a09cc2d9b07fb228185b1e8400447ba11f1126e09470250816b80a6487e642ba028680adc088616d183bed129e089f467ba19f10ce20ce603380341c1aac0d5a03440243d15cc0877024aa116408b00f57440ba1880119e054812b00c7b8200ab63908f2883704630105913ae042a13f7047c431a0b6281df6850216c7a251c09422d7d4299211e509e4275e290e11f208f8847a447b2235c80a4253c08f8ad7f0248a12480932049a1614026bc0f40843c561905ae0e9187e6823e2251c09420b5a031889fe82b70221844fcb5b423e41dd112ae766a5ab816e60a92170a1a36a2c1433a01299332412a569bc3ffc1f2e85720fa308f743382339d0ce20674067b81a14121e84a60221089f87ff8a5803f242ffc667c170909740986132d04004683a1a150ce20674067b8339c113e8440102f08f742200110883dc100111ee86b146b32359d0ce206740677033dc0d0a06760487a205d094c087e113f047c569a06408200a11f1115c0ee6461f0afa84ab049182fb02f38307414280a1804d50f35047c432021678167c16da08008cf7467d295950ce20674053b019c01a360d4602a8a205d084c265e0b7285c2453b02e7c0aa28aa642c00636829d0aa6847ba1ac51acc8671033a033dc0d0a0450425302538487c114119ee867c4338833980d4a06b10354015680b728450532d833dd0cf88cfa4338833980ce8067003528345c0d6c0d1b026624b3c3e9ca59205bb04ba9618aaaf860da183917fc0bfb02f90a1a9537411a4427c985c22741790179c2e6e080088f743380341c0d120d1f0693835b8102e890f443f812980a34b25e11ee85b9565e0243d094c044111982146819ee867c467da19c419cc0675069381a940d620d7a035401ac00d3c055a158682939593a899f05f38137109bc8bb60b850c7f47ff8341d0d0c8671033a833dc0d420d4f06af83538089c855a130ba29dc48688561432b016910b1c2a9a080085b94227221d80878081744cd01371098804263bab058c0aa50c7f47ff8669d0ac28cae029d05a48200231fd1ffc043c137b2266809b884de4262010900bf88cbf127d089f4ef5a617961d2296c0a502c83484c09ac927d43e580f1407bc03ee01f781d0e07e007630273d63cc2fb832a41364587a2c3e42490253810ee04004200a11f1156e2a85470f2387d0d8806c606db01b801c0c0705072b8397c09228ab602d70adcd0d628d674338833b819ee0676044d210f810fe2a4b040ba20b820b411f14d640c1b4bdb02ff80922a9d14c81288a183708f743462346d0ce2067406838347c1a4e0cfa0487a1104113484dc421e099a95eca65394dda31dc583e1f8a5784abd107cb01f780fc02c26586728b247df07e256178b0b5542c25fc4cbc16e90ba476fe0c80a9bb5510213a40cb2af2a1acca44556312bd103c501ef00fb80e8707630273c08008ffe15fe21ac51acc8d674338819d019dc0d0f034601a701a9e06b5034281a980d7c067604cba13315630855a1586825fc129c0877040baaeb0097004b5041781064092a8ac642888bea823e216e90c808ab7026c8994d57b2849204a7021dc550a8e1e4362036d81c0c07050248a2ad80b5c2b5a4338819c056b68d1b433a033e81134843e056ba81ad17f6246445cda19640ba4a91e550a8e1e470fa1b100d8c0dce0375013395a94190121302a4754dda196409d22a854320238791c3e86c403630395c0e3829850ca92aa507cb01e280f7807dc03ef03a1c0fc00ec615588ae983f1411f11c3c871043620363c1b6c06d80248a11e90b5c093f40d708f7463fa2d1c09280648451b0a4e823e22adc550a8e1e470fa1b100d8c0db60370037381c0c070507078395c0dd40dfa070b0397c156c09cf159e813384ca6ab5242490253810ee049142d70adcd0d628d664338819d019ee068c034e01af81134ab2b44cbaac34087c09b71035a2b5d149c8bfe0302891911434aa1e0800840155ad219c40ce02b5b468da19d019f4089a5595a10f810fe206b456ba205d17fc06051232220b8536c0cba420b2293d525cabec200416e919ee068c044d2a931087c05ce14de206b847baad3d094cab5e080088f755778ac3108740876021e022580f3884e915a1aabdc346413315498896704b7813550a243d3e0802847c42dd22adc09d0060010350ab2118348c1b4248a2d5c0ba205a605738a6c10af8883f0a83047c42dd21248129c08770248a22690b5c043e1035a2b5d17fc0bfb12322a6d817368beb13592295d527c23dd121e84a655df05b9463fa18e50c7086180617017090c4a1922512c31fe560a8671067b81a30556eaa4c425c04cc8200223dd0ce00d070487a110411348cfa433a0346c549884cc44cba12e0faac19c40ce00d07068f8349c102e890f44cd293c8200223dd0d6286b246b32359d0ce20ce6033a033b819ee0694034281a400cecab0217d42b1a115e12560c808e06438221b100d920e1e072da1418487a341d0d0a8671033a01a301acc04cc44cbaa9314ca6897f025c01130112e424e0b7484e80300030691836a66242e882ef85cdc243d0882051a044d221d80878081744cd025fc26e423dd1134aa5a0220890f867fa81d03414aabd179c76fe54408c7e439421ca50d8c0d8f038802dbd16b605ae55471098154b9043823e290443204146012fc046803148239d13eea30b19ff0a1f022d299d85ed855a83202aa151c3c8e1f436201b181cae0e5f13fd2295c09d004e9154322ff8181e065454db0cba95410c1782dc22dbd16b6a6da080285ba455b838791c3eaa61436201b180b4a0e0f070b01c700bf0a5bb42ea82158152e04164573820dc57d411f10b748640535902e6d0ca8a0b20397216e11b2c04a904ab036ec248ca9790b5c2a5c4cc510435370a2a5c0aa8a6c208008d074342a19c40ce80cf703460339c113488174423099783202305d19749fda484016e6080285ae0252210b856bc16e90c80aa2414dda297c09d205b8470f2387d0d8806c6072b81c70530a0654432c0305d17f60621173704b4021e023dd25ac2a2d0487a1298df6c8a1c683c907d3c0c33e90ce80d46154d043c34dd1db01a0f0bb70b85067119ef2a2145ff0a3f060dca860320410050b74864054f40a76d096004b215042a8403b3485b8452d838790c1c86c4032c27e2823e2190114be04a904ab0183909228658475b047c54ec219011c3c8e1f438821b100d8c0d8f072b81ba80e520654463f2296c14ac0a060282018392aea07844783217c80f048a1b025a0273c087809a744bf034992d2e908617fc0b5b060da16d914b604e9070fa1c410d8c0d8f038e01ca4530a31fa08f8a9c714e8816e10a5c04a904ab031f9092291691c9f0640470f21c410d880d8f072b81ca40ca88c7e452da6b282dd2190153768a5f02dc238790d880e57032a2196018748fb617f62e6e0b748c1b430729ac80ba8a1620b4a064051d821951095205ae48c10e1e470fa1b100d8c0e0f070b17158200a16e90a6c0a6e074303e5d1f3e0f9a54498aae86db01b80092285ae09490474424aa1a0119cc1a2237da243e0992868c468d219c419cc0670034403498208e89a7422c1b8b8282831f93d668d8f071d01c881cb4297e42dd21901156e064905ff0305d0ba817e20c808c3b0ca9064045ff0331c56d4393d0e5486c403648361c1c4c0702082ca5b4932085c287ff296c87ff0337c19bc3fea1d3c287d1f9d0fff14b281df11f76859a0fed296242cc02cbc3c041de50b321f8a1ffc295c07dfa15c47dbc3ff80ae40adf1f9d05b9463fa17b017b405ee026f214804d34a541110ca53a1f9e265b1e75294b079d21e88e91c10f0113c8cf7467d219c40ce80670068d81001132e84cc44bf812d440bc12d82e142f9c4d3c25fc0a341372080088f747ff01298129c094f02908243d1a0e86844342a1a190ce20ce6033a019d419ee068c034a0339c0d22291c03ea83f395226088604cd0113909b888763eab04e9148b2a44d0ec20f760a0a0eef83cd01d6828281dd608789e06080285ba47ff012b0096004b2073783ab80eb00f0e078781e240f1c0f1e03c901e510f2c040e02e3017240f18a8fa452f8296cecd423dd139e28a70ecd2295809b208861476224dc3a46894e04a78148451caa35a08f8a8c24362036d80922849214659d23847ba996d094c094f0487a1dd11a0e85020503819c40f088f064346025f80968132a121e8774434221a190a040ce6033a81e110d28069104bf1664847ba1298129e090f43ba2341d0a0406710ee98784823e219010d9c06e9070f038dc0e4005b845b7aa2ac09aa28af1459030690c08a4120e3d0640455b832d82fc41901156e0649033294fc823e22adc0892049910f504a53a47097e137d0640470f01c804f400b6f460da19940c088654438f21b183964306d09c48720436206ec8334a36a82b20273d43ec11f11bfea8814fc7288908f905ba4320230180c04a15217dc05f650b107144f4a2363c095209564669047c439028a150d8804a904ab036d8248ca1d1166c0e8f076703c6c1efc07ce07ed01fc1329ca1a50a0c073e075d81e181eec0f7f07c381f21329c2f9c2b0c16842b149fd5094a052c052f812a412ae09561417a11441cce0eaf03af01d853c2412f84cbc37fd509a1c06187615f20b74864045ff02fec0ca88b9b472d2363c38a410c542441b311b3486c406c7838981cae07224ff505ba4320215650ab0854c141c814f817368e26438a21b101b1e0720072d09fd860dc14f80b7491fa05cda38990d880720060da16940ad216da0802847c42dd22adc0892049146db21b711b7686c406c7836580d9806ce0374837fc0e40071403970a038500c84ac0258012c81cde0eae03c481e480f2c040e043d013544cb61e0a080285ba4224814d814dc081e0209010c4557c3ff84ffc0ff703a725aa820b22a68557415300c022b5a230227fa460f01d41337c190121300c1b535902ff832a49fb117ae074c076b81e441f0c0fa603f601fe5329c9f8514cc074103b001e200f740f9e07d381f61329c9bad2464395c32a419014d4c864a032aa7ce8200a9f3c16de871046c781b6011eca7d4454d234e82dd22abd4cc48ba602ef0b9b82d724078200216e51ffc26d213d4a299c0a6a076103c481f553d281056114289bac213026b252da2295c09d21059079b23bbd0878094f0228219f119cc06a802b0a15810be405a111f7a16e11c3e86c6072fa44493c689e504f428eae078701e380f2407964ca727864f370640470f01c800b708cb60c1d0ffe0f4a08a144de40ffe135926f182d5093e87ff012b01d5e0f274f4a08a1421309aca14ae0a5b0ecd09e1d0eac0f1a49c72774422881d781d9e076c03b82653847ba11414660044e44a702918121ea6174683a12d40ce204c9434927358200223dd3d281056114289bac4de625b4482c89bdd09d225524ecf1c4b08a127645255a10f079fc9d7d1fbc0f3b477b2253d32dc10010802a74d139a23bf90f44843c0228233dd0cf886710673019c00cf206a50354015684e02925a11ee84a604a70253c148c077603baa907c121e843c0683a1a190ce20675067b81a481a9e06b506a7011390ab4261752c90132509b413460802a721443b021dc087824f343cc81dd5107426f64557221fc12fe0542044fa33dd119e0671033c884f82002100511ee85ba463fa114119ee867c4338833980ce00d270352835e80d50055a138082ab91534054c020b22e6d105c0beb040ba305d10fe097f02fc826f9141e0a360c9105ba429c890a10ac285a102f9016e147de8e1f45d726d487ff26f18200221d810ee987a1ffc109807fb83b6c0f8a0fdb07f7265391609c54823e237fd0e0286c406c7836d80e2005b845b7a2d3930c41005156e0e1e438821b101b1e0e06038281c04156c056c52da210a120dc1b181cbe32ea080088f7463fa3ff8101e04080433810d0086a04360242812181cce0e6f074b81d391d3e044e4f4a08a1419ee867c484c019c419cc0d270358835e81a4c06a8032429ab40b748c1b430722fec17d62e6e09d2073a533ca28d80be404de42fc8c178200223dd0b728c7f47ff099c5101e04080433810d0086a04360242812181cde0e9703a723a7c0ea0246d128e8426049f484e9039d2113919ee867c4338833981a4e06b106bd034980d50267942f902f9c0be80c1742e1219210bf204c0051b09ba82dca158509a489a642e8014800b8484c009b92613460f03b7c0f2a0f8f07d783f7c0ff0994e0d1ca2c1433a811980d04239e19f4227e146e27fa156e0b6f470f21b101c0c0705055b0ad6821e0114119f48674068d81331096c04b54acb0400520f81331132e897e04bf8804946608cf7433e219c419cc0670035281aa00d6c081742ad259292b08cf782d70b6f83380341c102e887e121f1b5219ff0401531a815650840083e09ab0401420e020d826ac38780e400b6f42b48c1b8200a2adc0e40872243620363c1b0e0e06038281c04156c056c42ac22ab90850083a082d08174338219c419ee2617113f0ce7102f05ae09230400447ba8cc010fe404e080285ba47ff091b44918251d12d6a12b0096004b2075701e240f1c079203ca21e58081c04110ecd2296c14ac25bd42380253c0c80844912eb897c80ab08c1b4218a2ff84a3e1b324bd6089f4228221d810ee2330043f9089867ba19f119f492d60338833980ce80f06433801a940d5006b6068d814040ab404cc44cba1e114b2404c1215d2464060da17a40f308b1b12e4a33e925ac0674078321a040a0208e74234078483202227d08a0843e021d010f040d6878245ad813550ca8a51e0dd30774426ca3cf832022adc1c0c0705072b82ad84a2c2b5a080285ba42aca15611534054c207325a50b750ffe12af83fdc1db607c503ea83f6c1fdc968e0bcc05e81737258b467ba19f119f486710673019d00ce006a5035401ad81a36055a02662265d4b24097f21650400463fa3ff810ec0419025c012d4fb3c907c4660959e1ffc0cf7433e233e94aec86710673019d00ce006b103540346c259e04cc44cba1eb13d78850102610f6e87ff033dd19f48671033a019c00d620d1b085924b3c132e87ac4260814047b7417445f7c804912fc265e0b728cf7500e017090ce21ac60c48161a213024fa4274013a414b6253612a50955908a29456080088f74f0b0945508a408a603aa21d65129e043c02282712c238c23dd18fe8b37059d83b3c1e769e16021e03bd9129e0450433e233980d50056042b1214e40be40aae52320c178200216e50c808a67029a81d841e6c9e16021e03bbd129e0450433e233980d50056142b0217c80b420c1742dc22ff81c3c865443620e578320238990e2886c406c7838781cb4919a16b61952080285ba52718937510ec0877021e093e909d2075a1279a7a502086883a041b82ab9152e054c08162919017368d8f060ba17500e100e1705738afa83202306d17f60bfe032a284111b1e396a08008401447ba1d680f321056020b21084102e86704673a19c40ce80cf7034288cc0487c10010b72895b025701e14483e13260802a4ab125881561155c8539041d092340802847c455b811244984875e020802458486885a102dc238790d8806d1070301c141c4c088e055b23d48200a16e9156e1e94082b010591736a3ef421402fec1836a442427482ad90bf08e0643620e3782dd215302058a48506c781c505cdc1001080285b9463fa17b017b6076c082b078581df4894f0228233dd0cf886710673019c00cf206a802b0a14e4155c8542054d01059105c0817443f825fc119e213e490a82ce0c808dff4380a1b101b1e0e57038824668200a16e9152e0a9a0816291901b1e0c1746c7036680db0070103840385c0baa05d4122f215650b42244c020b22b9c106e15f213f6319a0c808720472321b100d920e5703888195116b62dbe0c808bfe02b48195116de91601caf04004200a16e90be405d50cd3a156510fe244c020b220b8102e86704673a19c40ce80d4f035319a08200a11f108920454022a8206c08f210c60ce81a160c4232ea12ce13320c80856c4382a1c190d8806c6070f01c801c4e072c02dc22dbd21300b5b204908f7521408cc008a0894e0487a341d0d0c8671033a8353c1a9c831219ee867c4338833980d4a06a84189187119ef04b4099320090b850d1b5160a19d019f48cc208f88640520621b101c3c05b845b7a2d6c481e86c606db81cb0824c11240da4070648130449036881c14111c15b208c023da08f8a3fe047b236b90db086c406c7836d80e2072ca0802847c423101180082c8491454d036d9155e86c402bc038782dc423d90af0046240c305ba484c02e6d17f6305e08028bcf029f01565279c8dff4380223180af20462036201b181b0e0e2606e3838b8082c9420425e02a6810ae05d94607856c82dd214f80aa80b9b45fd856c8200a16e9475084ac0258012c41cde0eae078703c3c0f12078e078f01e481e4c07960797010440b8c078c4ecd27ac1140e0f0644bf04b58466022c1132f0d67440ba33b833b411f10c8085a645d9065446dda365839742d5c152e2b5e0802847c42dd21901156e2156118522e5c0c240c27064f819400ca2077102e202e3c0c9407e851bb016e11c3c8e1f438821b100d8c0d8f06c3836d81c0c0705070b01c0420b20ab611bca16b846fa0aaf456ba24fc088812f5441f84168200a2a68082c8a7e15ed047c4248a11802be42adc468a86c406c3836d81b9c0e06038284164099c0ab602d3236983350648823e212450b5c0b6f470fa1c410e2286c606c781b241b3c0dc70375038580e380701072308d3546a40ad74557a24fc0af04bd608028aa7054d02be908c4105a156e060e42aca43f50bf08a7e052b0281d103411f10d9c0dc60374837fc1c3c072005b7a2d5c0b5c2333060da15a40ab0905946c7216989c9c1b70248c17a40ffc85a6465d04a63bcd06710d750401423e212451b6e86dc46dd21b181b1e06c9036a8363822fa86e8082c8140814ac0a07026701ee140de8f5b44bf014600c52040c054d08818155e8f4642bc012d025ea84ca423206b14346419c434c4100508f885ba43202817044f685360537029bc0e82076003b101e200f740f7707cf01f50103c041202e2817201f34a2a6115fa16b845c286c4070f016e145d0049146dda36580e5c502208f88640424902d380934049911518654823e21901089206d106db037380e0a0e57044701245099c065442b622d380a2c05b8470fa1c410d8c0d8f037501c04155c86050ac9a26bd09ac843a04b3880ed099884410346276dd01f4190116de8e1e470fa1c410d8806c606c7837380e0a0e57037501c04099c0ad7456b21951155c843e0302880ed0874043c079ba14544d7c2d6c17fc205a15ad08f742248395d0e588e5b436201b180d9206e906ff81b480e0c06e8055722238099c056c4302826bc1e6e843c101da110410fe090f483d2341d096a0671034604cc823e219010e408e46436201b241b6c0e570388904d85a70654823e2190144da8ca6076d046050fcc92f20390216e116de86c402d7036d8a43c11f10c80a1e84285014301d7c048a0246019300f7c92f2102ba16e116de850202828281c16ae0f5e43e521e9512fc05180314889390e40872243620363c1b0e105940bb05ba50d82363c1b3e0dd6071d08809442e0c1b42b482fec0ad42223111c241651b0e86ca4362036581bfe071610d28aae8200a16e90ab08dff438021b100d8c0d8706cb81b941c1e0e26070b01059131c0ae705cda21790ba805d5023b0afa8200a10300860046202ac237fd0e0486c4036481b500db208df08f10ab705e7842610bf08e26438aa1b100d920dc603850391c0e120c4705738881914fc046215f50ab70224821e812f61356156e044903072306921308569071321c590d880d9606d7037fc0d9410590557a29f80af0087a023c226bc08c8079a44fba12d00d3097460995064050c981d9425e405b845b7a869043608d8f036e0373c1bac0e3a071f03968099c21b645e78179421308e264713a1b100d8c0dc6036a8872c183486650c090401423e21901156e0cb6032a217e1199c0b5e02d60770909228502052b0281c09300499026aa4bfd12f6840c11bf0640460da183921488665065b10c382dd236380e020714082c842600ab08559460da18390bc005d51737047c439021c890d880d8f06c3836d83d66905902810865909100498099712ff823e24d41094212460802847c432022adc0892203d42288115008aa0e67075781d780ec20ecf03b601dc01036048910b1a1c810e428722472321b100d8c0d8f0364837381cae0d9e037501b600e2204ce043d011e50b708b6f452b0281c16b60eb7432a24b58196c09af03ad210f1061c85711b1e0714084c0306d17fc0bfb420906404388039680b708b6f45ad94088200a11f1104e08660437021bc08700439048f0247c0e68073803a101d201d340e9b03a881d481034091710a00746901f85b890610849c0c80a05a02b622b690a980b5b10970306d18348bcf084c247e80e2885b846c7832d8f47419010e408e46436201b241cae0711414d05b94320217e417fc0bfb107d084111b1e0dd6037c01c401cb405b8432a21684242c865c065b028bc147e89af04f7839d90878201242530110408a099a7467ba2f9c0ce20d270358851f84df416e90e020714084c02e6d0c1ca0b202ea82dbd0ad22aba0b7285ba432021c810e428722472321b100d8c0d8f0364837b81c4c0e57037501c040e520711084c02e6d0ca885b845b7a17383424865c05f5819640b420569051fa26bc18fc0aae44f7839d91d4e8539021e083280b848c4f026007998132e8bbb4346219c435a41ac51acc8671033a0353c0d4c055a0ac1205308a105ba452b0281c414a8bfe05fd882a51b1e0701038a042601736a0b205b7a15a40a7c2aba0c808e1e4388a1b100d920e5707230195117d6183a0c808710072d050202dc4190140b4056c456d2153016b62093104ca363c0e200722072d205f82dd21c040e28109805cda14f82acc16e90c80855502aa0402d20588c1b46c781c810e4286e4038a038bc0d8806c605cda395c0dd40654465b01964135e04bc0bb30a07027aa1bc50de486c403630361c1b5e4f820ce20675033801ac40d1c4b3e08028416446f8118897ac2add033c2adc0b5c044605b7a38790d880e06038282ad856d4105915342abe0b70a03f1835132e26a10768078f2023832021c1540901c1a3c2c90c7437d2363cf59c23dd094c094e0487a341d0d0a8671033a01a3019ce0d66259f06c40363038780e40072c02dc22dbd18348b5b065b06548f3608f7882b07a51015c23dd2732844e4253025383b7033de11eea02e425302538121e8d0743389dd3896b089f8338819c040bc4bc820b2109805b7a410d0b5c070146c790a4823e219010b3c074907cf84bc82dc428783244100119ee8cfa4338819d00ce00d1b040ba26184cbc21d9004416e53cec1f6442de02dd83fca1ff80fff080100980265e08a084b5033e27e78fba41a313ef686710252825381a0e7d521ffc0fff03e021f150eec89573c290ffe07ff82cd80e900ecf03c703dfc1f3c07ea43f603f6d1fbe0f6647e321f711dec8cdf02b90255cf3bc100111ee8c7f47ff0253c3f3a8b37059d823fc0c821fc1026621a311a348d1b4347219c419cc0674033a834f80d5006b6067d01a08113e8450443b010f0200c8bea021102afd11ce847142bb0a7b820023ff83f4804c004cba1a311a348d1b4347219c419cc0674033a840191a2e0d3e035401ad819f40682044fa11410844043c0238a12e917d4045c053d8abf8200221d80832045042b0219f119cc1aa23f2488760228219f119f48ce6033a01aa01a3604cc425a9f74847ba7e1d11fc04c004cba1a311a368671033a0401919f47a06080088f74fbd8265d130c08174836819c1121e8671043b833dc228423dd0d188d1b4338819d01a0e0cfa3b570400463fa3ff810ec04190228233dd0cf88671067301a940d6c055a02b0a15810cac2faa08009f45467ba19f119f486710673019d00ce006b103540346c099889974f5e025fc40bc23dd201e9e14121f0fff07f32255c77d416e50b84855a05cf017402b0c23dd18fe8a0e05078a4e8200223dd08f885b9463fa3ff81ffe1e8d4338833fc0d18069c06a78357c0d7406c202662265d097c1ecd02282227d08740876043b810f0108c081748368339d0cec900f433a033b80d4c0d670f62826dc121e9081083f01418141c0f0e03dd03df80f8087c207c303e3c0c840c8603de23ded0f5c879945272337c0b84855a02b9013a419ac85ce05cf0174012de0b9f055fa1e910b4205a44280814483dd884a904ab0255c0a54049143bb236dd163e06c60473a31bd0de804640312050082dd27851163e04744473a31bd115e0464031207b450a381ede084c07b585cdc11f11c4c871443620363c0dbc06dc049b049185fd81530178e8c1b4d2e87188299214010df286c41bcf094e0f4f279ed0d0a867406b307af0f4ac1b18375423dd0b728c7f459b82cec1fae05c245cf0174055fc10010b728c7f443b012e0083205c242f602f6c2b0c4ea887441c810d88389a080285ba47ff8105409640966039c81d600f2087920207017241e2c877443c2215c40b300502313705b947ff03fb8201e8685433a035980b8484b804bf906d832021c51212a8d8f03360336c1cb419520ce00d070f4381141129c1e7b201f0400443b021dc102e900f4f3d821fc44fc16e90dd80e260272213145cdc23dd1ffe04a504a79e2682811e178200223dd0b72895b03c283c68100e04060266241b41a36890f433a0253810ee0cfa08a1040042dca77f03c7a1e460f2da256c080c04cc454b278f8346410013ca0867103380341c1a7e1e2d454b233e9084c067436750400467b81a30132e8426054b21a8119cc067203421e2d8200223dd10ce0434020281139152c8cf743388d3f8200223dd0b728b7a05dd0265d0d188d1b4338819d00ce00d07067d078b510ce0434089d08f747ff877f9094a094e04a78403d3c28090f459b01d201d9e078e07bf83e780fd487ec07ef83d991f8c87dc4f030ef682cc04158212a78021ffe0506073f01d781e1c07ba07bf01f011f0c0f8f03bb21ef11ef687ae466f816600ae41056084a8140820b21098206f04004ef29dec8200223dd0b7284800253077943bd48b7a05dd0265d0d188d1b4338819d00ce00cfa040ba21d822842a591a7e8671067b8110444fc1001084c084704cba578844fc10010b72855245532151814ee0a76040ba17090cec8cee1acf05c2453b0551847ba33dc0d18089f42272265d129c08760260907b823e21c811c8c86c40364836d81bec07113a45047c436e076a4248c16e90bd205e407cb8b9b867301a2024ac1a31121e86711a0f07d8084c07e08cda8f6f8352233b868f421dc228419c4350c19c40d42154a0998969809dd0450443b890f823e21be80e200532424d05b8826a099b823e2190119340b5e033285ed809228c1b424d1d388200a16e91ffc0fff020a812b0096004b10259025981cde0739075701d601e1c0f0f03c481e381e3c079043c903c980f288796079701038082205c602e486a240ee8894f0e4701901156e1cc10e9d2139409d004e903c1210f03a800b6f470f2387d0e208711436201b181b1e06c903688379c1c0c0705072b81c700e520e46055b019510bf01d48060ba60dd17fc0cc6050f81e3109fc063e02b706c310f0887984228219a80a300cfb4527219d434f411f1089206090e9181e31369c8ada4244088e823e219013a46078c45ad816b8e5cc273c3a6a74421c8c853243648df6823e219013a4a0654472ba1cb90d880d96037c838781b76053242dc21268092285ae3a490b5b03c6215b8e8fc14c90b70849a0923040042dca2218113e8cf7467d219c40ce8067003588346c0998899744bf81300928c190116de8e1e470fa1c450e2486c4036301b241b2c0db606f38395c1b3c06ea038e039181bee065442992286839989cf10e7a21450144c07824df98f06855b8112410f4737e08f8843a021e01e090a280491449b9ce985ff84e2847ba737d10ec08770487a341d20da867104bf81a304cbc1901156e1cd402fc030690bf20bfe066301e3109fc056e313d051204d723c190c0a1b4e03c6215b825ac11420c808c1b42fc82ff8198c078c427f022180adc07844c3a889f8527814a4300209cf023e2190139628cce032a2395d0e5c86c406cb038781b7614870b710640455b8112416de8e1e470fa1c450e2486c4036301b241b2c06d1070301c141cae06ea038e039181bee0ab6032a219980a3c0a3a0a80a22380f08843a056d01e3112fc056e04cba57882284100111ee847c432022adc08920649032a86e14376e8a2f0527870b138708e1e470fa1b100d8c06d1070301c141b3c0dbe037502ad82f3e0782443d8273808781c05424401248169c09364457871210ce20670068381a241a4e090f4e2506c300f189c5304470110415b4889a42fc833e9137c867404bf8346c102e84b509990a37030001e1115b48465021f011c5113495020d030b4f02331545847ba33dc19fe068c02282226908e284cc44cba15b815bc049c0427012d40f1890891e2d047c45b7a16e1343c0b4e0e02a1245139c0db643c121b100dd255d608f89c08063fa19011bcc072904e787015169c05b8470fa1c450d8c06c90375039182f3e060e43c1217c80cb0043c063f013d00f308f06450d812d0134e86924693219c419cc0d7a069d05d203244363c0e20173a2149047c432026fb016de85b84d0f0196409228db6436201ba40de2179f027a01e091e0c843c050d812d0373884cc468da19d019f404411135047c455b838791c3e86c40363036d81c0c0705037501245156c179f049b8251c0a3804a203c121e1108786f56134e8d1a46730d268200223dd12fc1b0c04cba1e310d188d1a468da2b690ce20ce6033a017e40ce00d070693819e00d100cfa04df2243d08a0887f050f8205d096a0458020d22aec24ac11f1156e04490d0921b240da00dd70dc3821e8294c078244e7010f0371486c406db01245126e1a1e05b7a1c491b2c0df7029922868144e0f06447ba12d00998868c468d2346d0ce20ce6033a0341c0d100d26067d0243d134e8450422c82af824ac19010df20e1e341f051605a71a0b823e22adc089204e50274013a40a520a5703c1210f03618078c4d9ca30580c121b51424402d380b708e1e470fa1b100d8c06d1036a0379c1bf60e0603828397c111c0ab6065d22b690ad8861505a782d5c0a840a9b4237017a413f6079843c222c6c0c520c6f4234016150d7486711ab5047c4da7216b8bcec11f1156e0b6f470f21b101b6c0de7070301c1409228ab6056d210f8127e089a44fd833e90f08867404bf0346c4cbc23dd08f88c7f4d6186bac1e2c8ade0228233dd19f48cfb4338819d00cea0d0706bd01a040d3c0648451b06c5816de8e1e438821b101b1e0db6039481245126e090f450f829390cd21ad30f31047c42d70124516340db74473a1b1808c80468037a1a8a8200216e518fe8fff02b70221808a08cf7433e219c419cc0670069381ac41af40678035401ac00c908a3605fb826f912fe04c0040ba1709096a0be7053d01069158e8458045b85a48b4d211f108920e1e438821b101b1e06d406db01b801bce072506cd01c040e5204914218816b80ab08a970d692237909fc8631461d8c7e84fd812910f088c67021f0146012fc0468031f022690f308cf74314819c40d3027de11ee8fff055b8112409240b4e02dc238791c3e8710436201b181b1e0de706cf036f81cbe0d9a0380821ec08620936445786a5408a0889a42b702b7808820f164487a15651a0e8686429c815e80ce2067502ba032e91a9e0d5f06a7016900be4055a158d08f7467ba33e90ce20674068381a04121e847142320119413f61e120c808ab702248626c1e2c8ade0ceaa19240caa1a69424901458169c05b8470fa1b181b3c0dbe037505e7c0f04887b04e7010f0126c88bf0783223dd096804cc43462646868dc11f10c809a2e0d2705c5034b80b6f42dc26878196c049148b5060e83620720823e211241c3c8710438921b101b1e0d9606db036680db00df70248a6790299411f1089204e50274814a40f04969b4362036d80e4a0491449b868e416de871046c7836680db00729021905d8023d411f1126e04a102d705a6d0f1886c404430379c13f619b40f09047c4d03a5a6d0d880db606f381245126e04a102d70251c343c878c44fd81394336a1e1208f8894602d70251c341c1a12436481bb81c7e0e4602708181060d419011bec07110b8205328320232dc196c053242dc237dd1b2c1c4a08f88ab7022482dbd1c3c8e1f438821c450e2486c403630363c0d920d9606db01bb01bf60e060382838ec1b3c06ea06cd01b601c8c0df70248a2ad810f409370a5301e09139c19dc0cf1a1280cd4411243350847c449f811b029648a9b15af047c4224818240864047a449f8235cce0c11f1156e18fc4c98a6614333e0b6f470f21c410d880d8f06db037ec1c0c070506cd01b6009228ab6049b99bf83c222b68cdb411f13352893f02360235c15360784456b813980f188886047ba25f8132e868c468da19c40ce80d07067d0243d129c227e0892043208f5044e467ba19f10ce20ce6035281aa00ab4158a08f8864045a78333816bc0cc705ad812450f188db646dba2a180d8806c606d7038781c9e06d5037a016e12a7a04fe023ca1e110ae80579320d047c42dca122032b084e50274814a40c120782421e065a5169e0b5b03c622218150c044e467ba33e90ce20674035481ac41a8c056842a8a2fd814ec170a08920b6f470f21c410d880d8f036a01cc41b3406d8071b0333d08640bd6423d2316818b6237e08f884490ca0a387d0e208711438921b181b1e06c906cb01ba80e380d9a036c039181bee19440a80a24b8c8dc11f10892092f3237047c432022dbd0b708cce024c012680a6486f9437d21b101b1e06d406f381b602a7a11e608f886404224819511cae872c439721b100d8c0d960366036b81c3c0e4f037a01c981b760b6f42dc22d3c32288498021908f68338819d01a0e0cfa0487a1298228411f1092284a102d702d68128e0574023ca27ec0f18857903c22319c150c0c7b03cc218a40b1805524350a19c41aac0d5a05730b06823e21901089218e9032a2395d0e5c86c406cb01b301b5c0e1e06dd82dbd0b708432023d223d909424052318c84920c6ba1c450e2486c906cb039181bee18da4272813a40a520782421e183783202306d2f84600e08f8864045b7a16e1169e0cce033281260093418ca02992306d2dae37da09ca04e903c1210f0c28411f1317e0b6f45af061c1092284e92f6d047c455b811241c3c8e1f438821c450d8806c606c781b241b6c071c06cd01b601c8c0491451f05fa109ca04e903c1217e00864043c060ba11e9306e85f905ff0235c129c078c43c221141110c61d60c808ab70b8785eb02ffa18144272813a009d2052903c1210f030a418664c3802dbd1c3c8e1f4388a60dd0d8806c60364825381bce071c0723017e0182e85f905ff033180f1884fe02b7022180f08889e44bf0146019ee89be43388d27823e21901156e0b5e0332812451b6c86c4071b81c80c1c411f10c808ab7032a2395d0e58872e436201b181b2c0e1e071b81c800e3c0dbb05b7a17e009228c1742d706048249060dcc01423dd0c80866505ad81e310adc08860c1f811e508c8044e467ba19c41a0e06890487a12989cd42adc1b5e86d843630363c0e38072202fc0c17847ba1901156e0e1e470fa1c450d8806c603648379c1cae071c0723019510bf00c1742fc82ff8198c078c427f015b8110c078444bf01460137c8d27434a219c419cc0cf7034202279094c243e08f886404bdb0600409229802470f21c450e2486c40364836581cae0e4606fb81951183686660a6505a60b71047c42440581c2c342dbe08f88a57052785ed82f8404914bf402dbd0b7084a105af016b816b4121646c781b601bfc0701023ca15380af02aba0c808449070f21c410e2286c406c781b240da206e006f38395c0e520e46032a2306d16bc0bff05ff033180bf2078c4224013f80c7c09cf0443012910f0887984232025f80a3009be431481a5513ee86740d35047c455b812680a2805b8470fa1c450d8c06c9038e039180bf0183a0c808db646dda1b101b2c0e1e039001cb816de9099183706404324819542f3617a6452b97148bcf22d380b708e1f436301ba82b2684e92aeb047c4248a5c146db424dc2e8a84e50274013a40a520782421e016940b708e1e438821c450d880d8f036481b801bce0e3b039281b600e520e460bb0027ec08f2878444bf05db8094885ae03c6218100adc0886060ba11390be4067c4463033981e0c8d26050d812d04d3c23dd087c08c60783212d00992868c468da19c40ce80d07067d0243d129c226a11ee8c7f42320235c08d807844633825f80a30063e03cc218a413ee8698434ca19c419cc069c0342035ec121e864844a70287c0cd2293a0d3086710d19047c432025c502e728cb60307239190d920df60388814c9128e2dbe08f88640455b816e120168e1e470fa1c410e228712436201b181b1e06c906cb038180e0a0e0f071d838580db00e4606fb82ad80c1c8532432c01280128e04a2051d811e90c088ad742aa02a5c15ce2bda0c80865c065b816e12010183a0c8085e903cc2273c2b58169643248565d2d7817034362169b832e05b8832022adc0dd80de7070301c141c1e070c071d81c94156c16e54527819700cb409fb02dc218c81c3e871043630363c1c2c06d8023d215580aaa0af64573a2d682c5411f10c8096d605b7a16e10b5c094604a3832d809c205324302037d9183486c91c8d047c470fa1c410e2486c606c7836580dd406d806fb855d408f4853243c121554128e04a2028e010f015ae078443c6225f80adc08860a8209978274013a40a520a57060b018242be8878242d7010f00f18856e0443016940b708e1f438821b181b1e0e5f036c032e908f286150311022bc1e0c844e425a0286c09e2867c46730d2f870f016942dc413311a5e8ce61a35047c4320257412cac8a570527824bc2cfc049146db236dd1b7686c40363036581bd60e1e037a01cb816de89fb032a21e1116b659c20c809663032a2395d0e5886c40363037ac1c3c06f405b7a27ec0b5c078443c622318145c888604bf01460133c09974346219c41a3e0d2704cd04dc822482d7816de8e1e436201b440dc006ec02522595d17fe0bfe089104e22be9047c432022adc2c5c05b8470f2387d0e208711438921b100d8c0d8f0364836580da20db6070301c141cae06ea038e01b601c8c0df7055b0195108f485550b192122016bc0a3e0b0d213a00c1257d208f88491445f824b8ad7411f10c808ab70224812602bfe161a05b7a581c09228db646dda1b101b2c06ce037481be41c6e072003971609832022adc08920e1e470fa1c450e2486c4036301b241b2c0e5706cf01ba80e380e4606fb8195110f4540608f8864045af0251c0ca88532472ba1b1037cc13a009d20529030481e09087815e14afa2578d096808c61e0d0ab7022482dbd1c3c871043620363c0da206e0070301c140db004a4455b011e90890855515ad05ae2a1115021a37047c455b812451b6c8db746dd21b100d8c06c906d701b480e0c0704023d22ad80aaa08c62b5b047c432022adc08f28dae46d7a1b610d8806c606c781b441b6c0dfb070301c141cae06ea037901c700df40710039102ad80ca88b6f42dc22d7816b605ac0248a15380934049904f3854052a883c1a08f884640ad1a363c0db8071005b7a16e10942521e0dac06d806f3037a81bfc070103840385c0e480e4e0a7d855d12b0e84e9052b8169408f88ab70224816e11c3c8e1f436201b181b6c0d9e06df055dc248c11f1156e044902d2816e11c3c8e1f436201b181b6c0d9e06df01ba8092285160aba821ec08c024da17dc135a11ee847c432022adc2a708b4f0a9e819511cae872c472da1cb90d8806c60364836580dd206f9070f01b480e0c070406dd816e1156c0491424c0126809320492047b2279c0aaa0f064aa2013540a6487824517812d00998868c43388341c0d12090f42530110449f4112409d004e90304822380f04856c2a1506404667016b0198e04fe11bf047c432022adc16de8e1e470fa1c450e2486c4036301b241b2c06d106db038180e0a0e57037501c701c8c0df70248a2ad80ca895180230023d90aac151a4513151984f38311c2bf411f108920498024d0126413ce0f064a80a13a009d20609044701e0915b4043c025a01e310998856e04430346d089c867419f50640455b814c909aa066602fc0c1a823e21901156e044902440128411ae04a0049f811b016de8c6603c222b9c1c3c8e1f4388a1c490c5206c4036301b241b2c06ec070301c141c760e570398836780dd406f6072f839181bee0ab6043d053210b4a06544667a17e417fc078c44bf01460110c09f744df21a690ce81a56298a08f642ab0af78320211d4297606544667a18240c0a053244d702318517419010c9214ad0557a2b5c0af414b2452b8305865d4190109c205324302032dc60d41901154e054e457b22b690cb406090a6504e905f709ae82dca4e6509ca04e9052d8226919ee8cfa4338819d00ce006b1068d8523d14cc0fa703ec0520479bc11f108c804a1274714860a38230781f5e07f80a410f468302216b80b4c124617ae0fa603fc81e810b7284cc44cba12d80980170a0e408722472321b101b1e06c906c381b600e020711082c823d922be16e208f886404a0a21240142e048c032603278285a93aa46c781c380e200e3a039102dbd0b70944c0a10823d91b5c86c40713042600b748ab7047b24f390db2853e0364817e017368702060ba17802ac441650860047506c3a1b210d9486c40364836581b8c06f106ff81c280e120716084c050dd0a7c0aef04bd013d89a5c16e9155c8b0e02d8a2b9c0ad2054c057d2305d0ba82e6e21d0940706c7842601c7407220a10241651b0e86c406d7011e5118c4d2e0b748ab7023d21b650d92070202aca15610a7c05f805cda178060bc11f10c8093fc448d0500421d08d8f03880396816de85b845af0169432a438990e2c86c406cb036b80d94432208f893aa42508363c0e202dbe08f8864049e524ea91b1e06dc0388038e80e440e5a05b7a16e1167c0491424c02d380ca88b5b02d60199427be9098471321c590d880d9606d701b2820b223da080285ba455b8305d0bf08b8602ea84f3920b2842906c3a1b150d8806c606ff81bf80a9c2aba11ec8559436ca1b24381411f10b748640455b843a11b1e06dc0388038e80e440e5a05b7a16e1167c0491424c02d3808f2865446d721b650cca06c403648361c1c4c0702082c842600ab28c1742ea85f88200a36380db00701038a041642130454a11ee847c436e01c4009228b6f424902d3c121e851a127d12cd42810281c0a500a56096f13918248a363c36e4273c11348cf7467d219c40ce8067003588346c265a134b09bfa30780ea00edf07d781fe0259e3d6e0802847c432022adc089212f205b7a16e1167c13454244012840b5c094605af04d411b1e0d9f06e7837581bb60e3e0391039680ca88cb60307230690bca1098430221331132e8e26438b2259c097c06c406cb013851b5c06ca04cda416409b08478441d887a86c701c040e2812f5482c9339839f03aec1eec0f8703e404b3c3d2c11f1266e12ff424c023bc09228db6436e21b101b1e0dff038a042600af0156608f88476047704cb91b1e06dc0248a2d3809324c9e2644100617ae074c076b83e980ff212cf1eaf0401497fa23b826368d8f036b01c040e28109802ac210b8161c237e08028640455b8373c1bac0ddb071d01c881cb410a4432a22f3c213085ac033281331132e8e27460d2259c097c06c602fc21b5409aa88df42672215c27244bd51b1e10a4484c238990e2c86c406cb036b80d944bce1b1c06d8082c847882dd238790e20871143620363c0d920d87071301c041c8c105908c0842601836860e42aca15610bc005d523f50a6603a081d801f4e07d807a72273c11348cf7467d219c40ce8067003588346c0998926a132f0401423e216e90c8092124533014d814dc053803a081d800f740f7707cf03e7c1f4e07d403ec01f64103c05c504e78226919ee867c467d233ed0ce20ce6033a019d40ce00d070358835e80d100d1b06bb01a7824be129846c781b700df40710072d0124516de85b845a7012680ca88cce0a6506d806ef837980e020aaf42662265d12ce126a07a724a30118c11e608f88640455b811d424ea0b6f42dc2169809228db646dda1b101b2c06f9071b81c800e5c126c42890289c0bf0065443328c1a823e238790e2486c406cb036d81bee04914931814c924c8279e080085b944b7025bc102e89860b8504fc09d90514051303cdd09683d3a080088f7423e216e5126e04880487a493d11ae07b042662265d098404c102e1212e040bc31fd156e04490912238791c3e8710438921b100d8c0d8f06cb037381b3c06ea070b01b600e020df7043d011e5155c88af02f483ed9099889670915012550b420b47032422bd90cd206150527232f831b42868143e0532479ba28ec099c135608f88b6f42dc2251c16bc05a1090b2363c0db004794457812550a1c08c61e9d0640437d0396823f614ca08f8864048ada1794179e11bb424602468126e11f208fd02dbd0b7084a104a382d7821d08d8f037d01c881cb4053248c08197032a416e91c3c8711436201b241c4c0e4608c08b9b82002100511ee8c1e03a803b7c1f1e0faf07ef81fe0139e089a467ba19f119f486710673019d00ce00d070358833f80d100d1b0487a1331132e91cd46c78363821d088d7046b01ee1082c84c1041708178200211f10b7286fa038802dbd0b70894702d0814c90ae80a1a024aa20bc102e845e44c3025bc2e14100111ee847c42dd2190122fa8d8f036e01be80e200722072d0431c16de85b8459f02d3c0922849205a70126009340532451783338230206544309018500ea00edf07c783ebc1fbe09cf044d233dd19f48671033a019c01a0e0689068d8243d127c84cc44cba119008480967023ca205d1b5e896e036303d6d0de427ba0b74864045ef02f7c60d411f10b74864046c701b600e02071408742416411ec846008b402e6d17bc0bdf03290329818348491439021b106db411f10c80865003288457c092285b846db21b1070f410050af0046208a70aaf8200a44a4229a8d8f06c701b600e0210e8482c815650ab088f6441f810b820b411f10b748640455b81b700df40710071d01c88218e0b6f42dc2306d0c1c8b3e05ef817e4196c10a44248a1d401f1e07f802e2012680bf089cf02992267811348a2f067ba19c41a3e0d2704cd04de8200223dd08f885ba43202123012340937087e82dbd0b7084a104a382d7821d08d8f037d01c881cb40532460da197017be10c3432a215b80ea00edf07c783ebc1fbe089b467ba19f10ce20ce603380341c0d52068803540243d21ce10f9102f07104870a363c11ac43a20800847c42508251c21d08d8f037d01c400e44053242dc21839143405a102f90125508302b1e1b1c4326084210e105b7a16b80fd0856e21ab0401470f21c410d880d8f06c381b600e021059020b223d9107e156608f88b4f0250815200ad085f9060da1c810e4486c406c78361c0db0105908f5047c432021428142c14ca08f886404246016b80fd019520aa08cfa433a0d46823e219010db806fa072d012450ca88514028f0532820023ff81e4e07d5102f0400425601e2440bc31fd0adc056042b0a15990cac0b560c91047c432021b700e200722072d0124516de85b8460da2d380cca19520b7485e505e78b9b823e2416c320410011a0e86854338819d019ee0ce702272205d15bc1e2a11ee85e505e7841f82102107a478701e2483dc23dd1cfc074220f708f743af01d8420da243e11ee847c42dd2190120dc090f4836a29981eec07ce07d303ebc82e41ee8831c10011a0e86854338819d00d180ce702662265d12b4205e08f885ba4320214181efc0f8607c782e6d1c4c90520e290401442f810c020b411f10c808d8746c721b101b1e0e1e036e0396816de85b845ad816b80ca88b4e0923040047ff83c7c0fa0205e080285ba42ac215650a980a9a08162363c1b1c0714020b229fc5cdc10052044055842aca2a6820588d8f06c701b60082c883f11ed0640438801c881cb40b6f42dc22d6c0ad20654465b0c17823e237fd0e02870243620363c0d920db6038801b6416de85b8447b216b809301246121e88174342a19d0673c23dd1ffc07c507ed890f866f8306d0b708e46436487118200223dd0ce00d07040ba1ee41f36243e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21123 25218 == pos 4 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21123 25218 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| neg 106)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 47, 56, 65, 77, 87, 104, 168, 193, 213] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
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
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b23 b28 b32 b38 b43 b52 b84 b96 b106
